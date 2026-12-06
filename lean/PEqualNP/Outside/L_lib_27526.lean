import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27526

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

end PEqualNP.Outside.L_lib_27526

open PEqualNP.Outside.L_lib_27526 in
theorem PEqualNP.Outside.L_lib_27526 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 16), (0, 20), (0, 29), (0, 41), (1, 13), (1, 25), (1, 35), (1, 39), (2, 6), (2, 14), (2, 32), (3, 18), (3, 30), (3, 32), (4, 18), (4, 19), (4, 24), (4, 31), (5, 27), (5, 32), (5, 33), (6, 7), (6, 19), (6, 21), (6, 23), (6, 24), (7, 23), (8, 27), (8, 28), (8, 33), (8, 43), (9, 18), (9, 31), (9, 32), (10, 13), (10, 15), (10, 35), (10, 36), (11, 16), (11, 20), (11, 26), (11, 40), (12, 31), (12, 32), (12, 39), (13, 20), (13, 29), (14, 15), (14, 24), (14, 35), (15, 32), (16, 27), (16, 28), (17, 24), (17, 31), (17, 35), (17, 39), (18, 43), (19, 33), (19, 37), (19, 42), (19, 43), (20, 25), (21, 32), (21, 33), (22, 30), (22, 32), (22, 41), (25, 26), (25, 38), (26, 32), (27, 40), (28, 30), (28, 41), (29, 34), (29, 36), (30, 43), (32, 34), (32, 36), (32, 38), (32, 40), (34, 41), (37, 42), (38, 39)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 6) (col0 7) (col0 n)
  have h : ∀ e ∈ [(0, 16), (0, 20), (0, 29), (0, 41), (1, 13), (1, 25), (1, 35), (1, 39), (2, 6), (2, 14), (2, 32), (3, 18), (3, 30), (3, 32), (4, 18), (4, 19), (4, 24), (4, 31), (5, 27), (5, 32), (5, 33), (6, 7), (6, 19), (6, 21), (6, 23), (6, 24), (7, 23), (8, 27), (8, 28), (8, 33), (8, 43), (9, 18), (9, 31), (9, 32), (10, 13), (10, 15), (10, 35), (10, 36), (11, 16), (11, 20), (11, 26), (11, 40), (12, 31), (12, 32), (12, 39), (13, 20), (13, 29), (14, 15), (14, 24), (14, 35), (15, 32), (16, 27), (16, 28), (17, 24), (17, 31), (17, 35), (17, 39), (18, 43), (19, 33), (19, 37), (19, 42), (19, 43), (20, 25), (21, 32), (21, 33), (22, 30), (22, 32), (22, 41), (25, 26), (25, 38), (26, 32), (27, 40), (28, 30), (28, 41), (29, 34), (29, 36), (30, 43), (32, 34), (32, 36), (32, 38), (32, 40), (34, 41), (37, 42), (38, 39)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 6) (col0 7) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 6 = 0 := perm_left (col0 6) (col0 7)
  have cv0 : col 7 = 1 := perm_right (col0 6) (col0 7) h_uv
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
  have ⟨e22, h⟩ := peel h
  have ⟨e23, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e25, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨e81, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have e83 := (peel h).1
  have cl0 : col 6 ≠ 0 → False := fun h => h cu0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl4 : col 0 = 0 → col 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl8 : col 1 = 0 → col 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl9 : col 1 = 1 → col 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl21 : col 4 = 1 → col 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl37 : col 8 = 1 → col 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl49 : col 11 = 1 → col 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl53 : col 12 = 1 → col 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl55 : col 13 = 0 → col 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl56 : col 13 = 0 → col 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl57 : col 13 = 1 → col 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl61 : col 14 = 1 → col 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl67 : col 16 = 0 → col 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl68 : col 16 = 0 → col 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl73 : col 17 = 1 → col 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl104 : col 25 = 0 → col 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl105 : col 25 = 1 → col 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl112 : col 27 = 0 → col 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl119 : col 29 = 0 → col 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl127 : col 31 = 0 → col 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl131 : col 32 = 0 → col 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl132 : col 32 = 0 → col 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl133 : col 32 = 1 → col 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl137 : col 33 = 1 → col 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl159 : col 39 = 0 → col 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl163 : col 40 = 0 → col 40 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl168 : col 41 = 0 → col 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl174 : col 43 ≠ 0 → col 43 ≠ 1 → col 43 ≠ 2 → False := fun h0 h1 h2 => fc (col 43) h0 h1 h2
  have cl178 : col 0 = 0 → col 16 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl179 : col 0 = 1 → col 16 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl180 : col 0 = 2 → col 16 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl181 : col 0 = 0 → col 20 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl182 : col 0 = 1 → col 20 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl183 : col 0 = 2 → col 20 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl184 : col 0 = 0 → col 29 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl185 : col 0 = 1 → col 29 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl186 : col 0 = 2 → col 29 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl187 : col 0 = 0 → col 41 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl188 : col 0 = 1 → col 41 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl189 : col 0 = 2 → col 41 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl190 : col 1 = 0 → col 13 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl191 : col 1 = 1 → col 13 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl192 : col 1 = 2 → col 13 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl193 : col 1 = 0 → col 25 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl194 : col 1 = 1 → col 25 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl195 : col 1 = 2 → col 25 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl196 : col 1 = 0 → col 35 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl197 : col 1 = 1 → col 35 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl198 : col 1 = 2 → col 35 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl199 : col 1 = 0 → col 39 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl200 : col 1 = 1 → col 39 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl201 : col 1 = 2 → col 39 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl202 : col 2 = 0 → col 6 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl206 : col 2 = 1 → col 14 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl207 : col 2 = 2 → col 14 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl209 : col 2 = 1 → col 32 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl210 : col 2 = 2 → col 32 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl211 : col 3 = 0 → col 18 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl212 : col 3 = 1 → col 18 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl213 : col 3 = 2 → col 18 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl214 : col 3 = 0 → col 30 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl215 : col 3 = 1 → col 30 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl216 : col 3 = 2 → col 30 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl217 : col 3 = 0 → col 32 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl218 : col 3 = 1 → col 32 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl219 : col 3 = 2 → col 32 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl220 : col 4 = 0 → col 18 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl221 : col 4 = 1 → col 18 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl222 : col 4 = 2 → col 18 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl224 : col 4 = 1 → col 19 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl225 : col 4 = 2 → col 19 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl227 : col 4 = 1 → col 24 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl228 : col 4 = 2 → col 24 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl229 : col 4 = 0 → col 31 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl230 : col 4 = 1 → col 31 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl231 : col 4 = 2 → col 31 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl232 : col 5 = 0 → col 27 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl233 : col 5 = 1 → col 27 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl234 : col 5 = 2 → col 27 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl235 : col 5 = 0 → col 32 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl236 : col 5 = 1 → col 32 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl237 : col 5 = 2 → col 32 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl238 : col 5 = 0 → col 33 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl239 : col 5 = 1 → col 33 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl240 : col 5 = 2 → col 33 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl244 : col 6 = 0 → col 19 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl247 : col 6 = 0 → col 21 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl253 : col 6 = 0 → col 24 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl259 : col 8 = 0 → col 27 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl260 : col 8 = 1 → col 27 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl261 : col 8 = 2 → col 27 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl262 : col 8 = 0 → col 28 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl263 : col 8 = 1 → col 28 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl264 : col 8 = 2 → col 28 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl265 : col 8 = 0 → col 33 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl266 : col 8 = 1 → col 33 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl267 : col 8 = 2 → col 33 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl268 : col 8 = 0 → col 43 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl269 : col 8 = 1 → col 43 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl270 : col 8 = 2 → col 43 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl271 : col 9 = 0 → col 18 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl272 : col 9 = 1 → col 18 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl273 : col 9 = 2 → col 18 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl274 : col 9 = 0 → col 31 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl275 : col 9 = 1 → col 31 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl276 : col 9 = 2 → col 31 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl277 : col 9 = 0 → col 32 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl278 : col 9 = 1 → col 32 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl279 : col 9 = 2 → col 32 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl280 : col 10 = 0 → col 13 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl281 : col 10 = 1 → col 13 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl282 : col 10 = 2 → col 13 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl284 : col 10 = 1 → col 15 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl285 : col 10 = 2 → col 15 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl286 : col 10 = 0 → col 35 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl287 : col 10 = 1 → col 35 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl288 : col 10 = 2 → col 35 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl289 : col 10 = 0 → col 36 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl290 : col 10 = 1 → col 36 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl291 : col 10 = 2 → col 36 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl292 : col 11 = 0 → col 16 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl293 : col 11 = 1 → col 16 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl294 : col 11 = 2 → col 16 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl295 : col 11 = 0 → col 20 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl296 : col 11 = 1 → col 20 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl297 : col 11 = 2 → col 20 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl298 : col 11 = 0 → col 26 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl299 : col 11 = 1 → col 26 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl300 : col 11 = 2 → col 26 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl301 : col 11 = 0 → col 40 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl302 : col 11 = 1 → col 40 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl303 : col 11 = 2 → col 40 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl304 : col 12 = 0 → col 31 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl305 : col 12 = 1 → col 31 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl306 : col 12 = 2 → col 31 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl307 : col 12 = 0 → col 32 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl308 : col 12 = 1 → col 32 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl309 : col 12 = 2 → col 32 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl310 : col 12 = 0 → col 39 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl311 : col 12 = 1 → col 39 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl312 : col 12 = 2 → col 39 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl313 : col 13 = 0 → col 20 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl314 : col 13 = 1 → col 20 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl315 : col 13 = 2 → col 20 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl316 : col 13 = 0 → col 29 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl317 : col 13 = 1 → col 29 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl318 : col 13 = 2 → col 29 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl319 : col 14 = 0 → col 15 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl320 : col 14 = 1 → col 15 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl321 : col 14 = 2 → col 15 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl323 : col 14 = 1 → col 24 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl324 : col 14 = 2 → col 24 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl325 : col 14 = 0 → col 35 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl326 : col 14 = 1 → col 35 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl327 : col 14 = 2 → col 35 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl328 : col 15 = 0 → col 32 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl329 : col 15 = 1 → col 32 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl330 : col 15 = 2 → col 32 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl331 : col 16 = 0 → col 27 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl332 : col 16 = 1 → col 27 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl333 : col 16 = 2 → col 27 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl334 : col 16 = 0 → col 28 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl335 : col 16 = 1 → col 28 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl336 : col 16 = 2 → col 28 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl338 : col 17 = 1 → col 24 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl339 : col 17 = 2 → col 24 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl340 : col 17 = 0 → col 31 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl341 : col 17 = 1 → col 31 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl342 : col 17 = 2 → col 31 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl343 : col 17 = 0 → col 35 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl344 : col 17 = 1 → col 35 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl345 : col 17 = 2 → col 35 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl346 : col 17 = 0 → col 39 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl347 : col 17 = 1 → col 39 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl348 : col 17 = 2 → col 39 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl349 : col 18 = 0 → col 43 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl350 : col 18 = 1 → col 43 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl351 : col 18 = 2 → col 43 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl353 : col 19 = 1 → col 33 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl354 : col 19 = 2 → col 33 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl362 : col 19 = 1 → col 43 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl363 : col 19 = 2 → col 43 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl364 : col 20 = 0 → col 25 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl365 : col 20 = 1 → col 25 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl366 : col 20 = 2 → col 25 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl368 : col 21 = 1 → col 32 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl369 : col 21 = 2 → col 32 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl371 : col 21 = 1 → col 33 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl372 : col 21 = 2 → col 33 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl373 : col 22 = 0 → col 30 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl374 : col 22 = 1 → col 30 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl375 : col 22 = 2 → col 30 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl376 : col 22 = 0 → col 32 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl377 : col 22 = 1 → col 32 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl378 : col 22 = 2 → col 32 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl379 : col 22 = 0 → col 41 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl380 : col 22 = 1 → col 41 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl381 : col 22 = 2 → col 41 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl382 : col 25 = 0 → col 26 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl383 : col 25 = 1 → col 26 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl384 : col 25 = 2 → col 26 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl385 : col 25 = 0 → col 38 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl386 : col 25 = 1 → col 38 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl387 : col 25 = 2 → col 38 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl388 : col 26 = 0 → col 32 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl389 : col 26 = 1 → col 32 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl390 : col 26 = 2 → col 32 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl391 : col 27 = 0 → col 40 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl392 : col 27 = 1 → col 40 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl393 : col 27 = 2 → col 40 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl394 : col 28 = 0 → col 30 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl395 : col 28 = 1 → col 30 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl396 : col 28 = 2 → col 30 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl397 : col 28 = 0 → col 41 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl398 : col 28 = 1 → col 41 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl399 : col 28 = 2 → col 41 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl400 : col 29 = 0 → col 34 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl401 : col 29 = 1 → col 34 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl402 : col 29 = 2 → col 34 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl403 : col 29 = 0 → col 36 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl404 : col 29 = 1 → col 36 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl405 : col 29 = 2 → col 36 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl406 : col 30 = 0 → col 43 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl407 : col 30 = 1 → col 43 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl408 : col 30 = 2 → col 43 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl409 : col 32 = 0 → col 34 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl410 : col 32 = 1 → col 34 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl411 : col 32 = 2 → col 34 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl412 : col 32 = 0 → col 36 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl413 : col 32 = 1 → col 36 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl414 : col 32 = 2 → col 36 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl415 : col 32 = 0 → col 38 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl416 : col 32 = 1 → col 38 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl417 : col 32 = 2 → col 38 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl418 : col 32 = 0 → col 40 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl419 : col 32 = 1 → col 40 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl420 : col 32 = 2 → col 40 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl421 : col 34 = 0 → col 41 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl422 : col 34 = 1 → col 41 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl423 : col 34 = 2 → col 41 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl427 : col 38 = 0 → col 39 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl428 : col 38 = 1 → col 39 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl429 : col 38 = 2 → col 39 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl434 : col 2 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl202 a0 p0
  have cl435 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl244 p0 a0
  have cl436 : col 21 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl247 p0 a0
  have cl438 : col 24 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl253 p0 a0
  have cl441 : col 32 = 0 → col 27 ≠ 2 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl235 hu a0
    let p1 := fun hu => cl376 hu a0
    let p2 := fun hu => cl381 hu a2
    let p3 := of_not_ne (fun hu => cl90 p1 hu p2)
    let p4 := fun hu => cl374 p3 hu
    let p5 := fun hu => cl408 hu a3
    let p6 := of_not_ne (fun hu => cl122 hu p4 p5)
    let p7 := fun hu => cl394 hu p6
    let p8 := fun hu => cl399 hu a2
    let p9 := of_not_ne (fun hu => cl114 p7 hu p8)
    let p10 := fun hu => cl263 hu p9
    let p11 := fun hu => cl270 hu a3
    let p12 := of_not_ne (fun hu => cl34 hu p10 p11)
    let p13 := fun hu => cl259 p12 hu
    let p14 := of_not_ne (fun hu => cl110 p13 hu a1)
    let p15 := fun hu => cl233 hu p14
    let p16 := fun hu => cl265 p12 hu
    let p17 := fun hu => cl435 hu
    let p18 := fun hu => cl363 hu a3
    let p19 := of_not_ne (fun hu => cl78 p17 hu p18)
    let p20 := fun hu => cl353 p19 hu
    let p21 := of_not_ne (fun hu => cl134 p16 p20 hu)
    let p22 := fun hu => cl240 hu p21
    cl22 p0 p15 p22
  have cl442 : col 25 = 1 → col 20 ≠ 0 → col 13 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl194 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu p0 a3)
    let p2 := fun hu => cl190 p1 hu
    let p3 := fun hu => cl365 hu a0
    let p4 := of_not_ne (fun hu => cl82 a1 p3 hu)
    let p5 := fun hu => cl315 hu p4
    cl54 p2 a2 p5
  have cl443 : col 29 = 1 → col 25 ≠ 0 → col 1 ≠ 2 → col 26 ≠ 1 → col 11 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl185 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu p0 a5)
    let p2 := fun hu => cl181 p1 hu
    let p3 := fun hu => cl317 hu a0
    let p4 := fun hu => cl442 hu p2 p3 a2
    let p5 := of_not_ne (fun hu => cl102 a1 p4 hu)
    let p6 := fun hu => cl384 p5 hu
    let p7 := of_not_ne (fun hu => cl106 hu a3 p6)
    let p8 := fun hu => cl298 hu p7
    let p9 := fun hu => cl366 hu p5
    let p10 := of_not_ne (fun hu => cl82 p2 hu p9)
    let p11 := fun hu => cl296 hu p10
    cl46 p8 p11 a4
  have cl444 : col 13 = 1 → col 10 ≠ 0 → col 1 ≠ 2 → col 32 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl329 hu a3
    let p1 := fun hu => cl281 hu a0
    let p2 := of_not_ne (fun hu => cl42 a1 p1 hu)
    let p3 := fun hu => cl285 p2 hu
    let p4 := of_not_ne (fun hu => cl62 hu p0 p3)
    let p5 := fun hu => cl319 hu p4
    let p6 := fun hu => cl191 hu a0
    let p7 := of_not_ne (fun hu => cl6 hu p6 a2)
    let p8 := fun hu => cl196 p7 hu
    let p9 := fun hu => cl288 p2 hu
    let p10 := of_not_ne (fun hu => cl142 p8 hu p9)
    let p11 := fun hu => cl326 hu p10
    let p12 := fun hu => cl434 hu
    let p13 := fun hu => cl209 hu a3
    let p14 := of_not_ne (fun hu => cl10 p12 p13 hu)
    let p15 := fun hu => cl207 p14 hu
    cl58 p5 p11 p15
  have cl445 : col 39 = 2 → col 29 ≠ 0 → col 32 = 1 → col 11 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl389 hu a2
    let p1 := fun hu => cl416 a2 hu
    let p2 := fun hu => cl429 hu a0
    let p3 := of_not_ne (fun hu => cl154 hu p1 p2)
    let p4 := fun hu => cl385 hu p3
    let p5 := fun hu => cl413 a2 hu
    let p6 := fun hu => cl201 hu a0
    let p7 := fun hu => cl443 hu p4 p6 p0 a3 a4
    let p8 := of_not_ne (fun hu => cl118 a1 p7 hu)
    let p9 := fun hu => cl405 p8 hu
    let p10 := of_not_ne (fun hu => cl146 hu p5 p9)
    let p11 := fun hu => cl289 hu p10
    let p12 := fun hu => cl444 hu p11 p6 a2
    let p13 := fun hu => cl318 hu p8
    let p14 := of_not_ne (fun hu => cl54 hu p12 p13)
    let p15 := fun hu => cl313 p14 hu
    let p16 := fun hu => cl442 hu p15 p12 p6
    let p17 := of_not_ne (fun hu => cl102 p4 p16 hu)
    let p18 := fun hu => cl384 p17 hu
    let p19 := of_not_ne (fun hu => cl106 hu p0 p18)
    let p20 := fun hu => cl298 hu p19
    let p21 := fun hu => cl366 hu p17
    let p22 := of_not_ne (fun hu => cl82 p15 hu p21)
    let p23 := fun hu => cl296 hu p22
    cl46 p20 p23 a3
  have cl446 : col 24 = 2 → col 31 ≠ 2 → col 17 ≠ 0 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl228 hu a0
    let p1 := of_not_ne (fun hu => cl18 hu a3 p0)
    let p2 := fun hu => cl229 p1 hu
    let p3 := fun hu => cl339 hu a0
    let p4 := of_not_ne (fun hu => cl70 a2 hu p3)
    let p5 := fun hu => cl341 p4 hu
    cl126 p2 p5 a1
  have cl447 : col 1 = 1 → col 39 ≠ 2 → col 14 ≠ 2 → col 12 ≠ 1 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl200 a0 hu
    let p2 := of_not_ne (fun hu => cl158 hu p1 a1)
    let p3 := fun hu => cl310 hu p2
    let p4 := of_not_ne (fun hu => cl50 p3 a3 hu)
    let p5 := fun hu => cl306 p4 hu
    let p6 := fun hu => cl346 hu p2
    let p7 := fun hu => cl446 hu p5 p6 a4
    let p8 := of_not_ne (fun hu => cl98 p0 hu p7)
    let p9 := fun hu => cl323 hu p8
    let p10 := of_not_ne (fun hu => cl58 hu p9 a2)
    let p11 := fun hu => cl325 p10 hu
    let p12 := fun hu => cl197 a0 hu
    let p13 := fun hu => cl338 hu p8
    let p14 := of_not_ne (fun hu => cl70 p6 p13 hu)
    let p15 := fun hu => cl345 p14 hu
    cl142 p11 p12 p15
  have cl448 : col 1 ≠ 2 → col 13 ≠ 1 → col 1 ≠ 1 → col 29 ≠ 0 → col 26 ≠ 1 → col 11 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl6 hu a2 a0)
    let p1 := fun hu => cl190 p0 hu
    let p2 := of_not_ne (fun hu => cl54 p1 a1 hu)
    let p3 := fun hu => cl193 p0 hu
    let p4 := fun hu => cl443 hu p3 a0 a4 a5 a6
    let p5 := of_not_ne (fun hu => cl118 a3 p4 hu)
    cl318 p2 p5
  have cl449 : col 14 = 0 → col 10 ≠ 0 → col 35 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl325 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 hu a2)
    let p2 := fun hu => cl287 hu p1
    let p3 := fun hu => cl319 a0 hu
    let p4 := of_not_ne (fun hu => cl62 p3 a3 hu)
    let p5 := fun hu => cl285 hu p4
    cl42 a1 p2 p5
  have cl450 : col 13 ≠ 1 → col 39 ≠ 2 → col 29 ≠ 0 → col 14 ≠ 2 → col 26 ≠ 1 → col 15 ≠ 1 → col 12 ≠ 1 → col 11 ≠ 2 → col 0 ≠ 2 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl447 hu a1 a3 a6 a9
    let p2 := of_not_ne (fun hu => cl448 hu a0 p1 a2 a4 a7 a8)
    let p3 := fun hu => cl192 p2 hu
    let p4 := of_not_ne (fun hu => cl54 hu a0 p3)
    let p5 := fun hu => cl280 hu p4
    let p6 := fun hu => cl198 p2 hu
    let p7 := fun hu => cl449 hu p5 p6 a5
    let p8 := of_not_ne (fun hu => cl58 p7 hu a3)
    let p9 := fun hu => cl323 p8 hu
    let p10 := of_not_ne (fun hu => cl98 p0 p9 hu)
    let p11 := fun hu => cl326 p8 hu
    let p12 := of_not_ne (fun hu => cl142 hu p11 p6)
    let p13 := fun hu => cl343 hu p12
    let p14 := of_not_ne (fun hu => cl446 p10 hu p13 a9)
    let p15 := fun hu => cl306 hu p14
    let p16 := of_not_ne (fun hu => cl50 hu a6 p15)
    let p17 := fun hu => cl339 hu p10
    let p18 := of_not_ne (fun hu => cl70 p13 hu p17)
    let p19 := fun hu => cl347 p18 hu
    let p20 := of_not_ne (fun hu => cl158 hu p19 a1)
    cl310 p16 p20
  have cl451 : col 40 = 2 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl393 hu a0
    let p1 := fun hu => cl441 hu p0 a1 a2
    let p2 := fun hu => cl420 hu a0
    let p3 := of_not_ne (fun hu => cl130 p1 hu p2)
    let p4 := fun hu => cl308 hu p3
    let p5 := fun hu => cl438 hu
    let p6 := fun hu => cl413 p3 hu
    let p7 := fun hu => cl410 p3 hu
    let p8 := fun hu => cl423 hu a1
    let p9 := of_not_ne (fun hu => cl138 hu p7 p8)
    let p10 := fun hu => cl400 hu p9
    let p11 := fun hu => cl303 hu a0
    let p12 := fun hu => cl189 hu a1
    let p13 := fun hu => cl445 hu p10 p3 p11 p12
    let p14 := fun hu => cl434 hu
    let p15 := fun hu => cl209 hu p3
    let p16 := of_not_ne (fun hu => cl10 p14 p15 hu)
    let p17 := fun hu => cl207 p16 hu
    let p18 := fun hu => cl389 hu p3
    let p19 := fun hu => cl329 hu p3
    let p20 := fun hu => cl435 hu
    let p21 := fun hu => cl363 hu a2
    let p22 := of_not_ne (fun hu => cl78 p20 hu p21)
    let p23 := fun hu => cl224 hu p22
    let p24 := of_not_ne (fun hu => cl450 hu p13 p10 p17 p18 p19 p4 p11 p12 p23)
    let p25 := fun hu => cl317 p24 hu
    let p26 := of_not_ne (fun hu => cl118 p10 p25 hu)
    let p27 := fun hu => cl405 p26 hu
    let p28 := of_not_ne (fun hu => cl146 hu p6 p27)
    let p29 := fun hu => cl289 hu p28
    let p30 := of_not_ne (fun hu => cl444 p24 p29 hu p3)
    let p31 := fun hu => cl198 p30 hu
    let p32 := fun hu => cl449 hu p29 p31 p19
    let p33 := of_not_ne (fun hu => cl58 p32 hu p17)
    let p34 := fun hu => cl323 p33 hu
    let p35 := of_not_ne (fun hu => cl98 p5 p34 hu)
    let p36 := fun hu => cl326 p33 hu
    let p37 := of_not_ne (fun hu => cl142 hu p36 p31)
    let p38 := fun hu => cl343 hu p37
    let p39 := of_not_ne (fun hu => cl446 p35 hu p38 p23)
    let p40 := fun hu => cl306 hu p39
    let p41 := of_not_ne (fun hu => cl50 hu p4 p40)
    let p42 := fun hu => cl339 hu p35
    let p43 := of_not_ne (fun hu => cl70 p38 hu p42)
    let p44 := fun hu => cl347 p43 hu
    let p45 := of_not_ne (fun hu => cl158 hu p44 p13)
    cl310 p41 p45
  have cl452 : col 32 = 1 → col 40 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl419 a0 hu
    let p1 := of_not_ne (fun hu => cl162 hu p0 a1)
    let p2 := fun hu => cl391 hu p1
    let p3 := fun hu => cl435 hu
    let p4 := fun hu => cl363 hu a2
    let p5 := of_not_ne (fun hu => cl78 p3 hu p4)
    let p6 := fun hu => cl353 p5 hu
    let p7 := fun hu => cl436 hu
    let p8 := fun hu => cl368 hu a0
    let p9 := of_not_ne (fun hu => cl86 p7 p8 hu)
    let p10 := fun hu => cl372 p9 hu
    let p11 := of_not_ne (fun hu => cl134 hu p6 p10)
    let p12 := fun hu => cl265 hu p11
    let p13 := fun hu => cl270 hu a2
    let p14 := of_not_ne (fun hu => cl34 p12 hu p13)
    let p15 := fun hu => cl260 p14 hu
    let p16 := fun hu => cl238 hu p11
    let p17 := fun hu => cl236 hu a0
    let p18 := of_not_ne (fun hu => cl22 p16 p17 hu)
    let p19 := fun hu => cl234 p18 hu
    cl110 p2 p15 p19
  have cl453 : col 39 = 0 → col 17 ≠ 1 → col 31 ≠ 0 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl310 hu a0
    let p1 := of_not_ne (fun hu => cl50 p0 hu a3)
    let p2 := fun hu => cl305 p1 hu
    let p3 := fun hu => cl346 hu a0
    let p4 := of_not_ne (fun hu => cl70 p3 a1 hu)
    let p5 := fun hu => cl342 p4 hu
    cl126 a2 p2 p5
  have cl454 : col 25 = 1 → col 11 ≠ 1 → col 16 ≠ 0 → col 26 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl365 hu a0
    let p1 := fun hu => cl383 a0 hu
    let p2 := of_not_ne (fun hu => cl106 hu p1 a3)
    let p3 := fun hu => cl298 hu p2
    let p4 := of_not_ne (fun hu => cl46 p3 a1 hu)
    let p5 := fun hu => cl297 p4 hu
    let p6 := of_not_ne (fun hu => cl82 hu p0 p5)
    let p7 := fun hu => cl181 hu p6
    let p8 := fun hu => cl294 p4 hu
    let p9 := of_not_ne (fun hu => cl66 a2 hu p8)
    let p10 := fun hu => cl179 hu p9
    cl2 p7 p10 a4
  have cl455 : col 17 = 1 → col 14 ≠ 1 → col 35 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl344 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a2)
    let p2 := fun hu => cl325 hu p1
    let p3 := fun hu => cl438 hu
    let p4 := fun hu => cl338 a0 hu
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl324 hu p5
    cl58 p2 a1 p6
  have cl456 : col 39 = 0 → col 17 ≠ 1 → col 27 ≠ 2 → col 25 ≠ 2 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl441 hu a2 a4 a5
    let p1 := fun hu => cl451 hu a4 a5
    let p2 := fun hu => cl452 hu p1 a5
    let p3 := of_not_ne (fun hu => cl130 p0 p2 hu)
    let p4 := fun hu => cl309 hu p3
    let p5 := of_not_ne (fun hu => cl453 a0 a1 hu p4)
    let p6 := fun hu => cl274 hu p5
    let p7 := fun hu => cl279 hu p3
    let p8 := of_not_ne (fun hu => cl38 p6 hu p7)
    let p9 := fun hu => cl272 p8 hu
    let p10 := fun hu => cl351 hu a5
    let p11 := of_not_ne (fun hu => cl74 hu p9 p10)
    let p12 := fun hu => cl211 hu p11
    let p13 := fun hu => cl219 hu p3
    let p14 := of_not_ne (fun hu => cl14 p12 hu p13)
    let p15 := fun hu => cl215 p14 hu
    let p16 := fun hu => cl408 hu a5
    let p17 := of_not_ne (fun hu => cl122 hu p15 p16)
    let p18 := fun hu => cl394 hu p17
    let p19 := fun hu => cl399 hu a4
    let p20 := of_not_ne (fun hu => cl114 p18 hu p19)
    let p21 := fun hu => cl335 hu p20
    let p22 := fun hu => cl263 hu p20
    let p23 := fun hu => cl270 hu a5
    let p24 := of_not_ne (fun hu => cl34 hu p22 p23)
    let p25 := fun hu => cl259 p24 hu
    let p26 := of_not_ne (fun hu => cl110 p25 hu a2)
    let p27 := fun hu => cl392 p26 hu
    let p28 := of_not_ne (fun hu => cl162 hu p27 p1)
    let p29 := fun hu => cl301 hu p28
    let p30 := fun hu => cl427 hu a0
    let p31 := fun hu => cl417 p3 hu
    let p32 := of_not_ne (fun hu => cl154 p30 hu p31)
    let p33 := fun hu => cl386 hu p32
    let p34 := of_not_ne (fun hu => cl102 hu p33 a3)
    let p35 := fun hu => cl382 p34 hu
    let p36 := fun hu => cl390 hu p3
    let p37 := of_not_ne (fun hu => cl106 p35 hu p36)
    let p38 := fun hu => cl299 hu p37
    let p39 := of_not_ne (fun hu => cl46 p29 p38 hu)
    let p40 := fun hu => cl294 p39 hu
    let p41 := of_not_ne (fun hu => cl66 hu p21 p40)
    let p42 := fun hu => cl178 hu p41
    let p43 := fun hu => cl364 hu p34
    let p44 := fun hu => cl297 p39 hu
    let p45 := of_not_ne (fun hu => cl82 p43 hu p44)
    let p46 := fun hu => cl182 hu p45
    let p47 := fun hu => cl189 hu a4
    cl2 p42 p46 p47
  have cl457 : col 28 = 0 → col 25 = 1 → col 26 ≠ 2 → col 27 ≠ 2 → col 40 ≠ 2 → col 0 ≠ 2 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl262 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 hu a6)
    let p2 := fun hu => cl260 p1 hu
    let p3 := of_not_ne (fun hu => cl110 hu p2 a3)
    let p4 := fun hu => cl334 hu a0
    let p5 := of_not_ne (fun hu => cl454 a1 hu p4 a2 a5)
    let p6 := fun hu => cl302 p5 hu
    let p7 := of_not_ne (fun hu => cl162 hu p6 a4)
    cl391 p3 p7
  have cl458 : col 27 ≠ 2 → col 1 = 2 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl441 hu a0 a2 a3
    let p2 := fun hu => cl451 hu a2 a3
    let p3 := fun hu => cl452 hu p2 a3
    let p4 := of_not_ne (fun hu => cl130 p1 p3 hu)
    let p5 := fun hu => cl210 hu p4
    let p6 := of_not_ne (fun hu => cl10 p0 hu p5)
    let p7 := fun hu => cl206 p6 hu
    let p8 := fun hu => cl198 a1 hu
    let p9 := fun hu => cl455 hu p7 p8
    let p10 := fun hu => cl195 a1 hu
    let p11 := fun hu => cl456 hu p9 a0 p10 a2 a3
    let p12 := fun hu => cl201 a1 hu
    let p13 := of_not_ne (fun hu => cl158 p11 hu p12)
    let p14 := fun hu => cl311 hu p13
    let p15 := fun hu => cl309 hu p4
    let p16 := of_not_ne (fun hu => cl50 hu p14 p15)
    let p17 := fun hu => cl304 p16 hu
    let p18 := fun hu => cl428 hu p13
    let p19 := fun hu => cl417 p4 hu
    let p20 := of_not_ne (fun hu => cl154 hu p18 p19)
    let p21 := fun hu => cl385 hu p20
    let p22 := of_not_ne (fun hu => cl102 p21 hu p10)
    let p23 := fun hu => cl390 hu p4
    let p24 := fun hu => cl189 hu a2
    let p25 := fun hu => cl270 hu a3
    let p26 := fun hu => cl457 hu p22 p23 a0 p2 p24 p25
    let p27 := fun hu => cl399 hu a2
    let p28 := of_not_ne (fun hu => cl114 p26 hu p27)
    let p29 := fun hu => cl395 p28 hu
    let p30 := fun hu => cl408 hu a3
    let p31 := of_not_ne (fun hu => cl122 hu p29 p30)
    let p32 := fun hu => cl214 hu p31
    let p33 := fun hu => cl219 hu p4
    let p34 := of_not_ne (fun hu => cl14 p32 hu p33)
    let p35 := fun hu => cl212 p34 hu
    let p36 := fun hu => cl351 hu a3
    let p37 := of_not_ne (fun hu => cl74 hu p35 p36)
    let p38 := fun hu => cl271 hu p37
    let p39 := fun hu => cl279 hu p4
    let p40 := of_not_ne (fun hu => cl38 p38 hu p39)
    let p41 := fun hu => cl275 p40 hu
    let p42 := fun hu => cl220 hu p37
    let p43 := fun hu => cl435 hu
    let p44 := fun hu => cl363 hu a3
    let p45 := of_not_ne (fun hu => cl78 p43 hu p44)
    let p46 := fun hu => cl224 hu p45
    let p47 := of_not_ne (fun hu => cl18 p42 p46 hu)
    let p48 := fun hu => cl231 p47 hu
    cl126 p17 p41 p48
  have cl459 : col 18 = 0 → col 31 ≠ 0 → col 9 ≠ 2 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl271 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 hu a2)
    let p2 := fun hu => cl275 p1 hu
    let p3 := fun hu => cl220 hu a0
    let p4 := of_not_ne (fun hu => cl18 p3 a3 hu)
    let p5 := fun hu => cl231 p4 hu
    cl126 a1 p2 p5
  have cl460 : col 26 ≠ 2 → col 25 = 1 → col 1 = 2 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl386 a1 hu
    let p1 := fun hu => cl383 a1 hu
    let p2 := of_not_ne (fun hu => cl106 hu p1 a0)
    let p3 := fun hu => cl388 p2 hu
    let p4 := fun hu => cl451 hu a3 a4
    let p5 := fun hu => cl452 hu p4 a4
    let p6 := of_not_ne (fun hu => cl130 p3 p5 hu)
    let p7 := fun hu => cl417 p6 hu
    let p8 := of_not_ne (fun hu => cl154 hu p0 p7)
    let p9 := fun hu => cl427 p8 hu
    let p10 := fun hu => cl201 a2 hu
    let p11 := of_not_ne (fun hu => cl158 p9 hu p10)
    let p12 := fun hu => cl311 hu p11
    let p13 := fun hu => cl309 hu p6
    let p14 := of_not_ne (fun hu => cl50 hu p12 p13)
    let p15 := fun hu => cl304 p14 hu
    let p16 := fun hu => cl279 hu p6
    let p17 := fun hu => cl435 hu
    let p18 := fun hu => cl363 hu a4
    let p19 := of_not_ne (fun hu => cl78 p17 hu p18)
    let p20 := fun hu => cl224 hu p19
    let p21 := fun hu => cl459 hu p15 p16 p20
    let p22 := fun hu => cl351 hu a4
    let p23 := of_not_ne (fun hu => cl74 p21 hu p22)
    let p24 := fun hu => cl212 hu p23
    let p25 := fun hu => cl219 hu p6
    let p26 := of_not_ne (fun hu => cl14 hu p24 p25)
    let p27 := fun hu => cl214 p26 hu
    let p28 := fun hu => cl408 hu a4
    let p29 := of_not_ne (fun hu => cl122 p27 hu p28)
    let p30 := fun hu => cl395 hu p29
    let p31 := fun hu => cl399 hu a3
    let p32 := of_not_ne (fun hu => cl114 hu p30 p31)
    let p33 := fun hu => cl334 hu p32
    let p34 := fun hu => cl189 hu a3
    let p35 := of_not_ne (fun hu => cl454 a1 hu p33 a0 p34)
    let p36 := of_not_ne (fun hu => cl458 hu a2 a3 a4)
    let p37 := fun hu => cl333 hu p36
    let p38 := of_not_ne (fun hu => cl66 p33 hu p37)
    cl293 p35 p38
  have cl461 : col 26 = 2 → col 16 ≠ 2 → col 32 ≠ 1 → col 40 ≠ 2 → col 28 ≠ 2 → col 22 ≠ 2 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl390 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu a2 p0)
    let p2 := fun hu => cl418 p1 hu
    let p3 := of_not_ne (fun hu => cl162 p2 hu a3)
    let p4 := fun hu => cl302 hu p3
    let p5 := fun hu => cl300 hu a0
    let p6 := of_not_ne (fun hu => cl46 hu p4 p5)
    let p7 := fun hu => cl292 p6 hu
    let p8 := of_not_ne (fun hu => cl66 p7 hu a1)
    let p9 := fun hu => cl376 hu p1
    let p10 := of_not_ne (fun hu => cl90 p9 hu a5)
    let p11 := fun hu => cl374 p10 hu
    let p12 := of_not_ne (fun hu => cl122 hu p11 a6)
    let p13 := fun hu => cl394 hu p12
    let p14 := of_not_ne (fun hu => cl114 p13 hu a4)
    cl335 p8 p14
  have cl462 : col 16 = 0 → col 11 ≠ 1 → col 20 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl178 hu a0
    let p1 := of_not_ne (fun hu => cl2 p0 hu a3)
    let p2 := fun hu => cl182 p1 hu
    let p3 := fun hu => cl292 hu a0
    let p4 := of_not_ne (fun hu => cl46 p3 a1 hu)
    let p5 := fun hu => cl297 p4 hu
    cl82 a2 p2 p5
  have cl463 : col 1 = 2 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl458 hu a0 a1 a2)
    let p1 := fun hu => cl333 hu p0
    let p2 := fun hu => cl451 hu a1 a2
    let p3 := fun hu => cl452 hu p2 a2
    let p4 := fun hu => cl399 hu a1
    let p5 := fun hu => cl381 hu a1
    let p6 := fun hu => cl408 hu a2
    let p7 := fun hu => cl461 hu p1 p3 p2 p4 p5 p6
    let p8 := fun hu => cl460 p7 hu a0 a1 a2
    let p9 := fun hu => cl195 a0 hu
    let p10 := of_not_ne (fun hu => cl102 hu p8 p9)
    let p11 := fun hu => cl382 p10 hu
    let p12 := of_not_ne (fun hu => cl106 p11 hu p7)
    let p13 := fun hu => cl299 hu p12
    let p14 := fun hu => cl364 hu p10
    let p15 := fun hu => cl189 hu a1
    let p16 := fun hu => cl462 hu p13 p14 p15
    let p17 := of_not_ne (fun hu => cl66 p16 hu p1)
    let p18 := fun hu => cl335 p17 hu
    let p19 := of_not_ne (fun hu => cl114 hu p18 p4)
    let p20 := fun hu => cl394 p19 hu
    let p21 := of_not_ne (fun hu => cl122 p20 hu p6)
    let p22 := fun hu => cl215 hu p21
    let p23 := fun hu => cl374 hu p21
    let p24 := of_not_ne (fun hu => cl90 hu p23 p5)
    let p25 := fun hu => cl376 p24 hu
    let p26 := of_not_ne (fun hu => cl130 p25 p3 hu)
    let p27 := fun hu => cl219 hu p26
    let p28 := of_not_ne (fun hu => cl14 hu p22 p27)
    let p29 := fun hu => cl211 p28 hu
    let p30 := fun hu => cl351 hu a2
    let p31 := of_not_ne (fun hu => cl74 p29 hu p30)
    let p32 := fun hu => cl272 hu p31
    let p33 := fun hu => cl279 hu p26
    let p34 := of_not_ne (fun hu => cl38 hu p32 p33)
    let p35 := fun hu => cl385 p10 hu
    let p36 := fun hu => cl417 p26 hu
    let p37 := of_not_ne (fun hu => cl154 p35 hu p36)
    let p38 := fun hu => cl428 p37 hu
    let p39 := fun hu => cl201 a0 hu
    let p40 := of_not_ne (fun hu => cl158 hu p38 p39)
    let p41 := fun hu => cl434 hu
    let p42 := fun hu => cl210 hu p26
    let p43 := of_not_ne (fun hu => cl10 p41 hu p42)
    let p44 := fun hu => cl206 p43 hu
    let p45 := fun hu => cl198 a0 hu
    let p46 := fun hu => cl455 hu p44 p45
    let p47 := fun hu => cl309 hu p26
    let p48 := of_not_ne (fun hu => cl453 p40 p46 hu p47)
    cl274 p34 p48
  have cl464 : col 10 = 0 → col 13 ≠ 1 → col 36 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl289 a0 hu
    let p1 := of_not_ne (fun hu => cl146 p0 hu a2)
    let p2 := fun hu => cl404 hu p1
    let p3 := fun hu => cl280 a0 hu
    let p4 := of_not_ne (fun hu => cl54 p3 a1 hu)
    let p5 := fun hu => cl318 p4 hu
    cl118 a3 p2 p5
  have cl465 : col 35 ≠ 2 → col 1 = 1 → col 31 ≠ 0 → col 14 ≠ 1 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl197 a1 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a0)
    let p2 := fun hu => cl343 hu p1
    let p3 := fun hu => cl455 hu a3 a0
    let p4 := of_not_ne (fun hu => cl70 p2 p3 hu)
    let p5 := fun hu => cl453 hu p3 a2 a4
    let p6 := fun hu => cl200 a1 hu
    let p7 := of_not_ne (fun hu => cl158 p5 p6 hu)
    cl348 p4 p7
  have cl466 : col 1 = 1 → col 31 ≠ 0 → col 14 ≠ 1 → col 36 ≠ 2 → col 15 ≠ 2 → col 12 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl465 hu a0 a1 a2 a5)
    let p1 := fun hu => cl327 hu p0
    let p2 := of_not_ne (fun hu => cl58 hu a2 p1)
    let p3 := fun hu => cl319 p2 hu
    let p4 := fun hu => cl191 a0 hu
    let p5 := fun hu => cl464 hu p4 a3 a6
    let p6 := fun hu => cl288 hu p0
    let p7 := of_not_ne (fun hu => cl42 p5 hu p6)
    let p8 := fun hu => cl284 p7 hu
    cl62 p3 p8 a4
  have cl467 : col 16 ≠ 2 → col 16 ≠ 0 → col 11 ≠ 1 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl66 a1 hu a0)
    let p1 := fun hu => cl179 hu p0
    let p2 := fun hu => cl189 hu a3
    let p3 := of_not_ne (fun hu => cl2 hu p1 p2)
    let p4 := fun hu => cl181 p3 hu
    let p5 := fun hu => cl335 p0 hu
    let p6 := fun hu => cl399 hu a3
    let p7 := of_not_ne (fun hu => cl114 hu p5 p6)
    let p8 := fun hu => cl394 p7 hu
    let p9 := fun hu => cl408 hu a4
    let p10 := of_not_ne (fun hu => cl122 p8 hu p9)
    let p11 := fun hu => cl215 hu p10
    let p12 := fun hu => cl374 hu p10
    let p13 := fun hu => cl381 hu a3
    let p14 := of_not_ne (fun hu => cl90 hu p12 p13)
    let p15 := fun hu => cl376 p14 hu
    let p16 := fun hu => cl451 hu a3 a4
    let p17 := fun hu => cl452 hu p16 a4
    let p18 := of_not_ne (fun hu => cl130 p15 p17 hu)
    let p19 := fun hu => cl219 hu p18
    let p20 := of_not_ne (fun hu => cl14 hu p11 p19)
    let p21 := fun hu => cl211 p20 hu
    let p22 := fun hu => cl351 hu a4
    let p23 := of_not_ne (fun hu => cl74 p21 hu p22)
    let p24 := fun hu => cl272 hu p23
    let p25 := fun hu => cl279 hu p18
    let p26 := of_not_ne (fun hu => cl38 hu p24 p25)
    let p27 := fun hu => cl274 p26 hu
    let p28 := fun hu => cl434 hu
    let p29 := fun hu => cl210 hu p18
    let p30 := of_not_ne (fun hu => cl10 p28 hu p29)
    let p31 := fun hu => cl206 p30 hu
    let p32 := fun hu => cl414 p18 hu
    let p33 := fun hu => cl330 hu p18
    let p34 := fun hu => cl309 hu p18
    let p35 := fun hu => cl184 p3 hu
    let p36 := fun hu => cl466 hu p27 p31 p32 p33 p34 p35
    let p37 := fun hu => cl463 hu a3 a4
    let p38 := of_not_ne (fun hu => cl6 hu p36 p37)
    let p39 := fun hu => cl193 p38 hu
    let p40 := fun hu => cl461 hu a0 p17 p16 p6 p13 p9
    let p41 := fun hu => cl454 hu a2 a1 p40 p2
    let p42 := of_not_ne (fun hu => cl102 p39 p41 hu)
    let p43 := fun hu => cl366 hu p42
    let p44 := of_not_ne (fun hu => cl82 p4 hu p43)
    let p45 := fun hu => cl314 hu p44
    let p46 := fun hu => cl464 hu p45 p32 p35
    let p47 := fun hu => cl190 p38 hu
    let p48 := of_not_ne (fun hu => cl54 p47 p45 hu)
    let p49 := fun hu => cl282 hu p48
    let p50 := of_not_ne (fun hu => cl42 p46 hu p49)
    let p51 := fun hu => cl284 p50 hu
    let p52 := of_not_ne (fun hu => cl62 hu p51 p33)
    let p53 := fun hu => cl319 hu p52
    let p54 := fun hu => cl196 p38 hu
    let p55 := fun hu => cl287 p50 hu
    let p56 := of_not_ne (fun hu => cl142 p54 p55 hu)
    let p57 := fun hu => cl327 hu p56
    cl58 p53 p31 p57
  have cl468 : col 1 = 0 → col 14 ≠ 1 → col 25 ≠ 1 → col 36 ≠ 2 → col 15 ≠ 2 → col 20 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl193 a0 hu
    let p1 := of_not_ne (fun hu => cl102 p0 a2 hu)
    let p2 := fun hu => cl366 hu p1
    let p3 := of_not_ne (fun hu => cl82 a5 hu p2)
    let p4 := fun hu => cl314 hu p3
    let p5 := fun hu => cl182 hu p3
    let p6 := of_not_ne (fun hu => cl2 hu p5 a6)
    let p7 := fun hu => cl184 p6 hu
    let p8 := fun hu => cl464 hu p4 a3 p7
    let p9 := fun hu => cl190 a0 hu
    let p10 := of_not_ne (fun hu => cl54 p9 p4 hu)
    let p11 := fun hu => cl282 hu p10
    let p12 := of_not_ne (fun hu => cl42 p8 hu p11)
    let p13 := fun hu => cl284 p12 hu
    let p14 := of_not_ne (fun hu => cl62 hu p13 a4)
    let p15 := fun hu => cl319 hu p14
    let p16 := fun hu => cl196 a0 hu
    let p17 := fun hu => cl287 p12 hu
    let p18 := of_not_ne (fun hu => cl142 p16 p17 hu)
    let p19 := fun hu => cl327 hu p18
    cl58 p15 a1 p19
  have cl469 : col 16 ≠ 0 → col 11 ≠ 1 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl467 hu a0 a1 a2 a3)
    let p1 := fun hu => cl294 hu p0
    let p2 := of_not_ne (fun hu => cl46 hu a1 p1)
    let p3 := fun hu => cl295 p2 hu
    let p4 := fun hu => cl434 hu
    let p5 := fun hu => cl333 p0 hu
    let p6 := fun hu => cl441 hu p5 a2 a3
    let p7 := fun hu => cl451 hu a2 a3
    let p8 := fun hu => cl452 hu p7 a3
    let p9 := of_not_ne (fun hu => cl130 p6 p8 hu)
    let p10 := fun hu => cl210 hu p9
    let p11 := of_not_ne (fun hu => cl10 p4 hu p10)
    let p12 := fun hu => cl206 p11 hu
    let p13 := fun hu => cl390 hu p9
    let p14 := fun hu => cl189 hu a2
    let p15 := fun hu => cl454 hu a1 a0 p13 p14
    let p16 := fun hu => cl414 p9 hu
    let p17 := fun hu => cl330 hu p9
    let p18 := fun hu => cl468 hu p12 p15 p16 p17 p3 p14
    let p19 := fun hu => cl463 hu a2 a3
    let p20 := of_not_ne (fun hu => cl6 p18 hu p19)
    let p21 := fun hu => cl301 p2 hu
    let p22 := of_not_ne (fun hu => cl162 p21 hu p7)
    let p23 := fun hu => cl392 hu p22
    let p24 := of_not_ne (fun hu => cl110 hu p23 p5)
    let p25 := fun hu => cl259 hu p24
    let p26 := fun hu => cl270 hu a3
    let p27 := of_not_ne (fun hu => cl34 p25 hu p26)
    let p28 := fun hu => cl263 p27 hu
    let p29 := fun hu => cl399 hu a2
    let p30 := of_not_ne (fun hu => cl114 hu p28 p29)
    let p31 := fun hu => cl394 p30 hu
    let p32 := fun hu => cl408 hu a3
    let p33 := of_not_ne (fun hu => cl122 p31 hu p32)
    let p34 := fun hu => cl215 hu p33
    let p35 := fun hu => cl219 hu p9
    let p36 := of_not_ne (fun hu => cl14 hu p34 p35)
    let p37 := fun hu => cl211 p36 hu
    let p38 := fun hu => cl351 hu a3
    let p39 := of_not_ne (fun hu => cl74 p37 hu p38)
    let p40 := fun hu => cl272 hu p39
    let p41 := fun hu => cl279 hu p9
    let p42 := of_not_ne (fun hu => cl38 hu p40 p41)
    let p43 := fun hu => cl274 p42 hu
    let p44 := fun hu => cl309 hu p9
    let p45 := of_not_ne (fun hu => cl466 p20 p43 p12 p16 p17 p44 hu)
    let p46 := fun hu => cl184 hu p45
    let p47 := of_not_ne (fun hu => cl2 p46 hu p14)
    let p48 := fun hu => cl182 p47 hu
    let p49 := fun hu => cl316 hu p45
    let p50 := fun hu => cl191 p20 hu
    let p51 := of_not_ne (fun hu => cl54 p49 p50 hu)
    let p52 := fun hu => cl315 p51 hu
    cl82 p3 p48 p52
  have cl470 : col 32 = 2 → col 3 ≠ 0 → col 29 ≠ 1 → col 13 ≠ 0 → col 1 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl219 hu a0
    let p1 := of_not_ne (fun hu => cl14 a1 hu p0)
    let p2 := fun hu => cl212 p1 hu
    let p3 := fun hu => cl351 hu a5
    let p4 := of_not_ne (fun hu => cl74 hu p2 p3)
    let p5 := fun hu => cl279 hu a0
    let p6 := fun hu => cl435 hu
    let p7 := fun hu => cl363 hu a5
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl224 hu p8
    let p10 := of_not_ne (fun hu => cl459 p4 hu p5 p9)
    let p11 := fun hu => cl304 hu p10
    let p12 := fun hu => cl309 hu a0
    let p13 := of_not_ne (fun hu => cl50 p11 hu p12)
    let p14 := fun hu => cl311 p13 hu
    let p15 := fun hu => cl340 hu p10
    let p16 := fun hu => cl438 hu
    let p17 := fun hu => cl220 hu p4
    let p18 := of_not_ne (fun hu => cl18 p17 p9 hu)
    let p19 := fun hu => cl228 p18 hu
    let p20 := of_not_ne (fun hu => cl98 p16 hu p19)
    let p21 := fun hu => cl338 hu p20
    let p22 := of_not_ne (fun hu => cl70 p15 p21 hu)
    let p23 := fun hu => cl348 p22 hu
    let p24 := of_not_ne (fun hu => cl158 hu p14 p23)
    let p25 := fun hu => cl199 hu p24
    let p26 := of_not_ne (fun hu => cl6 p25 hu a4)
    let p27 := fun hu => cl191 p26 hu
    let p28 := of_not_ne (fun hu => cl54 a3 p27 hu)
    let p29 := fun hu => cl318 p28 hu
    let p30 := of_not_ne (fun hu => cl118 hu a2 p29)
    let p31 := fun hu => cl403 p30 hu
    let p32 := fun hu => cl197 p26 hu
    let p33 := fun hu => cl345 p22 hu
    let p34 := of_not_ne (fun hu => cl142 hu p32 p33)
    let p35 := fun hu => cl286 hu p34
    let p36 := fun hu => cl282 hu p28
    let p37 := of_not_ne (fun hu => cl42 p35 hu p36)
    let p38 := fun hu => cl290 p37 hu
    let p39 := fun hu => cl414 a0 hu
    cl146 p31 p38 p39
  have cl471 : col 31 = 0 → col 17 ≠ 2 → col 4 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl340 hu a0
    let p1 := of_not_ne (fun hu => cl70 p0 hu a1)
    let p2 := fun hu => cl438 hu
    let p3 := fun hu => cl128 a0 hu
    let p4 := fun hu => cl446 hu p3 p0 a2
    let p5 := of_not_ne (fun hu => cl98 p2 hu p4)
    cl338 p1 p5
  have cl472 : col 9 ≠ 2 → col 31 ≠ 0 → col 9 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl38 a2 hu a0)
    let p1 := fun hu => cl272 p0 hu
    let p2 := fun hu => cl351 hu a3
    let p3 := of_not_ne (fun hu => cl74 hu p1 p2)
    let p4 := fun hu => cl435 hu
    let p5 := fun hu => cl363 hu a3
    let p6 := of_not_ne (fun hu => cl78 p4 hu p5)
    let p7 := fun hu => cl224 hu p6
    cl459 p3 a1 a0 p7
  have cl473 : col 35 = 2 → col 1 = 1 → col 32 = 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl307 hu a2
    let p1 := fun hu => cl345 hu a0
    let p2 := fun hu => cl435 hu
    let p3 := fun hu => cl363 hu a3
    let p4 := of_not_ne (fun hu => cl78 p2 hu p3)
    let p5 := fun hu => cl224 hu p4
    let p6 := fun hu => cl471 hu p1 p5
    let p7 := fun hu => cl277 hu a2
    let p8 := of_not_ne (fun hu => cl472 hu p6 p7 a3)
    let p9 := fun hu => cl276 p8 hu
    let p10 := of_not_ne (fun hu => cl126 p6 hu p9)
    let p11 := fun hu => cl305 hu p10
    let p12 := of_not_ne (fun hu => cl50 p0 p11 hu)
    let p13 := fun hu => cl327 hu a0
    let p14 := of_not_ne (fun hu => cl447 a1 hu p13 p11 p5)
    cl312 p12 p14
  have cl474 : col 1 = 1 → col 32 = 0 → col 13 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl197 a0 hu
    let p2 := fun hu => cl473 hu a0 a1 a3
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl325 hu p3
    let p5 := fun hu => cl328 hu a1
    let p6 := fun hu => cl286 hu p3
    let p7 := fun hu => cl191 a0 hu
    let p8 := of_not_ne (fun hu => cl54 a2 p7 hu)
    let p9 := fun hu => cl282 hu p8
    let p10 := of_not_ne (fun hu => cl42 p6 hu p9)
    let p11 := fun hu => cl284 p10 hu
    let p12 := of_not_ne (fun hu => cl62 p5 p11 hu)
    let p13 := fun hu => cl321 hu p12
    let p14 := of_not_ne (fun hu => cl58 p4 hu p13)
    let p15 := fun hu => cl323 p14 hu
    let p16 := of_not_ne (fun hu => cl98 p0 p15 hu)
    let p17 := fun hu => cl339 hu p16
    let p18 := fun hu => cl435 hu
    let p19 := fun hu => cl363 hu a3
    let p20 := of_not_ne (fun hu => cl78 p18 hu p19)
    let p21 := fun hu => cl224 hu p20
    let p22 := fun hu => cl471 hu p17 p21
    let p23 := fun hu => cl277 hu a1
    let p24 := of_not_ne (fun hu => cl472 hu p22 p23 a3)
    let p25 := fun hu => cl343 hu p3
    let p26 := of_not_ne (fun hu => cl446 p16 hu p25 p21)
    cl276 p24 p26
  have cl475 : col 11 ≠ 1 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl451 hu a1 a2
    let p1 := fun hu => cl452 hu p0 a2
    let p2 := of_not_ne (fun hu => cl469 hu a0 a1 a2)
    let p3 := fun hu => cl334 p2 hu
    let p4 := fun hu => cl399 hu a1
    let p5 := of_not_ne (fun hu => cl114 p3 hu p4)
    let p6 := fun hu => cl395 p5 hu
    let p7 := fun hu => cl408 hu a2
    let p8 := of_not_ne (fun hu => cl122 hu p6 p7)
    let p9 := fun hu => cl214 hu p8
    let p10 := fun hu => cl178 hu p2
    let p11 := fun hu => cl189 hu a1
    let p12 := of_not_ne (fun hu => cl2 p10 hu p11)
    let p13 := fun hu => cl185 p12 hu
    let p14 := of_not_ne (fun hu => cl462 p2 a0 hu p11)
    let p15 := fun hu => cl313 hu p14
    let p16 := fun hu => cl463 hu a1 a2
    let p17 := fun hu => cl470 hu p9 p13 p15 p16 a2
    let p18 := of_not_ne (fun hu => cl130 hu p1 p17)
    let p19 := fun hu => cl474 hu p18 p15 a2
    let p20 := of_not_ne (fun hu => cl6 hu p19 p16)
    let p21 := fun hu => cl199 p20 hu
    let p22 := fun hu => cl415 p18 hu
    let p23 := fun hu => cl364 p14 hu
    let p24 := fun hu => cl388 hu p18
    let p25 := fun hu => cl68 p2 hu
    let p26 := fun hu => cl381 hu a1
    let p27 := fun hu => cl461 hu p25 p1 p0 p4 p26 p7
    let p28 := of_not_ne (fun hu => cl106 p24 hu p27)
    let p29 := fun hu => cl383 hu p28
    let p30 := of_not_ne (fun hu => cl102 p23 p29 hu)
    let p31 := fun hu => cl387 p30 hu
    let p32 := of_not_ne (fun hu => cl154 p22 hu p31)
    let p33 := fun hu => cl428 p32 hu
    let p34 := of_not_ne (fun hu => cl158 p21 p33 hu)
    let p35 := fun hu => cl348 hu p34
    let p36 := fun hu => cl435 hu
    let p37 := fun hu => cl363 hu a2
    let p38 := of_not_ne (fun hu => cl78 p36 hu p37)
    let p39 := fun hu => cl224 hu p38
    let p40 := fun hu => cl471 hu p35 p39
    let p41 := fun hu => cl307 hu p18
    let p42 := fun hu => cl312 hu p34
    let p43 := of_not_ne (fun hu => cl50 p41 hu p42)
    let p44 := fun hu => cl305 p43 hu
    let p45 := fun hu => cl277 hu p18
    let p46 := of_not_ne (fun hu => cl472 hu p40 p45 a2)
    let p47 := fun hu => cl276 p46 hu
    cl126 p40 p44 p47
  have cl476 : col 28 = 0 → col 27 ≠ 0 → col 16 ≠ 1 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl262 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 hu a3)
    let p2 := fun hu => cl260 p1 hu
    let p3 := fun hu => cl334 hu a0
    let p4 := of_not_ne (fun hu => cl66 p3 a2 hu)
    let p5 := fun hu => cl333 p4 hu
    cl110 a1 p2 p5
  have cl477 : col 41 = 2 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl475 hu a0 a1)
    let p1 := fun hu => cl302 p0 hu
    let p2 := fun hu => cl451 hu a0 a1
    let p3 := of_not_ne (fun hu => cl162 hu p1 p2)
    let p4 := fun hu => cl418 hu p3
    let p5 := fun hu => cl452 hu p2 a1
    let p6 := of_not_ne (fun hu => cl130 p4 p5 hu)
    let p7 := fun hu => cl391 hu p3
    let p8 := fun hu => cl293 p0 hu
    let p9 := fun hu => cl270 hu a1
    let p10 := fun hu => cl476 hu p7 p8 p9
    let p11 := fun hu => cl399 hu a0
    let p12 := of_not_ne (fun hu => cl114 p10 hu p11)
    let p13 := fun hu => cl395 p12 hu
    let p14 := fun hu => cl408 hu a1
    let p15 := of_not_ne (fun hu => cl122 hu p13 p14)
    let p16 := fun hu => cl214 hu p15
    let p17 := fun hu => cl299 p0 hu
    let p18 := fun hu => cl390 hu p6
    let p19 := of_not_ne (fun hu => cl106 hu p17 p18)
    let p20 := fun hu => cl382 hu p19
    let p21 := fun hu => cl463 hu a0 a1
    let p22 := fun hu => cl49 p0 hu
    let p23 := fun hu => cl189 hu a0
    let p24 := fun hu => cl443 hu p20 p21 p17 p22 p23
    let p25 := of_not_ne (fun hu => cl470 p6 p16 p24 hu p21 a1)
    let p26 := fun hu => cl313 p25 hu
    let p27 := fun hu => cl296 p0 hu
    let p28 := of_not_ne (fun hu => cl82 p26 p27 hu)
    let p29 := fun hu => cl55 p25 hu
    let p30 := fun hu => cl442 hu p26 p29 p21
    let p31 := of_not_ne (fun hu => cl102 p20 p30 hu)
    cl366 p28 p31
  have cl478 : col 32 = 2 → col 28 = 1 → col 11 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl395 a1 hu
    let p1 := fun hu => cl408 hu a3
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl214 hu p2
    let p4 := fun hu => cl398 a1 hu
    let p5 := fun hu => cl477 hu a3
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl421 hu p6
    let p8 := fun hu => cl411 a0 hu
    let p9 := of_not_ne (fun hu => cl138 p7 hu p8)
    let p10 := fun hu => cl401 hu p9
    let p11 := fun hu => cl299 a2 hu
    let p12 := fun hu => cl390 hu a0
    let p13 := of_not_ne (fun hu => cl106 hu p11 p12)
    let p14 := fun hu => cl382 hu p13
    let p15 := fun hu => cl219 hu a0
    let p16 := of_not_ne (fun hu => cl14 p3 hu p15)
    let p17 := fun hu => cl212 p16 hu
    let p18 := fun hu => cl351 hu a3
    let p19 := of_not_ne (fun hu => cl74 hu p17 p18)
    let p20 := fun hu => cl279 hu a0
    let p21 := fun hu => cl435 hu
    let p22 := fun hu => cl363 hu a3
    let p23 := of_not_ne (fun hu => cl78 p21 hu p22)
    let p24 := fun hu => cl224 hu p23
    let p25 := of_not_ne (fun hu => cl459 p19 hu p20 p24)
    let p26 := fun hu => cl304 hu p25
    let p27 := fun hu => cl309 hu a0
    let p28 := of_not_ne (fun hu => cl50 p26 hu p27)
    let p29 := fun hu => cl311 p28 hu
    let p30 := of_not_ne (fun hu => cl471 p25 hu p24)
    let p31 := fun hu => cl348 p30 hu
    let p32 := of_not_ne (fun hu => cl158 hu p29 p31)
    let p33 := fun hu => cl427 hu p32
    let p34 := fun hu => cl417 a0 hu
    let p35 := of_not_ne (fun hu => cl154 p33 hu p34)
    let p36 := fun hu => cl386 hu p35
    let p37 := of_not_ne (fun hu => cl102 p14 p36 hu)
    let p38 := fun hu => cl195 hu p37
    let p39 := of_not_ne (fun hu => cl470 a0 p3 p10 hu p38 a3)
    let p40 := fun hu => cl296 a2 hu
    let p41 := fun hu => cl366 hu p37
    let p42 := of_not_ne (fun hu => cl82 hu p40 p41)
    cl313 p39 p42
  have cl479 : col 28 = 1 → col 11 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl263 hu a0
    let p1 := fun hu => cl270 hu a2
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl259 p2 hu
    let p4 := fun hu => cl436 hu
    let p5 := fun hu => cl265 p2 hu
    let p6 := fun hu => cl435 hu
    let p7 := fun hu => cl363 hu a2
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl353 p8 hu
    let p10 := of_not_ne (fun hu => cl134 p5 p9 hu)
    let p11 := fun hu => cl372 hu p10
    let p12 := of_not_ne (fun hu => cl86 p4 hu p11)
    let p13 := fun hu => cl368 p12 hu
    let p14 := fun hu => cl478 hu a0 a1 a2
    let p15 := of_not_ne (fun hu => cl130 hu p13 p14)
    let p16 := fun hu => cl235 hu p15
    let p17 := fun hu => cl240 hu p10
    let p18 := of_not_ne (fun hu => cl22 p16 hu p17)
    let p19 := fun hu => cl233 p18 hu
    let p20 := fun hu => cl418 p15 hu
    let p21 := fun hu => cl302 a1 hu
    let p22 := of_not_ne (fun hu => cl162 p20 p21 hu)
    let p23 := fun hu => cl393 hu p22
    cl110 p3 p19 p23
  have cl480 : col 35 ≠ 2 → col 14 ≠ 2 → col 35 ≠ 1 → col 15 ≠ 1 → col 10 ≠ 0 → col 9 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl438 hu
    let p1 := of_not_ne (fun hu => cl142 hu a2 a0)
    let p2 := fun hu => cl325 hu p1
    let p3 := of_not_ne (fun hu => cl58 p2 hu a1)
    let p4 := fun hu => cl323 p3 hu
    let p5 := of_not_ne (fun hu => cl98 p0 p4 hu)
    let p6 := fun hu => cl339 hu p5
    let p7 := fun hu => cl435 hu
    let p8 := fun hu => cl363 hu a6
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl224 hu p9
    let p11 := fun hu => cl471 hu p6 p10
    let p12 := of_not_ne (fun hu => cl472 hu p11 a5 a6)
    let p13 := fun hu => cl343 hu p1
    let p14 := of_not_ne (fun hu => cl446 p5 hu p13 p10)
    cl276 p12 p14
  have cl481 : col 32 = 0 → col 13 ≠ 2 → col 29 ≠ 0 → col 34 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl409 a0 hu
    let p1 := of_not_ne (fun hu => cl138 p0 a3 hu)
    let p2 := fun hu => cl402 hu p1
    let p3 := of_not_ne (fun hu => cl118 a2 hu p2)
    let p4 := fun hu => cl317 hu p3
    let p5 := of_not_ne (fun hu => cl54 hu p4 a1)
    let p6 := fun hu => cl190 hu p5
    let p7 := fun hu => cl328 hu a0
    let p8 := fun hu => cl280 hu p5
    let p9 := fun hu => cl412 a0 hu
    let p10 := fun hu => cl404 p3 hu
    let p11 := of_not_ne (fun hu => cl146 p9 p10 hu)
    let p12 := fun hu => cl291 hu p11
    let p13 := of_not_ne (fun hu => cl42 p8 hu p12)
    let p14 := fun hu => cl284 p13 hu
    let p15 := of_not_ne (fun hu => cl62 p7 p14 hu)
    let p16 := fun hu => cl321 hu p15
    let p17 := fun hu => cl287 p13 hu
    let p18 := fun hu => cl277 hu a0
    let p19 := of_not_ne (fun hu => cl480 hu p16 p17 p14 p8 p18 a4)
    let p20 := fun hu => cl473 p19 hu a0 a4
    let p21 := fun hu => cl198 hu p19
    cl6 p6 p20 p21
  have cl482 : col 28 = 0 → col 11 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl397 a0 hu
    let p1 := fun hu => cl477 hu a2
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl188 hu p2
    let p4 := fun hu => cl334 hu a0
    let p5 := fun hu => cl293 a1 hu
    let p6 := of_not_ne (fun hu => cl66 p4 p5 hu)
    let p7 := fun hu => cl180 hu p6
    let p8 := of_not_ne (fun hu => cl2 hu p3 p7)
    let p9 := fun hu => cl181 p8 hu
    let p10 := fun hu => cl296 a1 hu
    let p11 := of_not_ne (fun hu => cl82 p9 p10 hu)
    let p12 := fun hu => cl315 hu p11
    let p13 := fun hu => cl184 p8 hu
    let p14 := fun hu => cl422 hu p2
    let p15 := fun hu => cl481 hu p12 p13 p14 a2
    let p16 := fun hu => cl270 hu a2
    let p17 := of_not_ne (fun hu => cl476 a0 hu p5 p16)
    let p18 := fun hu => cl391 p17 hu
    let p19 := fun hu => cl302 a1 hu
    let p20 := of_not_ne (fun hu => cl162 p18 p19 hu)
    let p21 := fun hu => cl420 hu p20
    let p22 := of_not_ne (fun hu => cl130 p15 hu p21)
    let p23 := fun hu => cl308 hu p22
    let p24 := fun hu => cl438 hu
    let p25 := fun hu => cl413 p22 hu
    let p26 := fun hu => cl49 a1 hu
    let p27 := fun hu => cl445 hu p13 p22 p26 p7
    let p28 := fun hu => cl434 hu
    let p29 := fun hu => cl209 hu p22
    let p30 := of_not_ne (fun hu => cl10 p28 p29 hu)
    let p31 := fun hu => cl207 p30 hu
    let p32 := fun hu => cl299 a1 hu
    let p33 := fun hu => cl329 hu p22
    let p34 := fun hu => cl435 hu
    let p35 := fun hu => cl363 hu a2
    let p36 := of_not_ne (fun hu => cl78 p34 hu p35)
    let p37 := fun hu => cl224 hu p36
    let p38 := of_not_ne (fun hu => cl450 hu p27 p13 p31 p32 p33 p23 p26 p7 p37)
    let p39 := fun hu => cl317 p38 hu
    let p40 := of_not_ne (fun hu => cl118 p13 p39 hu)
    let p41 := fun hu => cl405 p40 hu
    let p42 := of_not_ne (fun hu => cl146 hu p25 p41)
    let p43 := fun hu => cl289 hu p42
    let p44 := of_not_ne (fun hu => cl444 p38 p43 hu p22)
    let p45 := fun hu => cl198 p44 hu
    let p46 := fun hu => cl449 hu p43 p45 p33
    let p47 := of_not_ne (fun hu => cl58 p46 hu p31)
    let p48 := fun hu => cl323 p47 hu
    let p49 := of_not_ne (fun hu => cl98 p24 p48 hu)
    let p50 := fun hu => cl326 p47 hu
    let p51 := of_not_ne (fun hu => cl142 hu p50 p45)
    let p52 := fun hu => cl343 hu p51
    let p53 := of_not_ne (fun hu => cl446 p49 hu p52 p37)
    let p54 := fun hu => cl306 hu p53
    let p55 := of_not_ne (fun hu => cl50 hu p23 p54)
    let p56 := fun hu => cl339 hu p49
    let p57 := of_not_ne (fun hu => cl70 p52 hu p56)
    let p58 := fun hu => cl347 p57 hu
    let p59 := of_not_ne (fun hu => cl158 hu p58 p27)
    cl310 p55 p59
  have cl483 : col 32 = 1 → col 27 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl363 hu a2
    let p2 := of_not_ne (fun hu => cl78 p0 hu p1)
    let p3 := fun hu => cl353 p2 hu
    let p4 := fun hu => cl436 hu
    let p5 := fun hu => cl368 hu a0
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl372 p6 hu
    let p8 := of_not_ne (fun hu => cl134 hu p3 p7)
    let p9 := fun hu => cl265 hu p8
    let p10 := of_not_ne (fun hu => cl452 a0 hu a2)
    let p11 := fun hu => cl393 hu p10
    let p12 := of_not_ne (fun hu => cl110 a1 hu p11)
    let p13 := fun hu => cl260 hu p12
    let p14 := fun hu => cl270 hu a2
    cl34 p9 p13 p14
  have cl484 : col 1 ≠ 2 → col 1 ≠ 0 → col 35 ≠ 2 → col 25 ≠ 0 → col 32 = 2 → col 20 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl6 a1 hu a0)
    let p1 := fun hu => cl434 hu
    let p2 := fun hu => cl210 hu a4
    let p3 := of_not_ne (fun hu => cl10 p1 hu p2)
    let p4 := fun hu => cl206 p3 hu
    let p5 := fun hu => cl309 hu a4
    let p6 := of_not_ne (fun hu => cl465 a2 p0 hu p4 p5)
    let p7 := fun hu => cl274 hu p6
    let p8 := fun hu => cl279 hu a4
    let p9 := of_not_ne (fun hu => cl38 p7 hu p8)
    let p10 := fun hu => cl272 p9 hu
    let p11 := fun hu => cl351 hu a6
    let p12 := of_not_ne (fun hu => cl74 hu p10 p11)
    let p13 := fun hu => cl211 hu p12
    let p14 := fun hu => cl219 hu a4
    let p15 := of_not_ne (fun hu => cl14 p13 hu p14)
    let p16 := fun hu => cl215 p15 hu
    let p17 := fun hu => cl408 hu a6
    let p18 := of_not_ne (fun hu => cl122 hu p16 p17)
    let p19 := fun hu => cl373 hu p18
    let p20 := fun hu => cl378 hu a4
    let p21 := of_not_ne (fun hu => cl90 p19 hu p20)
    let p22 := fun hu => cl194 p0 hu
    let p23 := of_not_ne (fun hu => cl102 a3 p22 hu)
    let p24 := fun hu => cl366 hu p23
    let p25 := of_not_ne (fun hu => cl82 hu a5 p24)
    let p26 := fun hu => cl313 hu p25
    let p27 := of_not_ne (fun hu => cl470 a4 p13 hu p26 a0 a6)
    let p28 := fun hu => cl401 p27 hu
    let p29 := fun hu => cl411 a4 hu
    let p30 := of_not_ne (fun hu => cl138 hu p28 p29)
    let p31 := fun hu => cl421 p30 hu
    let p32 := fun hu => cl477 hu a6
    let p33 := of_not_ne (fun hu => cl166 p31 hu p32)
    cl380 p21 p33
  have cl485 : col 35 = 0 → col 35 ≠ 2 → col 32 = 2 → col 11 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl296 a3 hu
    let p1 := fun hu => cl293 a3 hu
    let p2 := fun hu => cl482 hu a3 a4
    let p3 := fun hu => cl479 hu a3 a4
    let p4 := of_not_ne (fun hu => cl114 p2 p3 hu)
    let p5 := fun hu => cl336 hu p4
    let p6 := of_not_ne (fun hu => cl66 hu p1 p5)
    let p7 := fun hu => cl178 hu p6
    let p8 := fun hu => cl299 a3 hu
    let p9 := fun hu => cl390 hu a2
    let p10 := of_not_ne (fun hu => cl106 hu p8 p9)
    let p11 := fun hu => cl382 hu p10
    let p12 := fun hu => cl196 hu a0
    let p13 := of_not_ne (fun hu => cl484 hu p12 a1 p11 a2 p0 a4)
    let p14 := fun hu => cl195 p13 hu
    let p15 := of_not_ne (fun hu => cl102 p11 hu p14)
    let p16 := fun hu => cl386 p15 hu
    let p17 := fun hu => cl417 a2 hu
    let p18 := of_not_ne (fun hu => cl154 hu p16 p17)
    let p19 := fun hu => cl427 p18 hu
    let p20 := fun hu => cl201 p13 hu
    let p21 := of_not_ne (fun hu => cl158 p19 hu p20)
    let p22 := fun hu => cl311 hu p21
    let p23 := fun hu => cl309 hu a2
    let p24 := of_not_ne (fun hu => cl50 hu p22 p23)
    let p25 := fun hu => cl304 p24 hu
    let p26 := fun hu => cl279 hu a2
    let p27 := fun hu => cl435 hu
    let p28 := fun hu => cl363 hu a4
    let p29 := of_not_ne (fun hu => cl78 p27 hu p28)
    let p30 := fun hu => cl224 hu p29
    let p31 := fun hu => cl459 hu p25 p26 p30
    let p32 := fun hu => cl351 hu a4
    let p33 := of_not_ne (fun hu => cl74 p31 hu p32)
    let p34 := fun hu => cl212 hu p33
    let p35 := fun hu => cl219 hu a2
    let p36 := of_not_ne (fun hu => cl14 hu p34 p35)
    let p37 := fun hu => cl214 p36 hu
    let p38 := fun hu => cl408 hu a4
    let p39 := of_not_ne (fun hu => cl122 p37 hu p38)
    let p40 := fun hu => cl374 hu p39
    let p41 := fun hu => cl378 hu a2
    let p42 := of_not_ne (fun hu => cl90 hu p40 p41)
    let p43 := fun hu => cl379 p42 hu
    let p44 := fun hu => cl477 hu a4
    let p45 := of_not_ne (fun hu => cl166 p43 hu p44)
    let p46 := fun hu => cl188 hu p45
    let p47 := of_not_ne (fun hu => cl2 p7 p46 hu)
    let p48 := fun hu => cl183 p47 hu
    let p49 := of_not_ne (fun hu => cl82 hu p0 p48)
    let p50 := fun hu => cl313 hu p49
    let p51 := fun hu => cl422 hu p45
    let p52 := fun hu => cl411 a2 hu
    let p53 := of_not_ne (fun hu => cl138 hu p51 p52)
    let p54 := fun hu => cl400 hu p53
    let p55 := fun hu => cl186 p47 hu
    let p56 := of_not_ne (fun hu => cl118 p54 hu p55)
    let p57 := fun hu => cl317 hu p56
    let p58 := fun hu => cl192 p13 hu
    cl54 p50 p57 p58
  have cl486 : col 1 = 2 → col 32 = 2 → col 11 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl296 a2 hu
    let p1 := fun hu => cl293 a2 hu
    let p2 := fun hu => cl482 hu a2 a3
    let p3 := fun hu => cl479 hu a2 a3
    let p4 := of_not_ne (fun hu => cl114 p2 p3 hu)
    let p5 := fun hu => cl336 hu p4
    let p6 := of_not_ne (fun hu => cl66 hu p1 p5)
    let p7 := fun hu => cl178 hu p6
    let p8 := fun hu => cl299 a2 hu
    let p9 := fun hu => cl390 hu a1
    let p10 := of_not_ne (fun hu => cl106 hu p8 p9)
    let p11 := fun hu => cl382 hu p10
    let p12 := fun hu => cl195 a0 hu
    let p13 := of_not_ne (fun hu => cl102 p11 hu p12)
    let p14 := fun hu => cl386 p13 hu
    let p15 := fun hu => cl417 a1 hu
    let p16 := of_not_ne (fun hu => cl154 hu p14 p15)
    let p17 := fun hu => cl427 p16 hu
    let p18 := fun hu => cl201 a0 hu
    let p19 := of_not_ne (fun hu => cl158 p17 hu p18)
    let p20 := fun hu => cl311 hu p19
    let p21 := fun hu => cl309 hu a1
    let p22 := of_not_ne (fun hu => cl50 hu p20 p21)
    let p23 := fun hu => cl304 p22 hu
    let p24 := fun hu => cl279 hu a1
    let p25 := fun hu => cl435 hu
    let p26 := fun hu => cl363 hu a3
    let p27 := of_not_ne (fun hu => cl78 p25 hu p26)
    let p28 := fun hu => cl224 hu p27
    let p29 := fun hu => cl459 hu p23 p24 p28
    let p30 := fun hu => cl351 hu a3
    let p31 := of_not_ne (fun hu => cl74 p29 hu p30)
    let p32 := fun hu => cl212 hu p31
    let p33 := fun hu => cl219 hu a1
    let p34 := of_not_ne (fun hu => cl14 hu p32 p33)
    let p35 := fun hu => cl214 p34 hu
    let p36 := fun hu => cl408 hu a3
    let p37 := of_not_ne (fun hu => cl122 p35 hu p36)
    let p38 := fun hu => cl374 hu p37
    let p39 := fun hu => cl378 hu a1
    let p40 := of_not_ne (fun hu => cl90 hu p38 p39)
    let p41 := fun hu => cl379 p40 hu
    let p42 := fun hu => cl477 hu a3
    let p43 := of_not_ne (fun hu => cl166 p41 hu p42)
    let p44 := fun hu => cl188 hu p43
    let p45 := of_not_ne (fun hu => cl2 p7 p44 hu)
    let p46 := fun hu => cl183 p45 hu
    let p47 := of_not_ne (fun hu => cl82 hu p0 p46)
    let p48 := fun hu => cl313 hu p47
    let p49 := fun hu => cl422 hu p43
    let p50 := fun hu => cl411 a1 hu
    let p51 := of_not_ne (fun hu => cl138 hu p49 p50)
    let p52 := fun hu => cl400 hu p51
    let p53 := fun hu => cl186 p45 hu
    let p54 := of_not_ne (fun hu => cl118 p52 hu p53)
    let p55 := fun hu => cl317 hu p54
    let p56 := fun hu => cl192 a0 hu
    cl54 p48 p55 p56
  have cl487 : col 29 = 1 → col 13 ≠ 0 → col 10 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl317 hu a0
    let p1 := fun hu => cl119 hu a0
    let p2 := fun hu => cl464 hu p0 a3 p1
    let p3 := of_not_ne (fun hu => cl42 p2 a2 hu)
    let p4 := of_not_ne (fun hu => cl54 a1 p0 hu)
    cl282 p3 p4
  have cl488 : col 35 = 1 → col 1 ≠ 2 → col 32 = 2 → col 0 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl197 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu p0 a1)
    let p2 := fun hu => cl190 p1 hu
    let p3 := fun hu => cl287 hu a0
    let p4 := fun hu => cl414 a2 hu
    let p5 := fun hu => cl487 hu p2 p3 p4
    let p6 := of_not_ne (fun hu => cl470 a2 hu p5 p2 a1 a4)
    let p7 := fun hu => cl214 p6 hu
    let p8 := fun hu => cl408 hu a4
    let p9 := of_not_ne (fun hu => cl122 p7 hu p8)
    let p10 := fun hu => cl374 hu p9
    let p11 := fun hu => cl378 hu a2
    let p12 := of_not_ne (fun hu => cl90 hu p10 p11)
    let p13 := fun hu => cl379 p12 hu
    let p14 := fun hu => cl477 hu a4
    let p15 := of_not_ne (fun hu => cl166 p13 hu p14)
    let p16 := fun hu => cl422 hu p15
    let p17 := fun hu => cl411 a2 hu
    let p18 := of_not_ne (fun hu => cl138 hu p16 p17)
    let p19 := fun hu => cl400 hu p18
    let p20 := fun hu => cl188 hu p15
    let p21 := of_not_ne (fun hu => cl2 a3 p20 hu)
    let p22 := fun hu => cl186 p21 hu
    cl118 p19 p5 p22
  have cl489 : col 41 = 1 → col 29 ≠ 1 → col 34 ≠ 2 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl422 hu a0
    let p1 := of_not_ne (fun hu => cl138 hu p0 a2)
    let p2 := fun hu => cl400 hu p1
    let p3 := fun hu => cl188 hu a0
    let p4 := of_not_ne (fun hu => cl2 a3 p3 hu)
    let p5 := fun hu => cl186 p4 hu
    cl118 p2 a1 p5
  have cl490 : col 13 = 0 → col 1 ≠ 2 → col 25 ≠ 0 → col 20 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl313 a0 hu
    let p1 := of_not_ne (fun hu => cl82 p0 a3 hu)
    let p2 := fun hu => cl55 a0 hu
    let p3 := fun hu => cl442 hu p0 p2 a1
    let p4 := of_not_ne (fun hu => cl102 a2 p3 hu)
    cl366 p1 p4
  have cl491 : col 29 ≠ 1 → col 13 ≠ 0 → col 1 ≠ 2 → col 32 = 2 → col 0 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl411 a3 hu
    let p1 := fun hu => cl489 hu a0 p0 a4
    let p2 := fun hu => cl477 hu a5
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl379 hu p3
    let p5 := fun hu => cl378 hu a3
    let p6 := of_not_ne (fun hu => cl90 p4 hu p5)
    let p7 := of_not_ne (fun hu => cl470 a3 hu a0 a1 a2 a5)
    let p8 := fun hu => cl214 p7 hu
    let p9 := fun hu => cl408 hu a5
    let p10 := of_not_ne (fun hu => cl122 p8 hu p9)
    cl374 p6 p10
  have cl492 : col 32 = 2 → col 11 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl486 hu a0 a1 a2
    let p1 := fun hu => cl299 a1 hu
    let p2 := fun hu => cl390 hu a0
    let p3 := of_not_ne (fun hu => cl106 hu p1 p2)
    let p4 := fun hu => cl382 hu p3
    let p5 := fun hu => cl296 a1 hu
    let p6 := fun hu => cl490 hu p0 p4 p5
    let p7 := fun hu => cl293 a1 hu
    let p8 := fun hu => cl482 hu a1 a2
    let p9 := fun hu => cl479 hu a1 a2
    let p10 := of_not_ne (fun hu => cl114 p8 p9 hu)
    let p11 := fun hu => cl336 hu p10
    let p12 := of_not_ne (fun hu => cl66 hu p7 p11)
    let p13 := fun hu => cl178 hu p12
    let p14 := of_not_ne (fun hu => cl491 hu p6 p0 a0 p13 a2)
    let p15 := fun hu => cl414 a0 hu
    let p16 := of_not_ne (fun hu => cl487 p14 p6 hu p15)
    let p17 := fun hu => cl284 p16 hu
    let p18 := fun hu => cl330 hu a0
    let p19 := of_not_ne (fun hu => cl62 hu p17 p18)
    let p20 := fun hu => cl319 hu p19
    let p21 := fun hu => cl434 hu
    let p22 := fun hu => cl210 hu a0
    let p23 := of_not_ne (fun hu => cl10 p21 hu p22)
    let p24 := fun hu => cl206 p23 hu
    let p25 := of_not_ne (fun hu => cl58 p20 p24 hu)
    let p26 := fun hu => cl327 p25 hu
    let p27 := fun hu => cl485 hu p26 a0 a1 a2
    let p28 := fun hu => cl488 hu p0 a0 p13 a2
    cl142 p27 p28 p26
  have cl493 : col 11 = 1 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl293 a0 hu
    let p1 := fun hu => cl482 hu a0 a1
    let p2 := fun hu => cl479 hu a0 a1
    let p3 := of_not_ne (fun hu => cl114 p1 p2 hu)
    let p4 := fun hu => cl336 hu p3
    let p5 := of_not_ne (fun hu => cl66 hu p0 p4)
    let p6 := fun hu => cl331 p5 hu
    let p7 := fun hu => cl483 hu p6 a1
    let p8 := fun hu => cl492 hu a0 a1
    let p9 := of_not_ne (fun hu => cl130 hu p7 p8)
    let p10 := fun hu => cl418 p9 hu
    let p11 := fun hu => cl302 a0 hu
    let p12 := of_not_ne (fun hu => cl162 p10 p11 hu)
    let p13 := fun hu => cl393 hu p12
    let p14 := of_not_ne (fun hu => cl110 p6 hu p13)
    let p15 := fun hu => cl260 hu p14
    let p16 := fun hu => cl270 hu a1
    let p17 := of_not_ne (fun hu => cl34 hu p15 p16)
    let p18 := fun hu => cl265 p17 hu
    let p19 := fun hu => cl435 hu
    let p20 := fun hu => cl363 hu a1
    let p21 := of_not_ne (fun hu => cl78 p19 hu p20)
    let p22 := fun hu => cl353 p21 hu
    let p23 := fun hu => cl235 hu p9
    let p24 := fun hu => cl233 hu p14
    let p25 := of_not_ne (fun hu => cl22 p23 p24 hu)
    let p26 := fun hu => cl240 p25 hu
    cl134 p18 p22 p26
  have cl494 : col 39 = 2 → col 32 = 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl348 hu a0
    let p1 := fun hu => cl435 hu
    let p2 := fun hu => cl363 hu a2
    let p3 := of_not_ne (fun hu => cl78 p1 hu p2)
    let p4 := fun hu => cl224 hu p3
    let p5 := fun hu => cl471 hu p0 p4
    let p6 := fun hu => cl277 hu a1
    let p7 := of_not_ne (fun hu => cl472 hu p5 p6 a2)
    let p8 := fun hu => cl307 hu a1
    let p9 := fun hu => cl312 hu a0
    let p10 := of_not_ne (fun hu => cl50 p8 hu p9)
    let p11 := fun hu => cl305 p10 hu
    let p12 := of_not_ne (fun hu => cl126 p5 p11 hu)
    cl276 p7 p12
  have cl496 : col 13 = 2 → col 1 ≠ 0 → col 32 = 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl56 hu a0
    let p1 := fun hu => cl474 hu a2 p0 a3
    let p2 := fun hu => cl192 hu a0
    cl6 a1 p1 p2
  have cl497 : col 13 ≠ 0 → col 1 ≠ 0 → col 11 = 2 → col 32 = 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl496 hu a1 a3 a4
    let p1 := of_not_ne (fun hu => cl54 a0 hu p0)
    let p2 := fun hu => cl314 p1 hu
    let p3 := fun hu => cl297 a2 hu
    let p4 := of_not_ne (fun hu => cl82 hu p2 p3)
    let p5 := fun hu => cl388 hu a3
    let p6 := fun hu => cl300 a2 hu
    let p7 := of_not_ne (fun hu => cl106 p5 hu p6)
    let p8 := fun hu => cl383 hu p7
    let p9 := fun hu => cl474 hu a3 a0 a4
    let p10 := of_not_ne (fun hu => cl6 a1 p9 hu)
    let p11 := fun hu => cl195 p10 hu
    let p12 := of_not_ne (fun hu => cl102 hu p8 p11)
    cl364 p4 p12
  have cl498 : col 1 ≠ 0 → col 16 = 0 → col 32 = 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl292 hu a1
    let p1 := fun hu => cl493 hu a3
    let p2 := of_not_ne (fun hu => cl46 p0 p1 hu)
    let p3 := of_not_ne (fun hu => cl497 hu a0 p2 a2 a3)
    let p4 := fun hu => cl316 p3 hu
    let p5 := fun hu => cl496 hu a0 a2 a3
    let p6 := of_not_ne (fun hu => cl481 a2 p5 p4 hu a3)
    let p7 := fun hu => cl401 hu p6
    let p8 := fun hu => cl313 p3 hu
    let p9 := of_not_ne (fun hu => cl462 a1 p1 p8 hu)
    let p10 := fun hu => cl186 p9 hu
    cl118 p4 p7 p10
  have cl499 : col 16 = 0 → col 32 = 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl498 hu a0 a1 a2)
    let p1 := fun hu => cl193 p0 hu
    let p2 := fun hu => cl388 hu a1
    let p3 := fun hu => cl292 hu a0
    let p4 := fun hu => cl493 hu a2
    let p5 := of_not_ne (fun hu => cl46 p3 p4 hu)
    let p6 := fun hu => cl300 p5 hu
    let p7 := of_not_ne (fun hu => cl106 p2 hu p6)
    let p8 := fun hu => cl383 hu p7
    let p9 := of_not_ne (fun hu => cl102 p1 p8 hu)
    let p10 := fun hu => cl415 a1 hu
    let p11 := fun hu => cl199 p0 hu
    let p12 := fun hu => cl494 hu a1 a2
    let p13 := of_not_ne (fun hu => cl158 p11 hu p12)
    let p14 := fun hu => cl428 hu p13
    let p15 := of_not_ne (fun hu => cl154 p10 p14 hu)
    cl387 p9 p15
  have cl500 : col 41 = 0 → col 0 ≠ 2 → col 32 = 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl235 hu a2
    let p1 := fun hu => cl397 hu a0
    let p2 := fun hu => cl499 hu a2 a3
    let p3 := fun hu => cl187 hu a0
    let p4 := of_not_ne (fun hu => cl2 p3 hu a1)
    let p5 := fun hu => cl179 p4 hu
    let p6 := of_not_ne (fun hu => cl66 p2 p5 hu)
    let p7 := fun hu => cl336 p6 hu
    let p8 := of_not_ne (fun hu => cl114 p1 hu p7)
    let p9 := fun hu => cl263 hu p8
    let p10 := fun hu => cl270 hu a3
    let p11 := of_not_ne (fun hu => cl34 hu p9 p10)
    let p12 := fun hu => cl259 p11 hu
    let p13 := fun hu => cl333 p6 hu
    let p14 := of_not_ne (fun hu => cl110 p12 hu p13)
    let p15 := fun hu => cl233 hu p14
    let p16 := fun hu => cl265 p11 hu
    let p17 := fun hu => cl435 hu
    let p18 := fun hu => cl363 hu a3
    let p19 := of_not_ne (fun hu => cl78 p17 hu p18)
    let p20 := fun hu => cl353 p19 hu
    let p21 := of_not_ne (fun hu => cl134 p16 p20 hu)
    let p22 := fun hu => cl240 hu p21
    cl22 p0 p15 p22
  have cl501 : col 20 = 2 → col 32 = 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl183 hu a0
    let p1 := fun hu => cl500 hu p0 a1 a2
    let p2 := fun hu => cl477 hu a2
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl188 hu p3
    let p5 := of_not_ne (fun hu => cl2 hu p4 p0)
    let p6 := fun hu => cl315 hu a0
    let p7 := fun hu => cl422 hu p3
    let p8 := of_not_ne (fun hu => cl481 a1 p6 hu p7 a2)
    cl184 p5 p8
  have cl502 : col 0 ≠ 2 → col 25 ≠ 2 → col 32 = 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl500 hu a0 a2 a3
    let p1 := fun hu => cl477 hu a3
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl188 hu p2
    let p4 := of_not_ne (fun hu => cl2 hu p3 a0)
    let p5 := fun hu => cl184 p4 hu
    let p6 := fun hu => cl422 hu p2
    let p7 := of_not_ne (fun hu => cl481 a2 hu p5 p6 a3)
    let p8 := of_not_ne (fun hu => cl496 p7 hu a2 a3)
    let p9 := fun hu => cl193 p8 hu
    let p10 := fun hu => cl181 p4 hu
    let p11 := fun hu => cl501 hu a2 a3
    let p12 := of_not_ne (fun hu => cl82 p10 hu p11)
    let p13 := fun hu => cl365 p12 hu
    cl102 p9 p13 a1
  have cl503 : col 13 = 2 → col 25 ≠ 2 → col 32 = 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl496 a0 hu a2 a3)
    let p1 := fun hu => cl193 p0 hu
    let p2 := of_not_ne (fun hu => cl102 p1 hu a1)
    let p3 := fun hu => cl57 hu a0
    let p4 := fun hu => cl192 hu a0
    let p5 := of_not_ne (fun hu => cl442 p2 hu p3 p4)
    let p6 := fun hu => cl295 hu p5
    let p7 := fun hu => cl493 hu a3
    let p8 := fun hu => cl388 hu a2
    let p9 := fun hu => cl383 p2 hu
    let p10 := of_not_ne (fun hu => cl106 p8 p9 hu)
    let p11 := fun hu => cl300 hu p10
    cl46 p6 p7 p11
  have cl504 : col 20 = 0 → col 25 ≠ 2 → col 26 ≠ 0 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl364 a0 hu
    let p1 := of_not_ne (fun hu => cl102 p0 hu a1)
    let p2 := fun hu => cl383 p1 hu
    let p3 := fun hu => cl295 hu a0
    let p4 := of_not_ne (fun hu => cl46 p3 a3 hu)
    let p5 := fun hu => cl300 p4 hu
    cl106 a2 p2 p5
  have cl505 : col 25 ≠ 2 → col 32 = 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl388 hu a1
    let p1 := fun hu => cl493 hu a2
    let p2 := fun hu => cl504 hu a0 p0 p1
    let p3 := fun hu => cl501 hu a1 a2
    let p4 := of_not_ne (fun hu => cl82 p2 hu p3)
    let p5 := fun hu => cl314 hu p4
    let p6 := fun hu => cl503 hu a0 a1 a2
    let p7 := of_not_ne (fun hu => cl54 hu p5 p6)
    let p8 := fun hu => cl316 p7 hu
    let p9 := of_not_ne (fun hu => cl502 hu a0 a1 a2)
    let p10 := fun hu => cl186 p9 hu
    let p11 := of_not_ne (fun hu => cl118 p8 hu p10)
    let p12 := of_not_ne (fun hu => cl481 a1 p6 p8 hu a2)
    cl401 p11 p12
  have cl506 : col 32 = 0 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl415 a0 hu
    let p1 := of_not_ne (fun hu => cl505 hu a0 a1)
    let p2 := fun hu => cl387 p1 hu
    let p3 := of_not_ne (fun hu => cl154 p0 hu p2)
    let p4 := fun hu => cl428 p3 hu
    let p5 := fun hu => cl494 hu a0 a1
    let p6 := of_not_ne (fun hu => cl158 hu p4 p5)
    let p7 := fun hu => cl199 hu p6
    let p8 := fun hu => cl496 hu p7 a0 a1
    let p9 := fun hu => cl195 hu p1
    let p10 := of_not_ne (fun hu => cl6 p7 hu p9)
    let p11 := of_not_ne (fun hu => cl474 p10 a0 hu a1)
    let p12 := fun hu => cl316 p11 hu
    let p13 := of_not_ne (fun hu => cl481 a0 p8 p12 hu a1)
    let p14 := fun hu => cl422 p13 hu
    let p15 := fun hu => cl477 hu a1
    let p16 := of_not_ne (fun hu => cl166 hu p14 p15)
    let p17 := fun hu => cl401 hu p13
    let p18 := of_not_ne (fun hu => cl118 p12 p17 hu)
    let p19 := fun hu => cl186 hu p18
    cl500 p16 p19 a0 a1
  have cl507 : col 29 ≠ 0 → col 0 ≠ 2 → col 39 ≠ 0 → col 11 ≠ 2 → col 32 = 1 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl413 a4 hu
    let p1 := fun hu => cl445 hu a0 a4 a3 a1
    let p2 := fun hu => cl434 hu
    let p3 := fun hu => cl209 hu a4
    let p4 := of_not_ne (fun hu => cl10 p2 p3 hu)
    let p5 := fun hu => cl207 p4 hu
    let p6 := fun hu => cl389 hu a4
    let p7 := fun hu => cl329 hu a4
    let p8 := fun hu => cl308 hu a4
    let p9 := of_not_ne (fun hu => cl450 hu p1 a0 p5 p6 p7 p8 a3 a1 a5)
    let p10 := fun hu => cl317 p9 hu
    let p11 := of_not_ne (fun hu => cl118 a0 p10 hu)
    let p12 := fun hu => cl405 p11 hu
    let p13 := of_not_ne (fun hu => cl146 hu p0 p12)
    let p14 := fun hu => cl289 hu p13
    let p15 := of_not_ne (fun hu => cl444 p9 p14 hu a4)
    let p16 := fun hu => cl198 p15 hu
    let p17 := fun hu => cl449 hu p14 p16 p7
    let p18 := of_not_ne (fun hu => cl58 p17 hu p5)
    let p19 := fun hu => cl326 p18 hu
    let p20 := of_not_ne (fun hu => cl142 hu p19 p16)
    let p21 := fun hu => cl343 hu p20
    let p22 := of_not_ne (fun hu => cl158 a2 hu p1)
    let p23 := fun hu => cl347 hu p22
    let p24 := fun hu => cl438 hu
    let p25 := fun hu => cl323 p18 hu
    let p26 := of_not_ne (fun hu => cl98 p24 p25 hu)
    let p27 := fun hu => cl339 hu p26
    cl70 p21 p23 p27
  have cl508 : col 0 = 1 → col 28 ≠ 1 → col 16 ≠ 0 → col 41 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl188 a0 hu
    let p1 := of_not_ne (fun hu => cl166 hu p0 a3)
    let p2 := fun hu => cl397 hu p1
    let p3 := fun hu => cl179 a0 hu
    let p4 := of_not_ne (fun hu => cl66 a2 p3 hu)
    let p5 := fun hu => cl336 p4 hu
    cl114 p2 a1 p5
  have cl509 : col 0 ≠ 2 → col 0 ≠ 1 → col 11 ≠ 2 → col 32 = 1 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl438 hu
    let p1 := of_not_ne (fun hu => cl2 hu a1 a0)
    let p2 := fun hu => cl184 p1 hu
    let p3 := of_not_ne (fun hu => cl507 p2 a0 hu a2 a3 a4)
    let p4 := fun hu => cl310 hu p3
    let p5 := fun hu => cl308 hu a3
    let p6 := of_not_ne (fun hu => cl50 p4 p5 hu)
    let p7 := fun hu => cl306 p6 hu
    let p8 := fun hu => cl346 hu p3
    let p9 := fun hu => cl446 hu p7 p8 a4
    let p10 := of_not_ne (fun hu => cl98 p0 hu p9)
    let p11 := fun hu => cl323 hu p10
    let p12 := fun hu => cl434 hu
    let p13 := fun hu => cl209 hu a3
    let p14 := of_not_ne (fun hu => cl10 p12 p13 hu)
    let p15 := fun hu => cl207 p14 hu
    let p16 := of_not_ne (fun hu => cl58 hu p11 p15)
    let p17 := fun hu => cl413 a3 hu
    let p18 := fun hu => cl445 hu p2 a3 a2 a0
    let p19 := fun hu => cl389 hu a3
    let p20 := fun hu => cl329 hu a3
    let p21 := of_not_ne (fun hu => cl450 hu p18 p2 p15 p19 p20 p5 a2 a0 a4)
    let p22 := fun hu => cl317 p21 hu
    let p23 := of_not_ne (fun hu => cl118 p2 p22 hu)
    let p24 := fun hu => cl405 p23 hu
    let p25 := of_not_ne (fun hu => cl146 hu p17 p24)
    let p26 := fun hu => cl289 hu p25
    let p27 := fun hu => cl199 hu p3
    let p28 := fun hu => cl447 hu p18 p15 p5 a4
    let p29 := of_not_ne (fun hu => cl6 p27 p28 hu)
    let p30 := fun hu => cl198 p29 hu
    cl449 p16 p26 p30 p20
  have cl510 : col 32 = 1 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl308 hu a0
    let p1 := fun hu => cl438 hu
    let p2 := fun hu => cl493 hu a1
    let p3 := of_not_ne (fun hu => cl452 a0 hu a1)
    let p4 := fun hu => cl303 hu p3
    let p5 := of_not_ne (fun hu => cl46 hu p2 p4)
    let p6 := fun hu => cl295 p5 hu
    let p7 := of_not_ne (fun hu => cl483 a0 hu a1)
    let p8 := fun hu => cl259 hu p7
    let p9 := fun hu => cl270 hu a1
    let p10 := of_not_ne (fun hu => cl34 p8 hu p9)
    let p11 := fun hu => cl263 p10 hu
    let p12 := fun hu => cl331 hu p7
    let p13 := fun hu => cl477 hu a1
    let p14 := fun hu => cl508 hu p11 p12 p13
    let p15 := fun hu => cl435 hu
    let p16 := fun hu => cl363 hu a1
    let p17 := of_not_ne (fun hu => cl78 p15 hu p16)
    let p18 := fun hu => cl224 hu p17
    let p19 := of_not_ne (fun hu => cl509 hu p14 p4 a0 p18)
    let p20 := fun hu => cl183 p19 hu
    let p21 := of_not_ne (fun hu => cl82 p6 hu p20)
    let p22 := fun hu => cl314 hu p21
    let p23 := fun hu => cl365 p21 hu
    let p24 := fun hu => cl298 p5 hu
    let p25 := fun hu => cl389 hu a0
    let p26 := of_not_ne (fun hu => cl106 p24 p25 hu)
    let p27 := fun hu => cl384 hu p26
    let p28 := of_not_ne (fun hu => cl102 hu p23 p27)
    let p29 := fun hu => cl193 hu p28
    let p30 := fun hu => cl385 p28 hu
    let p31 := fun hu => cl416 a0 hu
    let p32 := of_not_ne (fun hu => cl154 p30 p31 hu)
    let p33 := fun hu => cl429 p32 hu
    let p34 := fun hu => cl434 hu
    let p35 := fun hu => cl209 hu a0
    let p36 := of_not_ne (fun hu => cl10 p34 p35 hu)
    let p37 := fun hu => cl207 p36 hu
    let p38 := fun hu => cl447 hu p33 p37 p0 p18
    let p39 := of_not_ne (fun hu => cl6 p29 p38 hu)
    let p40 := fun hu => cl192 p39 hu
    let p41 := of_not_ne (fun hu => cl54 hu p22 p40)
    let p42 := fun hu => cl280 hu p41
    let p43 := fun hu => cl198 p39 hu
    let p44 := fun hu => cl329 hu a0
    let p45 := fun hu => cl449 hu p42 p43 p44
    let p46 := of_not_ne (fun hu => cl58 p45 hu p37)
    let p47 := fun hu => cl323 p46 hu
    let p48 := of_not_ne (fun hu => cl98 p1 p47 hu)
    let p49 := fun hu => cl326 p46 hu
    let p50 := of_not_ne (fun hu => cl142 hu p49 p43)
    let p51 := fun hu => cl343 hu p50
    let p52 := of_not_ne (fun hu => cl446 p48 hu p51 p18)
    let p53 := fun hu => cl306 hu p52
    let p54 := of_not_ne (fun hu => cl50 hu p0 p53)
    let p55 := fun hu => cl339 hu p48
    let p56 := of_not_ne (fun hu => cl70 p51 hu p55)
    let p57 := fun hu => cl347 p56 hu
    let p58 := of_not_ne (fun hu => cl158 hu p57 p33)
    cl310 p54 p58
  have cl511 : col 39 = 0 → col 1 = 2 → col 0 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl506 hu a3
    let p2 := fun hu => cl510 hu a3
    let p3 := of_not_ne (fun hu => cl130 p1 p2 hu)
    let p4 := fun hu => cl210 hu p3
    let p5 := of_not_ne (fun hu => cl10 p0 hu p4)
    let p6 := fun hu => cl206 p5 hu
    let p7 := fun hu => cl198 a1 hu
    let p8 := fun hu => cl455 hu p6 p7
    let p9 := fun hu => cl309 hu p3
    let p10 := of_not_ne (fun hu => cl453 a0 p8 hu p9)
    let p11 := fun hu => cl274 hu p10
    let p12 := fun hu => cl279 hu p3
    let p13 := of_not_ne (fun hu => cl38 p11 hu p12)
    let p14 := fun hu => cl272 p13 hu
    let p15 := fun hu => cl351 hu a3
    let p16 := of_not_ne (fun hu => cl74 hu p14 p15)
    let p17 := fun hu => cl211 hu p16
    let p18 := fun hu => cl219 hu p3
    let p19 := of_not_ne (fun hu => cl14 p17 hu p18)
    let p20 := fun hu => cl215 p19 hu
    let p21 := fun hu => cl408 hu a3
    let p22 := of_not_ne (fun hu => cl122 hu p20 p21)
    let p23 := fun hu => cl373 hu p22
    let p24 := fun hu => cl427 hu a0
    let p25 := fun hu => cl417 p3 hu
    let p26 := of_not_ne (fun hu => cl154 p24 hu p25)
    let p27 := fun hu => cl386 hu p26
    let p28 := fun hu => cl195 a1 hu
    let p29 := of_not_ne (fun hu => cl102 hu p27 p28)
    let p30 := fun hu => cl364 hu p29
    let p31 := fun hu => cl183 a2 hu
    let p32 := of_not_ne (fun hu => cl82 p30 hu p31)
    let p33 := fun hu => cl314 hu p32
    let p34 := fun hu => cl192 a1 hu
    let p35 := of_not_ne (fun hu => cl54 hu p33 p34)
    let p36 := fun hu => cl316 p35 hu
    let p37 := fun hu => cl186 a2 hu
    let p38 := of_not_ne (fun hu => cl118 p36 hu p37)
    let p39 := fun hu => cl401 p38 hu
    let p40 := fun hu => cl411 p3 hu
    let p41 := of_not_ne (fun hu => cl138 hu p39 p40)
    let p42 := fun hu => cl421 p41 hu
    let p43 := fun hu => cl189 a2 hu
    let p44 := of_not_ne (fun hu => cl166 p42 hu p43)
    let p45 := fun hu => cl380 hu p44
    let p46 := fun hu => cl378 hu p3
    cl90 p23 p45 p46
  have cl512 : col 1 = 2 → col 0 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl511 hu a0 a1 a2
    let p1 := fun hu => cl201 a0 hu
    let p2 := of_not_ne (fun hu => cl158 p0 hu p1)
    let p3 := fun hu => cl311 hu p2
    let p4 := fun hu => cl506 hu a2
    let p5 := fun hu => cl510 hu a2
    let p6 := of_not_ne (fun hu => cl130 p4 p5 hu)
    let p7 := fun hu => cl309 hu p6
    let p8 := of_not_ne (fun hu => cl50 hu p3 p7)
    let p9 := fun hu => cl304 p8 hu
    let p10 := fun hu => cl279 hu p6
    let p11 := fun hu => cl435 hu
    let p12 := fun hu => cl363 hu a2
    let p13 := of_not_ne (fun hu => cl78 p11 hu p12)
    let p14 := fun hu => cl224 hu p13
    let p15 := fun hu => cl459 hu p9 p10 p14
    let p16 := fun hu => cl351 hu a2
    let p17 := of_not_ne (fun hu => cl74 p15 hu p16)
    let p18 := fun hu => cl212 hu p17
    let p19 := fun hu => cl219 hu p6
    let p20 := of_not_ne (fun hu => cl14 hu p18 p19)
    let p21 := fun hu => cl214 p20 hu
    let p22 := fun hu => cl408 hu a2
    let p23 := of_not_ne (fun hu => cl122 p21 hu p22)
    let p24 := fun hu => cl374 hu p23
    let p25 := fun hu => cl378 hu p6
    let p26 := of_not_ne (fun hu => cl90 hu p24 p25)
    let p27 := fun hu => cl428 hu p2
    let p28 := fun hu => cl417 p6 hu
    let p29 := of_not_ne (fun hu => cl154 hu p27 p28)
    let p30 := fun hu => cl385 hu p29
    let p31 := fun hu => cl195 a0 hu
    let p32 := of_not_ne (fun hu => cl102 p30 hu p31)
    let p33 := fun hu => cl365 hu p32
    let p34 := fun hu => cl183 a1 hu
    let p35 := of_not_ne (fun hu => cl82 hu p33 p34)
    let p36 := fun hu => cl313 hu p35
    let p37 := fun hu => cl192 a0 hu
    let p38 := of_not_ne (fun hu => cl54 p36 hu p37)
    let p39 := fun hu => cl317 p38 hu
    let p40 := fun hu => cl411 p6 hu
    let p41 := fun hu => cl4 hu a1
    let p42 := fun hu => cl489 hu p39 p40 p41
    let p43 := fun hu => cl189 a1 hu
    let p44 := of_not_ne (fun hu => cl166 hu p42 p43)
    cl379 p26 p44
  have cl514 : col 13 ≠ 0 → col 0 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl512 hu a1 a2
    let p1 := fun hu => cl506 hu a2
    let p2 := fun hu => cl510 hu a2
    let p3 := of_not_ne (fun hu => cl130 p1 p2 hu)
    let p4 := fun hu => cl4 hu a1
    let p5 := of_not_ne (fun hu => cl491 hu a0 p0 p3 p4 a2)
    let p6 := fun hu => cl414 p3 hu
    let p7 := of_not_ne (fun hu => cl487 p5 a0 hu p6)
    let p8 := fun hu => cl284 p7 hu
    let p9 := fun hu => cl330 hu p3
    let p10 := of_not_ne (fun hu => cl62 hu p8 p9)
    let p11 := fun hu => cl319 hu p10
    let p12 := fun hu => cl434 hu
    let p13 := fun hu => cl210 hu p3
    let p14 := of_not_ne (fun hu => cl10 p12 hu p13)
    let p15 := fun hu => cl206 p14 hu
    let p16 := of_not_ne (fun hu => cl58 p11 p15 hu)
    let p17 := fun hu => cl327 p16 hu
    let p18 := fun hu => cl488 hu p0 p3 p4 a2
    let p19 := of_not_ne (fun hu => cl142 hu p18 p17)
    let p20 := fun hu => cl196 hu p19
    let p21 := of_not_ne (fun hu => cl6 p20 hu p0)
    let p22 := fun hu => cl309 hu p3
    let p23 := of_not_ne (fun hu => cl465 p17 p21 hu p15 p22)
    let p24 := fun hu => cl274 hu p23
    let p25 := fun hu => cl401 p5 hu
    let p26 := fun hu => cl411 p3 hu
    let p27 := of_not_ne (fun hu => cl138 hu p25 p26)
    let p28 := fun hu => cl421 p27 hu
    let p29 := fun hu => cl189 a1 hu
    let p30 := of_not_ne (fun hu => cl166 p28 hu p29)
    let p31 := fun hu => cl380 hu p30
    let p32 := fun hu => cl378 hu p3
    let p33 := of_not_ne (fun hu => cl90 hu p31 p32)
    let p34 := fun hu => cl373 p33 hu
    let p35 := fun hu => cl408 hu a2
    let p36 := of_not_ne (fun hu => cl122 p34 hu p35)
    let p37 := fun hu => cl215 hu p36
    let p38 := fun hu => cl219 hu p3
    let p39 := of_not_ne (fun hu => cl14 hu p37 p38)
    let p40 := fun hu => cl211 p39 hu
    let p41 := fun hu => cl351 hu a2
    let p42 := of_not_ne (fun hu => cl74 p40 hu p41)
    let p43 := fun hu => cl272 hu p42
    let p44 := fun hu => cl279 hu p3
    cl38 p24 p43 p44
  have cl515 : col 0 = 2 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl514 hu a0 a1)
    let p1 := fun hu => cl190 hu p0
    let p2 := fun hu => cl512 hu a0 a1
    let p3 := of_not_ne (fun hu => cl6 p1 hu p2)
    let p4 := fun hu => cl434 hu
    let p5 := fun hu => cl506 hu a1
    let p6 := fun hu => cl510 hu a1
    let p7 := of_not_ne (fun hu => cl130 p5 p6 hu)
    let p8 := fun hu => cl210 hu p7
    let p9 := of_not_ne (fun hu => cl10 p4 hu p8)
    let p10 := fun hu => cl206 p9 hu
    let p11 := fun hu => cl414 p7 hu
    let p12 := fun hu => cl330 hu p7
    let p13 := fun hu => cl309 hu p7
    let p14 := fun hu => cl316 p0 hu
    let p15 := of_not_ne (fun hu => cl466 p3 hu p10 p11 p12 p13 p14)
    let p16 := fun hu => cl274 hu p15
    let p17 := fun hu => cl279 hu p7
    let p18 := of_not_ne (fun hu => cl38 p16 hu p17)
    let p19 := fun hu => cl272 p18 hu
    let p20 := fun hu => cl351 hu a1
    let p21 := of_not_ne (fun hu => cl74 hu p19 p20)
    let p22 := fun hu => cl211 hu p21
    let p23 := fun hu => cl219 hu p7
    let p24 := of_not_ne (fun hu => cl14 p22 hu p23)
    let p25 := fun hu => cl186 a0 hu
    let p26 := of_not_ne (fun hu => cl118 p14 hu p25)
    let p27 := fun hu => cl401 p26 hu
    let p28 := fun hu => cl411 p7 hu
    let p29 := of_not_ne (fun hu => cl138 hu p27 p28)
    let p30 := fun hu => cl421 p29 hu
    let p31 := fun hu => cl189 a0 hu
    let p32 := of_not_ne (fun hu => cl166 p30 hu p31)
    let p33 := fun hu => cl380 hu p32
    let p34 := fun hu => cl378 hu p7
    let p35 := of_not_ne (fun hu => cl90 hu p33 p34)
    let p36 := fun hu => cl373 p35 hu
    let p37 := fun hu => cl408 hu a1
    let p38 := of_not_ne (fun hu => cl122 p36 hu p37)
    cl215 p24 p38
  have cl516 : col 13 = 0 → col 1 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl190 hu a0
    let p1 := of_not_ne (fun hu => cl6 p0 hu a1)
    let p2 := fun hu => cl434 hu
    let p3 := fun hu => cl506 hu a2
    let p4 := fun hu => cl510 hu a2
    let p5 := of_not_ne (fun hu => cl130 p3 p4 hu)
    let p6 := fun hu => cl210 hu p5
    let p7 := of_not_ne (fun hu => cl10 p2 hu p6)
    let p8 := fun hu => cl206 p7 hu
    let p9 := fun hu => cl414 p5 hu
    let p10 := fun hu => cl330 hu p5
    let p11 := fun hu => cl309 hu p5
    let p12 := fun hu => cl316 a0 hu
    let p13 := of_not_ne (fun hu => cl466 p1 hu p8 p9 p10 p11 p12)
    let p14 := fun hu => cl274 hu p13
    let p15 := fun hu => cl279 hu p5
    let p16 := of_not_ne (fun hu => cl38 p14 hu p15)
    let p17 := fun hu => cl272 p16 hu
    let p18 := fun hu => cl351 hu a2
    let p19 := of_not_ne (fun hu => cl74 hu p17 p18)
    let p20 := fun hu => cl211 hu p19
    let p21 := fun hu => cl219 hu p5
    let p22 := of_not_ne (fun hu => cl14 p20 hu p21)
    let p23 := fun hu => cl215 p22 hu
    let p24 := fun hu => cl408 hu a2
    let p25 := of_not_ne (fun hu => cl122 hu p23 p24)
    let p26 := fun hu => cl373 hu p25
    let p27 := fun hu => cl378 hu p5
    let p28 := of_not_ne (fun hu => cl90 p26 hu p27)
    let p29 := fun hu => cl380 p28 hu
    let p30 := fun hu => cl477 hu a2
    let p31 := of_not_ne (fun hu => cl166 hu p29 p30)
    let p32 := fun hu => cl187 hu p31
    let p33 := fun hu => cl515 hu a2
    let p34 := of_not_ne (fun hu => cl2 p32 hu p33)
    let p35 := fun hu => cl493 hu a2
    let p36 := fun hu => cl313 a0 hu
    let p37 := fun hu => cl462 hu p35 p36 p33
    let p38 := of_not_ne (fun hu => cl508 p34 hu p37 p30)
    let p39 := fun hu => cl263 hu p38
    let p40 := fun hu => cl270 hu a2
    let p41 := of_not_ne (fun hu => cl34 hu p39 p40)
    let p42 := fun hu => cl259 p41 hu
    let p43 := fun hu => cl179 p34 hu
    let p44 := of_not_ne (fun hu => cl66 p37 p43 hu)
    let p45 := fun hu => cl333 p44 hu
    let p46 := of_not_ne (fun hu => cl110 p42 hu p45)
    let p47 := fun hu => cl294 hu p44
    let p48 := of_not_ne (fun hu => cl46 hu p35 p47)
    let p49 := fun hu => cl301 p48 hu
    let p50 := fun hu => cl420 p5 hu
    let p51 := of_not_ne (fun hu => cl162 p49 hu p50)
    cl392 p46 p51
  have cl517 : col 0 ≠ 0 → col 1 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl515 hu a2
    let p1 := of_not_ne (fun hu => cl2 a0 hu p0)
    let p2 := fun hu => cl185 p1 hu
    let p3 := fun hu => cl516 hu a1 a2
    let p4 := fun hu => cl506 hu a2
    let p5 := fun hu => cl510 hu a2
    let p6 := of_not_ne (fun hu => cl130 p4 p5 hu)
    cl491 p2 p3 a1 p6 a0 a2
  have cl518 : col 1 ≠ 2 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl517 hu a0 a1)
    let p1 := fun hu => cl187 p0 hu
    let p2 := fun hu => cl477 hu a1
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl380 hu p3
    let p5 := fun hu => cl506 hu a1
    let p6 := fun hu => cl510 hu a1
    let p7 := of_not_ne (fun hu => cl130 p5 p6 hu)
    let p8 := fun hu => cl378 hu p7
    let p9 := of_not_ne (fun hu => cl90 hu p4 p8)
    let p10 := fun hu => cl373 p9 hu
    let p11 := fun hu => cl408 hu a1
    let p12 := of_not_ne (fun hu => cl122 p10 hu p11)
    let p13 := fun hu => cl215 hu p12
    let p14 := fun hu => cl219 hu p7
    let p15 := of_not_ne (fun hu => cl14 hu p13 p14)
    let p16 := fun hu => cl211 p15 hu
    let p17 := fun hu => cl434 hu
    let p18 := fun hu => cl210 hu p7
    let p19 := of_not_ne (fun hu => cl10 p17 hu p18)
    let p20 := fun hu => cl206 p19 hu
    let p21 := fun hu => cl493 hu a1
    let p22 := fun hu => cl178 p0 hu
    let p23 := fun hu => cl390 hu p7
    let p24 := fun hu => cl515 hu a1
    let p25 := fun hu => cl454 hu p21 p22 p23 p24
    let p26 := fun hu => cl414 p7 hu
    let p27 := fun hu => cl330 hu p7
    let p28 := fun hu => cl181 p0 hu
    let p29 := fun hu => cl468 hu p20 p25 p26 p27 p28 p24
    let p30 := of_not_ne (fun hu => cl6 p29 hu a0)
    let p31 := fun hu => cl309 hu p7
    let p32 := fun hu => cl184 p0 hu
    let p33 := of_not_ne (fun hu => cl466 p30 hu p20 p26 p27 p31 p32)
    let p34 := fun hu => cl274 hu p33
    let p35 := fun hu => cl279 hu p7
    let p36 := of_not_ne (fun hu => cl38 p34 hu p35)
    let p37 := fun hu => cl272 p36 hu
    let p38 := fun hu => cl351 hu a1
    cl74 p16 p37 p38
  have cl519 : col 41 = 1 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl493 hu a1
    let p1 := fun hu => cl188 hu a0
    let p2 := fun hu => cl515 hu a1
    let p3 := of_not_ne (fun hu => cl2 hu p1 p2)
    let p4 := fun hu => cl178 p3 hu
    let p5 := fun hu => cl506 hu a1
    let p6 := fun hu => cl510 hu a1
    let p7 := of_not_ne (fun hu => cl130 p5 p6 hu)
    let p8 := fun hu => cl390 hu p7
    let p9 := fun hu => cl454 hu p0 p4 p8 p2
    let p10 := of_not_ne (fun hu => cl518 hu a1)
    let p11 := fun hu => cl195 p10 hu
    let p12 := of_not_ne (fun hu => cl102 hu p9 p11)
    let p13 := fun hu => cl385 p12 hu
    let p14 := fun hu => cl417 p7 hu
    let p15 := of_not_ne (fun hu => cl154 p13 hu p14)
    let p16 := fun hu => cl428 p15 hu
    let p17 := fun hu => cl201 p10 hu
    let p18 := of_not_ne (fun hu => cl158 hu p16 p17)
    let p19 := fun hu => cl434 hu
    let p20 := fun hu => cl210 hu p7
    let p21 := of_not_ne (fun hu => cl10 p19 hu p20)
    let p22 := fun hu => cl206 p21 hu
    let p23 := fun hu => cl198 p10 hu
    let p24 := fun hu => cl455 hu p22 p23
    let p25 := fun hu => cl309 hu p7
    let p26 := of_not_ne (fun hu => cl453 p18 p24 hu p25)
    let p27 := fun hu => cl274 hu p26
    let p28 := fun hu => cl380 hu a0
    let p29 := fun hu => cl378 hu p7
    let p30 := of_not_ne (fun hu => cl90 hu p28 p29)
    let p31 := fun hu => cl373 p30 hu
    let p32 := fun hu => cl408 hu a1
    let p33 := of_not_ne (fun hu => cl122 p31 hu p32)
    let p34 := fun hu => cl215 hu p33
    let p35 := fun hu => cl219 hu p7
    let p36 := of_not_ne (fun hu => cl14 hu p34 p35)
    let p37 := fun hu => cl211 p36 hu
    let p38 := fun hu => cl351 hu a1
    let p39 := of_not_ne (fun hu => cl74 p37 hu p38)
    let p40 := fun hu => cl272 hu p39
    let p41 := fun hu => cl279 hu p7
    cl38 p27 p40 p41
  have cl520 : col 43 = 2 → False := fun a0 =>
    let p0 := fun hu => cl519 hu a0
    let p1 := fun hu => cl477 hu a0
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl187 hu p2
    let p4 := fun hu => cl515 hu a0
    let p5 := of_not_ne (fun hu => cl2 p3 hu p4)
    let p6 := fun hu => cl493 hu a0
    let p7 := fun hu => cl379 hu p2
    let p8 := fun hu => cl506 hu a0
    let p9 := fun hu => cl510 hu a0
    let p10 := of_not_ne (fun hu => cl130 p8 p9 hu)
    let p11 := fun hu => cl378 hu p10
    let p12 := of_not_ne (fun hu => cl90 p7 hu p11)
    let p13 := fun hu => cl374 p12 hu
    let p14 := fun hu => cl408 hu a0
    let p15 := of_not_ne (fun hu => cl122 hu p13 p14)
    let p16 := fun hu => cl214 hu p15
    let p17 := fun hu => cl219 hu p10
    let p18 := of_not_ne (fun hu => cl14 p16 hu p17)
    let p19 := fun hu => cl212 p18 hu
    let p20 := fun hu => cl351 hu a0
    let p21 := of_not_ne (fun hu => cl74 hu p19 p20)
    let p22 := fun hu => cl279 hu p10
    let p23 := fun hu => cl435 hu
    let p24 := fun hu => cl363 hu a0
    let p25 := of_not_ne (fun hu => cl78 p23 hu p24)
    let p26 := fun hu => cl224 hu p25
    let p27 := of_not_ne (fun hu => cl459 p21 hu p22 p26)
    let p28 := fun hu => cl304 hu p27
    let p29 := fun hu => cl309 hu p10
    let p30 := of_not_ne (fun hu => cl50 p28 hu p29)
    let p31 := fun hu => cl311 p30 hu
    let p32 := of_not_ne (fun hu => cl518 hu a0)
    let p33 := fun hu => cl201 p32 hu
    let p34 := of_not_ne (fun hu => cl158 hu p31 p33)
    let p35 := fun hu => cl427 hu p34
    let p36 := fun hu => cl417 p10 hu
    let p37 := of_not_ne (fun hu => cl154 p35 hu p36)
    let p38 := fun hu => cl386 hu p37
    let p39 := fun hu => cl195 p32 hu
    let p40 := of_not_ne (fun hu => cl102 hu p38 p39)
    let p41 := fun hu => cl364 hu p40
    let p42 := fun hu => cl462 hu p6 p41 p4
    let p43 := of_not_ne (fun hu => cl508 p5 hu p42 p1)
    let p44 := fun hu => cl263 hu p43
    let p45 := fun hu => cl270 hu a0
    let p46 := of_not_ne (fun hu => cl34 hu p44 p45)
    let p47 := fun hu => cl259 p46 hu
    let p48 := fun hu => cl179 p5 hu
    let p49 := of_not_ne (fun hu => cl66 p42 p48 hu)
    let p50 := fun hu => cl333 p49 hu
    let p51 := of_not_ne (fun hu => cl110 p47 hu p50)
    let p52 := fun hu => cl294 hu p49
    let p53 := of_not_ne (fun hu => cl46 hu p6 p52)
    let p54 := fun hu => cl301 p53 hu
    let p55 := fun hu => cl420 p10 hu
    let p56 := of_not_ne (fun hu => cl162 p54 hu p55)
    cl392 p51 p56
  have cl521 : col 35 ≠ 2 → col 13 ≠ 2 → col 17 = 1 → col 32 ≠ 1 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl344 a2 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a0)
    let p2 := fun hu => cl286 hu p1
    let p3 := fun hu => cl434 hu
    let p4 := of_not_ne (fun hu => cl455 a2 hu a0)
    let p5 := fun hu => cl206 hu p4
    let p6 := of_not_ne (fun hu => cl10 p3 p5 hu)
    let p7 := fun hu => cl210 p6 hu
    let p8 := of_not_ne (fun hu => cl130 hu a3 p7)
    let p9 := fun hu => cl328 hu p8
    let p10 := fun hu => cl320 p4 hu
    let p11 := of_not_ne (fun hu => cl62 p9 p10 hu)
    let p12 := fun hu => cl285 hu p11
    let p13 := of_not_ne (fun hu => cl42 p2 hu p12)
    let p14 := fun hu => cl281 p13 hu
    let p15 := of_not_ne (fun hu => cl54 hu p14 a1)
    let p16 := fun hu => cl316 p15 hu
    let p17 := fun hu => cl412 p8 hu
    let p18 := fun hu => cl290 p13 hu
    let p19 := of_not_ne (fun hu => cl146 p17 p18 hu)
    let p20 := fun hu => cl405 hu p19
    cl118 p16 a4 p20
  have cl522 : col 13 = 0 → col 10 ≠ 2 → col 14 ≠ 2 → col 32 ≠ 1 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl280 hu a0
    let p1 := of_not_ne (fun hu => cl42 p0 hu a1)
    let p2 := fun hu => cl284 p1 hu
    let p3 := fun hu => cl290 p1 hu
    let p4 := fun hu => cl316 a0 hu
    let p5 := of_not_ne (fun hu => cl118 p4 a4 hu)
    let p6 := fun hu => cl405 p5 hu
    let p7 := of_not_ne (fun hu => cl146 hu p3 p6)
    let p8 := fun hu => cl412 hu p7
    let p9 := of_not_ne (fun hu => cl130 p8 a3 hu)
    let p10 := fun hu => cl330 hu p9
    let p11 := of_not_ne (fun hu => cl62 hu p2 p10)
    let p12 := fun hu => cl319 hu p11
    let p13 := fun hu => cl434 hu
    let p14 := fun hu => cl210 hu p9
    let p15 := of_not_ne (fun hu => cl10 p13 hu p14)
    let p16 := fun hu => cl206 p15 hu
    cl58 p12 p16 a2
  have cl523 : col 11 ≠ 1 → col 16 ≠ 0 → col 17 = 1 → col 14 ≠ 2 → col 12 = 1 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl179 a5 hu
    let p1 := of_not_ne (fun hu => cl66 a1 p0 hu)
    let p2 := fun hu => cl294 hu p1
    let p3 := of_not_ne (fun hu => cl46 hu a0 p2)
    let p4 := fun hu => cl295 p3 hu
    let p5 := fun hu => cl182 a5 hu
    let p6 := of_not_ne (fun hu => cl82 p4 p5 hu)
    let p7 := fun hu => cl315 hu p6
    let p8 := fun hu => cl308 a4 hu
    let p9 := fun hu => cl185 a5 hu
    let p10 := of_not_ne (fun hu => cl521 hu p7 a2 p8 p9)
    let p11 := fun hu => cl288 hu p10
    let p12 := fun hu => cl522 hu p11 a3 p8 p9
    let p13 := of_not_ne (fun hu => cl54 p12 hu p7)
    let p14 := fun hu => cl191 hu p13
    let p15 := fun hu => cl198 hu p10
    let p16 := of_not_ne (fun hu => cl6 hu p14 p15)
    let p17 := fun hu => cl193 p16 hu
    let p18 := fun hu => cl366 p6 hu
    let p19 := of_not_ne (fun hu => cl102 p17 hu p18)
    let p20 := fun hu => cl386 p19 hu
    let p21 := fun hu => cl199 p16 hu
    let p22 := fun hu => cl311 a4 hu
    let p23 := of_not_ne (fun hu => cl158 p21 p22 hu)
    let p24 := fun hu => cl429 hu p23
    let p25 := of_not_ne (fun hu => cl154 hu p20 p24)
    let p26 := fun hu => cl415 hu p25
    let p27 := of_not_ne (fun hu => cl454 p19 a0 a1 hu a6)
    let p28 := fun hu => cl390 p27 hu
    cl130 p26 p8 p28
  have cl524 : col 1 = 0 → col 25 ≠ 2 → col 38 ≠ 0 → col 39 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl193 a0 hu
    let p1 := of_not_ne (fun hu => cl102 p0 hu a1)
    let p2 := fun hu => cl386 p1 hu
    let p3 := fun hu => cl199 a0 hu
    let p4 := of_not_ne (fun hu => cl158 p3 a3 hu)
    let p5 := fun hu => cl429 hu p4
    cl154 a2 p2 p5
  have cl525 : col 1 = 1 → col 25 ≠ 2 → col 13 ≠ 0 → col 20 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl194 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu p0 a1)
    let p2 := fun hu => cl364 hu p1
    let p3 := fun hu => cl191 a0 hu
    let p4 := of_not_ne (fun hu => cl54 a2 p3 hu)
    let p5 := fun hu => cl315 p4 hu
    cl82 p2 a3 p5
  have cl526 : col 1 = 2 → col 17 = 1 → col 32 ≠ 1 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl198 a0 hu
    let p1 := fun hu => cl192 a0 hu
    cl521 p0 p1 a1 a2 a3
  have cl527 : col 32 = 2 → col 40 ≠ 1 → col 27 ≠ 2 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl436 hu
    let p1 := fun hu => cl369 hu a0
    let p2 := of_not_ne (fun hu => cl86 p0 hu p1)
    let p3 := fun hu => cl371 p2 hu
    let p4 := of_not_ne (fun hu => cl134 hu p3 a3)
    let p5 := fun hu => cl238 hu p4
    let p6 := fun hu => cl420 a0 hu
    let p7 := of_not_ne (fun hu => cl162 hu a1 p6)
    let p8 := fun hu => cl391 hu p7
    let p9 := of_not_ne (fun hu => cl110 p8 hu a2)
    let p10 := fun hu => cl233 hu p9
    let p11 := fun hu => cl237 hu a0
    cl22 p5 p10 p11
  have cl528 : col 13 = 0 → col 17 = 1 → col 14 ≠ 2 → col 32 ≠ 1 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl522 a0 hu a2 a3 a4)
    let p1 := fun hu => cl56 a0 hu
    let p2 := of_not_ne (fun hu => cl521 hu p1 a1 a3 a4)
    cl288 p0 p2
  have cl529 : col 32 = 0 → col 25 = 2 → col 17 = 1 → col 14 ≠ 2 → col 33 ≠ 2 → col 8 ≠ 1 → col 12 = 1 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl388 hu a0
    let p1 := fun hu => cl384 a1 hu
    let p2 := of_not_ne (fun hu => cl106 p0 hu p1)
    let p3 := fun hu => cl299 hu p2
    let p4 := of_not_ne (fun hu => cl523 p3 hu a2 a3 a6 a7 a8)
    let p5 := fun hu => cl331 p4 hu
    let p6 := fun hu => cl418 a0 hu
    let p7 := fun hu => cl182 a7 hu
    let p8 := fun hu => cl366 hu a1
    let p9 := of_not_ne (fun hu => cl82 hu p7 p8)
    let p10 := fun hu => cl295 hu p9
    let p11 := of_not_ne (fun hu => cl46 p10 p3 hu)
    let p12 := fun hu => cl303 p11 hu
    let p13 := of_not_ne (fun hu => cl162 p6 hu p12)
    let p14 := fun hu => cl392 hu p13
    let p15 := of_not_ne (fun hu => cl110 p5 p14 hu)
    let p16 := fun hu => cl261 hu p15
    let p17 := of_not_ne (fun hu => cl34 hu a5 p16)
    let p18 := fun hu => cl265 p17 hu
    let p19 := fun hu => cl235 hu a0
    let p20 := fun hu => cl234 hu p15
    let p21 := of_not_ne (fun hu => cl22 p19 hu p20)
    let p22 := fun hu => cl239 p21 hu
    cl134 p18 p22 a4
  have cl530 : col 32 = 2 → col 17 = 1 → col 14 ≠ 2 → col 33 ≠ 2 → col 8 ≠ 1 → col 12 = 1 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl436 hu
    let p1 := fun hu => cl369 hu a0
    let p2 := of_not_ne (fun hu => cl86 p0 hu p1)
    let p3 := fun hu => cl371 p2 hu
    let p4 := of_not_ne (fun hu => cl134 hu p3 a3)
    let p5 := fun hu => cl265 hu p4
    let p6 := of_not_ne (fun hu => cl34 p5 a4 hu)
    let p7 := fun hu => cl261 p6 hu
    let p8 := of_not_ne (fun hu => cl527 a0 hu p7 a3)
    let p9 := fun hu => cl302 hu p8
    let p10 := fun hu => cl238 hu p4
    let p11 := fun hu => cl237 hu a0
    let p12 := of_not_ne (fun hu => cl22 p10 hu p11)
    let p13 := fun hu => cl233 p12 hu
    let p14 := of_not_ne (fun hu => cl110 hu p13 p7)
    let p15 := fun hu => cl331 hu p14
    cl523 p9 p15 a1 a2 a5 a6 a7
  have cl531 : col 43 = 1 → col 12 = 1 → col 17 ≠ 0 → col 4 ≠ 0 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl308 a1 hu
    let p1 := fun hu => cl438 hu
    let p2 := fun hu => cl435 hu
    let p3 := fun hu => cl362 hu a0
    let p4 := of_not_ne (fun hu => cl78 p2 p3 hu)
    let p5 := fun hu => cl225 hu p4
    let p6 := of_not_ne (fun hu => cl18 a3 hu p5)
    let p7 := fun hu => cl227 p6 hu
    let p8 := of_not_ne (fun hu => cl98 p1 p7 hu)
    let p9 := fun hu => cl339 hu p8
    let p10 := of_not_ne (fun hu => cl70 a2 hu p9)
    let p11 := fun hu => cl324 hu p8
    let p12 := fun hu => cl354 p4 hu
    let p13 := fun hu => cl269 hu a0
    let p14 := fun hu => cl530 hu p10 p11 p12 p13 a1 a4 a5
    let p15 := of_not_ne (fun hu => cl130 hu p0 p14)
    let p16 := fun hu => cl529 p15 hu p10 p11 p12 p13 a1 a4 a5
    let p17 := fun hu => cl415 p15 hu
    let p18 := fun hu => cl311 a1 hu
    let p19 := fun hu => cl524 hu p16 p17 p18
    let p20 := fun hu => cl185 a4 hu
    let p21 := fun hu => cl528 hu p10 p11 p0 p20
    let p22 := fun hu => cl182 a4 hu
    let p23 := fun hu => cl525 hu p16 p21 p22
    let p24 := fun hu => cl526 hu p10 p0 p20
    cl6 p19 p23 p24
  have cl532 : col 8 ≠ 1 → col 17 = 1 → col 14 ≠ 2 → col 33 ≠ 2 → col 12 = 1 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl308 a4 hu
    let p1 := fun hu => cl530 hu a1 a2 a3 a0 a4 a5 a6
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl529 p2 hu a1 a2 a3 a0 a4 a5 a6
    let p4 := fun hu => cl415 p2 hu
    let p5 := fun hu => cl311 a4 hu
    let p6 := fun hu => cl524 hu p3 p4 p5
    let p7 := fun hu => cl185 a5 hu
    let p8 := fun hu => cl528 hu a1 a2 p0 p7
    let p9 := fun hu => cl182 a5 hu
    let p10 := fun hu => cl525 hu p3 p8 p9
    let p11 := fun hu => cl526 hu a1 p0 p7
    cl6 p6 p10 p11
  have cl533 : col 18 = 2 → col 12 = 1 → col 17 ≠ 0 → col 4 ≠ 0 → col 41 = 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl187 hu a4
    let p1 := of_not_ne (fun hu => cl2 p0 hu a5)
    let p2 := fun hu => cl531 hu a1 a2 a3 p1 a5
    let p3 := fun hu => cl351 a0 hu
    let p4 := of_not_ne (fun hu => cl174 hu p2 p3)
    let p5 := fun hu => cl406 hu p4
    let p6 := fun hu => cl397 hu a4
    let p7 := fun hu => cl438 hu
    let p8 := fun hu => cl222 hu a0
    let p9 := of_not_ne (fun hu => cl18 a3 hu p8)
    let p10 := fun hu => cl227 p9 hu
    let p11 := of_not_ne (fun hu => cl98 p7 p10 hu)
    let p12 := fun hu => cl339 hu p11
    let p13 := of_not_ne (fun hu => cl70 a2 hu p12)
    let p14 := fun hu => cl324 hu p11
    let p15 := fun hu => cl435 hu
    let p16 := fun hu => cl224 p9 hu
    let p17 := of_not_ne (fun hu => cl78 p15 p16 hu)
    let p18 := fun hu => cl354 p17 hu
    let p19 := of_not_ne (fun hu => cl532 hu p13 p14 p18 a1 p1 a5)
    let p20 := fun hu => cl263 p19 hu
    let p21 := of_not_ne (fun hu => cl114 p6 p20 hu)
    let p22 := fun hu => cl396 p21 hu
    let p23 := of_not_ne (fun hu => cl122 p5 hu p22)
    let p24 := fun hu => cl215 hu p23
    let p25 := fun hu => cl213 hu a0
    let p26 := of_not_ne (fun hu => cl14 hu p24 p25)
    let p27 := fun hu => cl217 p26 hu
    let p28 := fun hu => cl308 a1 hu
    let p29 := fun hu => cl379 hu a4
    let p30 := fun hu => cl374 hu p23
    let p31 := of_not_ne (fun hu => cl90 p29 p30 hu)
    let p32 := fun hu => cl378 p31 hu
    cl130 p27 p28 p32
  have cl534 : col 31 = 0 → col 12 ≠ 2 → col 41 = 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl304 hu a0
    let p1 := of_not_ne (fun hu => cl50 p0 hu a1)
    let p2 := fun hu => cl308 p1 hu
    let p3 := fun hu => cl274 hu a0
    let p4 := fun hu => cl340 hu a0
    let p5 := fun hu => cl229 hu a0
    let p6 := fun hu => cl187 hu a2
    let p7 := of_not_ne (fun hu => cl2 p6 hu a3)
    let p8 := fun hu => cl531 hu p1 p4 p5 p7 a3
    let p9 := fun hu => cl520 hu
    let p10 := of_not_ne (fun hu => cl174 hu p8 p9)
    let p11 := fun hu => cl349 hu p10
    let p12 := fun hu => cl533 hu p1 p4 p5 a2 a3
    let p13 := of_not_ne (fun hu => cl74 p11 hu p12)
    let p14 := fun hu => cl272 hu p13
    let p15 := of_not_ne (fun hu => cl38 p3 p14 hu)
    let p16 := fun hu => cl279 p15 hu
    let p17 := of_not_ne (fun hu => cl130 hu p2 p16)
    let p18 := fun hu => cl328 hu p17
    let p19 := fun hu => cl311 p1 hu
    let p20 := fun hu => cl221 hu p13
    let p21 := of_not_ne (fun hu => cl471 a0 hu p20)
    let p22 := fun hu => cl348 p21 hu
    let p23 := of_not_ne (fun hu => cl158 hu p19 p22)
    let p24 := fun hu => cl199 hu p23
    let p25 := fun hu => cl406 hu p10
    let p26 := fun hu => cl217 hu p17
    let p27 := fun hu => cl212 hu p13
    let p28 := of_not_ne (fun hu => cl14 p26 p27 hu)
    let p29 := fun hu => cl216 p28 hu
    let p30 := of_not_ne (fun hu => cl122 p25 hu p29)
    let p31 := fun hu => cl395 hu p30
    let p32 := fun hu => cl168 a2 hu
    let p33 := of_not_ne (fun hu => cl508 p7 p31 hu p32)
    let p34 := fun hu => cl418 p17 hu
    let p35 := fun hu => cl331 p33 hu
    let p36 := fun hu => cl268 hu p10
    let p37 := fun hu => cl397 hu a2
    let p38 := of_not_ne (fun hu => cl114 p37 p31 hu)
    let p39 := fun hu => cl264 hu p38
    let p40 := of_not_ne (fun hu => cl34 p36 hu p39)
    let p41 := fun hu => cl260 p40 hu
    let p42 := of_not_ne (fun hu => cl110 p35 p41 hu)
    let p43 := fun hu => cl393 p42 hu
    let p44 := of_not_ne (fun hu => cl162 p34 hu p43)
    let p45 := fun hu => cl302 hu p44
    let p46 := of_not_ne (fun hu => cl462 p33 p45 hu a3)
    let p47 := fun hu => cl388 hu p17
    let p48 := of_not_ne (fun hu => cl504 p46 hu p47 p45)
    let p49 := fun hu => cl195 hu p48
    let p50 := of_not_ne (fun hu => cl6 p24 hu p49)
    let p51 := fun hu => cl197 p50 hu
    let p52 := fun hu => cl345 p21 hu
    let p53 := of_not_ne (fun hu => cl142 hu p51 p52)
    let p54 := fun hu => cl286 hu p53
    let p55 := fun hu => cl313 hu p46
    let p56 := fun hu => cl191 p50 hu
    let p57 := of_not_ne (fun hu => cl54 p55 p56 hu)
    let p58 := fun hu => cl282 hu p57
    let p59 := of_not_ne (fun hu => cl42 p54 hu p58)
    let p60 := fun hu => cl284 p59 hu
    let p61 := fun hu => cl325 hu p53
    let p62 := fun hu => cl438 hu
    let p63 := fun hu => cl128 a0 hu
    let p64 := fun hu => cl446 hu p63 p4 p20
    let p65 := of_not_ne (fun hu => cl98 p62 hu p64)
    let p66 := fun hu => cl323 hu p65
    let p67 := of_not_ne (fun hu => cl58 p61 p66 hu)
    let p68 := fun hu => cl321 p67 hu
    cl62 p18 p60 p68
  have cl535 : col 8 = 1 → col 18 ≠ 1 → col 3 ≠ 0 → col 28 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl269 a0 hu
    let p1 := fun hu => cl520 hu
    let p2 := of_not_ne (fun hu => cl174 hu p0 p1)
    let p3 := fun hu => cl406 hu p2
    let p4 := fun hu => cl263 a0 hu
    let p5 := of_not_ne (fun hu => cl114 a3 p4 hu)
    let p6 := fun hu => cl396 p5 hu
    let p7 := of_not_ne (fun hu => cl122 p3 hu p6)
    let p8 := fun hu => cl215 hu p7
    let p9 := fun hu => cl349 hu p2
    let p10 := of_not_ne (fun hu => cl74 p9 a1 hu)
    let p11 := fun hu => cl213 hu p10
    cl14 a2 p8 p11
  have cl536 : col 8 ≠ 1 → col 17 = 1 → col 0 ≠ 2 → col 14 ≠ 2 → col 12 = 1 → col 0 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl532 a0 a1 a3 hu a4 a5 a2)
    let p1 := fun hu => cl267 hu p0
    let p2 := of_not_ne (fun hu => cl34 hu a0 p1)
    let p3 := fun hu => cl268 p2 hu
    let p4 := fun hu => cl435 hu
    let p5 := fun hu => cl354 hu p0
    let p6 := of_not_ne (fun hu => cl78 p4 hu p5)
    let p7 := fun hu => cl362 p6 hu
    let p8 := fun hu => cl520 hu
    cl174 p3 p7 p8
  have cl537 : col 8 = 1 → col 9 ≠ 2 → col 32 ≠ 1 → col 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl379 hu a3
    let p1 := fun hu => cl269 a0 hu
    let p2 := fun hu => cl520 hu
    let p3 := of_not_ne (fun hu => cl174 hu p1 p2)
    let p4 := fun hu => cl406 hu p3
    let p5 := fun hu => cl397 hu a3
    let p6 := fun hu => cl263 a0 hu
    let p7 := of_not_ne (fun hu => cl114 p5 p6 hu)
    let p8 := fun hu => cl396 p7 hu
    let p9 := of_not_ne (fun hu => cl122 p4 hu p8)
    let p10 := fun hu => cl374 hu p9
    let p11 := of_not_ne (fun hu => cl90 p0 p10 hu)
    let p12 := fun hu => cl378 p11 hu
    let p13 := of_not_ne (fun hu => cl130 hu a2 p12)
    let p14 := fun hu => cl277 hu p13
    let p15 := of_not_ne (fun hu => cl38 p14 hu a1)
    let p16 := fun hu => cl217 hu p13
    let p17 := of_not_ne (fun hu => cl535 a0 hu p16 p5)
    cl272 p15 p17
  have cl538 : col 11 = 2 → col 40 ≠ 0 → col 27 ≠ 2 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl294 a0 hu
    let p1 := of_not_ne (fun hu => cl66 hu a3 p0)
    let p2 := fun hu => cl331 p1 hu
    let p3 := fun hu => cl303 a0 hu
    let p4 := of_not_ne (fun hu => cl162 a1 hu p3)
    let p5 := fun hu => cl392 hu p4
    cl110 p2 p5 a2
  have cl539 : col 25 ≠ 2 → col 38 ≠ 0 → col 1 ≠ 2 → col 35 ≠ 0 → col 14 ≠ 2 → col 12 = 1 → col 0 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl311 a5 hu
    let p1 := fun hu => cl524 hu a0 a1 p0
    let p2 := of_not_ne (fun hu => cl6 p1 hu a2)
    let p3 := fun hu => cl182 a6 hu
    let p4 := of_not_ne (fun hu => cl525 p2 a0 hu p3)
    let p5 := fun hu => cl197 p2 hu
    let p6 := of_not_ne (fun hu => cl142 a3 p5 hu)
    let p7 := fun hu => cl288 hu p6
    let p8 := fun hu => cl308 a5 hu
    let p9 := fun hu => cl185 a6 hu
    cl522 p4 p7 a4 p8 p9
  have cl540 : col 32 = 0 → col 1 ≠ 2 → col 35 ≠ 0 → col 14 ≠ 2 → col 27 ≠ 2 → col 12 = 1 → col 0 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl182 a6 hu
    let p1 := fun hu => cl415 a0 hu
    let p2 := of_not_ne (fun hu => cl539 hu p1 a1 a2 a3 a5 a6)
    let p3 := fun hu => cl366 hu p2
    let p4 := of_not_ne (fun hu => cl82 hu p0 p3)
    let p5 := fun hu => cl295 hu p4
    let p6 := fun hu => cl388 hu a0
    let p7 := fun hu => cl384 p2 hu
    let p8 := of_not_ne (fun hu => cl106 p6 hu p7)
    let p9 := fun hu => cl299 hu p8
    let p10 := fun hu => cl418 a0 hu
    let p11 := fun hu => cl179 a6 hu
    let p12 := fun hu => cl538 hu p10 a4 p11
    cl46 p5 p9 p12
  have cl541 : col 14 ≠ 2 → col 8 = 2 → col 8 ≠ 1 → col 12 = 1 → col 31 ≠ 0 → col 12 ≠ 2 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl536 a2 hu a7 a0 a3 a6
    let p2 := fun hu => cl453 hu p1 a4 a5
    let p3 := fun hu => cl311 a3 hu
    let p4 := of_not_ne (fun hu => cl158 p2 p3 hu)
    let p5 := fun hu => cl201 hu p4
    let p6 := fun hu => cl305 a3 hu
    let p7 := of_not_ne (fun hu => cl126 a4 p6 hu)
    let p8 := fun hu => cl342 hu p7
    let p9 := of_not_ne (fun hu => cl70 hu p1 p8)
    let p10 := fun hu => cl343 p9 hu
    let p11 := fun hu => cl261 a1 hu
    let p12 := fun hu => cl540 hu p5 p10 a0 p11 a3 a6
    let p13 := fun hu => cl308 a3 hu
    let p14 := of_not_ne (fun hu => cl130 p12 p13 hu)
    let p15 := fun hu => cl210 hu p14
    let p16 := of_not_ne (fun hu => cl10 p0 hu p15)
    let p17 := fun hu => cl206 p16 hu
    let p18 := fun hu => cl267 a1 hu
    let p19 := of_not_ne (fun hu => cl527 p14 hu p11 p18)
    let p20 := fun hu => cl302 hu p19
    let p21 := fun hu => cl163 hu p19
    let p22 := fun hu => cl179 a6 hu
    let p23 := fun hu => cl538 hu p21 p11 p22
    let p24 := of_not_ne (fun hu => cl46 hu p20 p23)
    let p25 := fun hu => cl292 p24 hu
    let p26 := fun hu => cl390 hu p14
    let p27 := fun hu => cl454 hu p20 p25 p26 a7
    let p28 := fun hu => cl414 p14 hu
    let p29 := fun hu => cl330 hu p14
    let p30 := fun hu => cl295 p24 hu
    let p31 := fun hu => cl468 hu p17 p27 p28 p29 p30 a7
    let p32 := of_not_ne (fun hu => cl6 p31 hu p5)
    let p33 := fun hu => cl182 a6 hu
    let p34 := of_not_ne (fun hu => cl82 p30 p33 hu)
    let p35 := fun hu => cl366 p34 hu
    let p36 := of_not_ne (fun hu => cl525 p32 p35 hu p33)
    let p37 := of_not_ne (fun hu => cl466 p32 a4 p17 p28 p29 a5 hu)
    cl316 p36 p37
  have cl542 : col 32 = 2 → col 1 = 0 → col 15 ≠ 2 → col 14 ≠ 1 → col 33 ≠ 2 → col 27 ≠ 2 → col 16 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl527 a0 hu a5 a4)
    let p1 := fun hu => cl302 hu p0
    let p2 := fun hu => cl163 hu p0
    let p3 := fun hu => cl538 hu p2 a5 a6
    let p4 := of_not_ne (fun hu => cl46 hu p1 p3)
    let p5 := fun hu => cl292 p4 hu
    let p6 := fun hu => cl390 hu a0
    let p7 := fun hu => cl454 hu p1 p5 p6 a7
    let p8 := fun hu => cl414 a0 hu
    let p9 := fun hu => cl295 p4 hu
    cl468 a1 a3 p7 p8 a2 p9 a7
  have cl543 : col 8 = 2 → col 8 ≠ 1 → col 12 = 1 → col 31 ≠ 0 → col 12 ≠ 2 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl182 a5 hu
    let p1 := of_not_ne (fun hu => cl541 hu a0 a1 a2 a3 a4 a5 a6)
    let p2 := fun hu => cl327 p1 hu
    let p3 := fun hu => cl61 hu p1
    let p4 := fun hu => cl465 p2 hu a3 p3 a4
    let p5 := fun hu => cl455 hu p3 p2
    let p6 := fun hu => cl305 a2 hu
    let p7 := of_not_ne (fun hu => cl126 a3 p6 hu)
    let p8 := fun hu => cl342 hu p7
    let p9 := of_not_ne (fun hu => cl70 hu p5 p8)
    let p10 := fun hu => cl346 p9 hu
    let p11 := fun hu => cl311 a2 hu
    let p12 := of_not_ne (fun hu => cl158 p10 p11 hu)
    let p13 := fun hu => cl201 hu p12
    let p14 := of_not_ne (fun hu => cl6 hu p4 p13)
    let p15 := fun hu => cl308 a2 hu
    let p16 := fun hu => cl321 p1 hu
    let p17 := fun hu => cl267 a0 hu
    let p18 := fun hu => cl261 a0 hu
    let p19 := fun hu => cl179 a5 hu
    let p20 := fun hu => cl542 hu p14 p16 p3 p17 p18 p19 a6
    let p21 := of_not_ne (fun hu => cl130 hu p15 p20)
    let p22 := fun hu => cl415 p21 hu
    let p23 := of_not_ne (fun hu => cl524 p14 hu p22 p11)
    let p24 := fun hu => cl366 hu p23
    let p25 := of_not_ne (fun hu => cl82 hu p0 p24)
    let p26 := fun hu => cl295 hu p25
    let p27 := fun hu => cl388 hu p21
    let p28 := fun hu => cl384 p23 hu
    let p29 := of_not_ne (fun hu => cl106 p27 hu p28)
    let p30 := fun hu => cl299 hu p29
    let p31 := fun hu => cl418 p21 hu
    let p32 := fun hu => cl538 hu p31 p18 p19
    cl46 p26 p30 p32
  have cl544 : col 25 = 2 → col 11 ≠ 2 → col 26 ≠ 0 → col 20 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl366 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu a3 p0)
    let p2 := fun hu => cl295 hu p1
    let p3 := fun hu => cl384 a0 hu
    let p4 := of_not_ne (fun hu => cl106 a2 hu p3)
    let p5 := fun hu => cl299 hu p4
    cl46 p2 p5 a1
  have cl545 : col 14 = 2 → col 1 ≠ 0 → col 39 ≠ 1 → col 31 ≠ 0 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl61 hu a0
    let p1 := fun hu => cl327 a0 hu
    let p2 := fun hu => cl455 hu p0 p1
    let p3 := fun hu => cl453 hu p2 a3 a4
    let p4 := fun hu => cl465 p1 hu a3 p0 a4
    let p5 := of_not_ne (fun hu => cl6 a1 p4 hu)
    let p6 := fun hu => cl201 p5 hu
    cl158 p3 a2 p6
  have cl546 : col 12 = 1 → col 12 ≠ 2 → col 41 = 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl308 a0 hu
    let p1 := fun hu => cl436 hu
    let p2 := fun hu => cl534 hu a1 a2 a3
    let p3 := fun hu => cl305 a0 hu
    let p4 := of_not_ne (fun hu => cl126 p2 p3 hu)
    let p5 := fun hu => cl276 hu p4
    let p6 := fun hu => cl537 hu p5 p0 a2
    let p7 := fun hu => cl187 hu a2
    let p8 := of_not_ne (fun hu => cl2 p7 hu a3)
    let p9 := fun hu => cl543 hu p6 a0 p2 a1 p8 a3
    let p10 := of_not_ne (fun hu => cl34 hu p6 p9)
    let p11 := fun hu => cl265 p10 hu
    let p12 := fun hu => cl435 hu
    let p13 := fun hu => cl268 p10 hu
    let p14 := fun hu => cl520 hu
    let p15 := of_not_ne (fun hu => cl174 p13 hu p14)
    let p16 := fun hu => cl362 hu p15
    let p17 := of_not_ne (fun hu => cl78 p12 p16 hu)
    let p18 := fun hu => cl354 p17 hu
    let p19 := of_not_ne (fun hu => cl134 p11 hu p18)
    let p20 := fun hu => cl371 hu p19
    let p21 := of_not_ne (fun hu => cl86 p1 p20 hu)
    let p22 := fun hu => cl369 p21 hu
    let p23 := of_not_ne (fun hu => cl130 hu p0 p22)
    let p24 := fun hu => cl418 p23 hu
    let p25 := fun hu => cl235 hu p23
    let p26 := fun hu => cl239 hu p19
    let p27 := of_not_ne (fun hu => cl22 p25 p26 hu)
    let p28 := fun hu => cl234 p27 hu
    let p29 := fun hu => cl179 p8 hu
    let p30 := fun hu => cl538 hu p24 p28 p29
    let p31 := fun hu => cl388 hu p23
    let p32 := fun hu => cl182 p8 hu
    let p33 := fun hu => cl544 hu p30 p31 p32
    let p34 := fun hu => cl415 p23 hu
    let p35 := fun hu => cl311 a0 hu
    let p36 := fun hu => cl524 hu p33 p34 p35
    let p37 := fun hu => cl545 hu p36 p35 p2 a1
    let p38 := fun hu => cl536 p6 hu a3 p37 a0 p8
    let p39 := fun hu => cl342 hu p4
    let p40 := of_not_ne (fun hu => cl70 hu p38 p39)
    let p41 := fun hu => cl343 p40 hu
    let p42 := of_not_ne (fun hu => cl539 p33 p34 hu p41 p37 a0 p8)
    let p43 := fun hu => cl346 p40 hu
    let p44 := of_not_ne (fun hu => cl158 p43 p35 hu)
    cl201 p42 p44
  have cl547 : col 39 ≠ 1 → col 38 ≠ 0 → col 25 ≠ 2 → col 1 ≠ 0 → col 39 ≠ 0 → col 31 ≠ 0 → col 12 ≠ 2 → col 0 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl158 a4 a0 hu)
    let p1 := fun hu => cl201 hu p0
    let p2 := of_not_ne (fun hu => cl6 a3 hu p1)
    let p3 := fun hu => cl182 a7 hu
    let p4 := of_not_ne (fun hu => cl525 p2 a2 hu p3)
    let p5 := fun hu => cl545 hu a3 a0 a5 a6
    let p6 := fun hu => cl429 hu p0
    let p7 := of_not_ne (fun hu => cl154 a1 hu p6)
    let p8 := fun hu => cl416 hu p7
    let p9 := fun hu => cl185 a7 hu
    let p10 := of_not_ne (fun hu => cl522 p4 hu p5 p8 p9)
    let p11 := fun hu => cl528 p4 hu p5 p8 p9
    let p12 := fun hu => cl348 hu p0
    let p13 := of_not_ne (fun hu => cl70 hu p11 p12)
    let p14 := fun hu => cl343 p13 hu
    let p15 := fun hu => cl197 p2 hu
    let p16 := of_not_ne (fun hu => cl142 p14 p15 hu)
    cl288 p10 p16
  have cl548 : col 8 = 0 → col 30 ≠ 2 → col 33 ≠ 2 → col 9 ≠ 1 → col 3 ≠ 1 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl268 a0 hu
    let p1 := fun hu => cl520 hu
    let p2 := of_not_ne (fun hu => cl174 p0 hu p1)
    let p3 := fun hu => cl350 hu p2
    let p4 := fun hu => cl407 hu p2
    let p5 := of_not_ne (fun hu => cl122 hu p4 a1)
    let p6 := fun hu => cl214 hu p5
    let p7 := of_not_ne (fun hu => cl14 p6 a4 hu)
    let p8 := fun hu => cl213 p7 hu
    let p9 := of_not_ne (fun hu => cl74 hu p3 p8)
    let p10 := fun hu => cl220 hu p9
    let p11 := fun hu => cl435 hu
    let p12 := fun hu => cl265 a0 hu
    let p13 := of_not_ne (fun hu => cl134 p12 hu a2)
    let p14 := fun hu => cl353 hu p13
    let p15 := of_not_ne (fun hu => cl78 p11 p14 hu)
    let p16 := fun hu => cl225 hu p15
    let p17 := of_not_ne (fun hu => cl18 p10 hu p16)
    let p18 := fun hu => cl230 p17 hu
    let p19 := fun hu => cl271 hu p9
    let p20 := of_not_ne (fun hu => cl38 p19 a3 hu)
    let p21 := fun hu => cl276 p20 hu
    cl126 a5 p18 p21
  have cl549 : col 8 = 1 → col 27 ≠ 2 → col 0 = 1 → col 41 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl263 a0 hu
    let p1 := of_not_ne (fun hu => cl508 a2 p0 hu a3)
    let p2 := fun hu => cl260 a0 hu
    let p3 := of_not_ne (fun hu => cl110 hu p2 a1)
    cl331 p1 p3
  have cl550 : col 30 = 0 → col 32 = 1 → col 31 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl406 a0 hu
    let p1 := fun hu => cl510 a1 hu
    let p2 := of_not_ne (fun hu => cl174 p0 hu p1)
    let p3 := fun hu => cl350 hu p2
    let p4 := fun hu => cl214 hu a0
    let p5 := fun hu => cl218 hu a1
    let p6 := of_not_ne (fun hu => cl14 p4 p5 hu)
    let p7 := fun hu => cl213 p6 hu
    let p8 := of_not_ne (fun hu => cl74 hu p3 p7)
    let p9 := fun hu => cl220 hu p8
    let p10 := fun hu => cl435 hu
    let p11 := fun hu => cl362 hu p2
    let p12 := of_not_ne (fun hu => cl78 p10 p11 hu)
    let p13 := fun hu => cl225 hu p12
    let p14 := of_not_ne (fun hu => cl18 p9 hu p13)
    let p15 := fun hu => cl230 p14 hu
    let p16 := fun hu => cl271 hu p8
    let p17 := fun hu => cl278 hu a1
    let p18 := of_not_ne (fun hu => cl38 p16 p17 hu)
    let p19 := fun hu => cl276 p18 hu
    cl126 a2 p15 p19
  have cl551 : col 32 = 1 → col 31 ≠ 0 → col 0 = 1 → col 28 ≠ 0 → col 22 ≠ 0 → col 41 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl377 hu a0
    let p1 := of_not_ne (fun hu => cl90 a4 p0 hu)
    let p2 := fun hu => cl375 p1 hu
    let p3 := fun hu => cl436 hu
    let p4 := fun hu => cl368 hu a0
    let p5 := of_not_ne (fun hu => cl86 p3 p4 hu)
    let p6 := fun hu => cl372 p5 hu
    let p7 := fun hu => cl278 hu a0
    let p8 := fun hu => cl218 hu a0
    let p9 := fun hu => cl548 hu p2 p6 p7 p8 a1
    let p10 := fun hu => cl550 hu a0 a1
    let p11 := of_not_ne (fun hu => cl122 p10 hu p2)
    let p12 := fun hu => cl395 hu p11
    let p13 := of_not_ne (fun hu => cl114 a3 p12 hu)
    let p14 := fun hu => cl264 hu p13
    let p15 := of_not_ne (fun hu => cl34 p9 hu p14)
    let p16 := fun hu => cl266 p15 hu
    let p17 := of_not_ne (fun hu => cl134 hu p16 p6)
    let p18 := fun hu => cl238 hu p17
    let p19 := fun hu => cl236 hu a0
    let p20 := of_not_ne (fun hu => cl549 p15 hu a2 a5)
    let p21 := fun hu => cl234 hu p20
    cl22 p18 p19 p21
  have cl552 : col 8 = 0 → col 33 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl268 a0 hu
    let p2 := fun hu => cl520 hu
    let p3 := of_not_ne (fun hu => cl174 p1 hu p2)
    let p4 := fun hu => cl362 hu p3
    let p5 := fun hu => cl265 a0 hu
    let p6 := of_not_ne (fun hu => cl134 p5 a1 hu)
    let p7 := fun hu => cl354 hu p6
    cl78 p0 p4 p7
  have cl553 : col 25 ≠ 2 → col 1 ≠ 0 → col 25 ≠ 1 → col 38 ≠ 2 → col 39 ≠ 0 → col 31 ≠ 0 → col 12 ≠ 2 → col 0 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl102 hu a2 a0)
    let p1 := fun hu => cl385 p0 hu
    let p2 := of_not_ne (fun hu => cl154 p1 hu a3)
    let p3 := of_not_ne (fun hu => cl547 hu p1 a0 a1 a4 a5 a6 a7)
    cl428 p2 p3
  have cl554 : col 12 ≠ 2 → col 41 = 0 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl546 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl50 hu p0 a0)
    let p2 := fun hu => cl307 p1 hu
    let p3 := fun hu => cl534 hu a0 a1 a2
    let p4 := fun hu => cl187 hu a1
    let p5 := of_not_ne (fun hu => cl2 p4 hu a2)
    let p6 := fun hu => cl397 hu a1
    let p7 := fun hu => cl379 hu a1
    let p8 := fun hu => cl168 a1 hu
    let p9 := fun hu => cl551 hu p3 p5 p6 p7 p8
    let p10 := of_not_ne (fun hu => cl130 p2 p9 hu)
    let p11 := fun hu => cl436 hu
    let p12 := fun hu => cl369 hu p10
    let p13 := of_not_ne (fun hu => cl86 p11 hu p12)
    let p14 := fun hu => cl371 p13 hu
    let p15 := fun hu => cl552 hu p14
    let p16 := fun hu => cl279 hu p10
    let p17 := fun hu => cl537 hu p16 p9 a1
    let p18 := of_not_ne (fun hu => cl34 p15 p17 hu)
    let p19 := fun hu => cl261 p18 hu
    let p20 := fun hu => cl267 p18 hu
    let p21 := of_not_ne (fun hu => cl527 p10 hu p19 p20)
    let p22 := fun hu => cl163 hu p21
    let p23 := fun hu => cl179 p5 hu
    let p24 := fun hu => cl538 hu p22 p19 p23
    let p25 := fun hu => cl302 hu p21
    let p26 := of_not_ne (fun hu => cl46 hu p25 p24)
    let p27 := fun hu => cl298 p26 hu
    let p28 := fun hu => cl182 p5 hu
    let p29 := fun hu => cl544 hu p24 p27 p28
    let p30 := fun hu => cl330 hu p10
    let p31 := fun hu => cl434 hu
    let p32 := fun hu => cl210 hu p10
    let p33 := of_not_ne (fun hu => cl10 p31 hu p32)
    let p34 := fun hu => cl206 p33 hu
    let p35 := fun hu => cl542 p10 hu p30 p34 p20 p19 p23 a2
    let p36 := fun hu => cl292 p26 hu
    let p37 := fun hu => cl390 hu p10
    let p38 := fun hu => cl454 hu p25 p36 p37 a2
    let p39 := fun hu => cl417 p10 hu
    let p40 := fun hu => cl310 p1 hu
    cl553 p29 p35 p38 p39 p40 p3 a0 p5
  have cl555 : col 43 = 1 → col 18 ≠ 2 → col 4 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := of_not_ne (fun hu => cl74 hu p0 a1)
    let p2 := fun hu => cl220 hu p1
    let p3 := fun hu => cl435 hu
    let p4 := fun hu => cl362 hu a0
    let p5 := of_not_ne (fun hu => cl78 p3 p4 hu)
    let p6 := fun hu => cl225 hu p5
    cl18 p2 a2 p6
  have cl556 : col 31 ≠ 0 → col 41 = 0 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl187 hu a1
    let p1 := of_not_ne (fun hu => cl2 p0 hu a2)
    let p2 := fun hu => cl397 hu a1
    let p3 := fun hu => cl379 hu a1
    let p4 := fun hu => cl168 a1 hu
    let p5 := fun hu => cl551 hu a0 p1 p2 p3 p4
    let p6 := of_not_ne (fun hu => cl554 hu a1 a2)
    let p7 := fun hu => cl309 p6 hu
    let p8 := of_not_ne (fun hu => cl130 hu p5 p7)
    let p9 := fun hu => cl415 p8 hu
    let p10 := fun hu => cl277 hu p8
    let p11 := fun hu => cl306 p6 hu
    let p12 := of_not_ne (fun hu => cl126 a0 hu p11)
    let p13 := fun hu => cl275 hu p12
    let p14 := of_not_ne (fun hu => cl38 p10 p13 hu)
    let p15 := fun hu => cl273 p14 hu
    let p16 := fun hu => cl230 hu p12
    let p17 := fun hu => cl555 hu p15 p16
    let p18 := fun hu => cl520 hu
    let p19 := of_not_ne (fun hu => cl174 hu p17 p18)
    let p20 := fun hu => cl406 hu p19
    let p21 := fun hu => cl217 hu p8
    let p22 := fun hu => cl349 hu p19
    let p23 := of_not_ne (fun hu => cl74 p22 hu p15)
    let p24 := fun hu => cl212 hu p23
    let p25 := of_not_ne (fun hu => cl14 p21 p24 hu)
    let p26 := fun hu => cl216 p25 hu
    let p27 := of_not_ne (fun hu => cl122 p20 hu p26)
    let p28 := fun hu => cl395 hu p27
    let p29 := of_not_ne (fun hu => cl508 p1 p28 hu p4)
    let p30 := fun hu => cl418 p8 hu
    let p31 := fun hu => cl268 hu p19
    let p32 := of_not_ne (fun hu => cl114 p2 p28 hu)
    let p33 := fun hu => cl264 hu p32
    let p34 := of_not_ne (fun hu => cl34 p31 hu p33)
    let p35 := of_not_ne (fun hu => cl549 p34 hu p1 p4)
    let p36 := fun hu => cl393 p35 hu
    let p37 := of_not_ne (fun hu => cl162 p30 hu p36)
    let p38 := fun hu => cl302 hu p37
    let p39 := of_not_ne (fun hu => cl462 p29 p38 hu a2)
    let p40 := fun hu => cl388 hu p8
    let p41 := of_not_ne (fun hu => cl504 p39 hu p40 p38)
    let p42 := fun hu => cl387 p41 hu
    let p43 := of_not_ne (fun hu => cl154 p9 hu p42)
    let p44 := fun hu => cl428 p43 hu
    let p45 := fun hu => cl312 p6 hu
    let p46 := of_not_ne (fun hu => cl158 hu p44 p45)
    let p47 := fun hu => cl199 hu p46
    let p48 := fun hu => cl195 hu p41
    let p49 := of_not_ne (fun hu => cl6 p47 hu p48)
    let p50 := fun hu => cl197 p49 hu
    let p51 := fun hu => cl346 hu p46
    let p52 := fun hu => cl341 hu p12
    let p53 := of_not_ne (fun hu => cl70 p51 p52 hu)
    let p54 := fun hu => cl345 p53 hu
    let p55 := of_not_ne (fun hu => cl142 hu p50 p54)
    let p56 := fun hu => cl286 hu p55
    let p57 := fun hu => cl313 hu p39
    let p58 := fun hu => cl191 p49 hu
    let p59 := of_not_ne (fun hu => cl54 p57 p58 hu)
    let p60 := fun hu => cl282 hu p59
    let p61 := of_not_ne (fun hu => cl42 p56 hu p60)
    let p62 := fun hu => cl328 hu p8
    let p63 := fun hu => cl53 hu p6
    let p64 := of_not_ne (fun hu => cl447 p49 p45 hu p63 p16)
    let p65 := fun hu => cl321 p64 hu
    let p66 := of_not_ne (fun hu => cl62 p62 hu p65)
    cl284 p61 p66
  have cl557 : col 25 = 2 → col 1 ≠ 0 → col 35 ≠ 2 → col 4 ≠ 1 → col 39 ≠ 2 → col 32 ≠ 2 → col 12 ≠ 1 → col 20 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl195 hu a0
    let p1 := of_not_ne (fun hu => cl6 a1 hu p0)
    let p2 := fun hu => cl197 p1 hu
    let p3 := of_not_ne (fun hu => cl142 hu p2 a2)
    let p4 := fun hu => cl286 hu p3
    let p5 := fun hu => cl104 hu a0
    let p6 := fun hu => cl490 hu p0 p5 a7
    let p7 := fun hu => cl191 p1 hu
    let p8 := of_not_ne (fun hu => cl54 p6 p7 hu)
    let p9 := fun hu => cl282 hu p8
    let p10 := of_not_ne (fun hu => cl42 p4 hu p9)
    let p11 := fun hu => cl284 p10 hu
    let p12 := of_not_ne (fun hu => cl447 p1 a4 hu a6 a3)
    let p13 := fun hu => cl321 p12 hu
    let p14 := of_not_ne (fun hu => cl62 hu p11 p13)
    let p15 := fun hu => cl434 hu
    let p16 := fun hu => cl207 hu p12
    let p17 := of_not_ne (fun hu => cl10 p15 hu p16)
    let p18 := fun hu => cl209 p17 hu
    let p19 := of_not_ne (fun hu => cl130 hu p18 a5)
    cl328 p14 p19
  have cl558 : col 32 = 0 → col 25 ≠ 2 → col 16 = 0 → col 3 ≠ 1 → col 30 ≠ 0 → col 8 ≠ 0 → col 41 = 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl418 a0 hu
    let p1 := fun hu => cl334 a2 hu
    let p2 := fun hu => cl217 hu a0
    let p3 := of_not_ne (fun hu => cl14 p2 a3 hu)
    let p4 := fun hu => cl216 p3 hu
    let p5 := of_not_ne (fun hu => cl122 a4 hu p4)
    let p6 := fun hu => cl395 hu p5
    let p7 := of_not_ne (fun hu => cl114 p1 p6 hu)
    let p8 := fun hu => cl264 hu p7
    let p9 := of_not_ne (fun hu => cl34 a5 hu p8)
    let p10 := fun hu => cl178 hu a2
    let p11 := of_not_ne (fun hu => cl2 p10 hu a7)
    let p12 := fun hu => cl168 a6 hu
    let p13 := of_not_ne (fun hu => cl549 p9 hu p11 p12)
    let p14 := fun hu => cl393 p13 hu
    let p15 := of_not_ne (fun hu => cl162 p0 hu p14)
    let p16 := fun hu => cl302 hu p15
    let p17 := of_not_ne (fun hu => cl462 a2 p16 hu a7)
    let p18 := fun hu => cl388 hu a0
    cl504 p17 a1 p18 p16
  have cl559 : col 32 = 1 → col 33 ≠ 1 → col 30 ≠ 0 → col 8 ≠ 0 → col 0 = 1 → col 28 ≠ 0 → col 22 ≠ 0 → col 41 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl436 hu
    let p1 := fun hu => cl368 hu a0
    let p2 := of_not_ne (fun hu => cl86 p0 p1 hu)
    let p3 := fun hu => cl372 p2 hu
    let p4 := of_not_ne (fun hu => cl134 hu a1 p3)
    let p5 := fun hu => cl238 hu p4
    let p6 := fun hu => cl236 hu a0
    let p7 := of_not_ne (fun hu => cl22 p5 p6 hu)
    let p8 := fun hu => cl234 p7 hu
    let p9 := fun hu => cl549 hu p8 a4 a7
    let p10 := fun hu => cl377 hu a0
    let p11 := of_not_ne (fun hu => cl90 a6 p10 hu)
    let p12 := fun hu => cl375 p11 hu
    let p13 := of_not_ne (fun hu => cl122 a2 hu p12)
    let p14 := fun hu => cl395 hu p13
    let p15 := of_not_ne (fun hu => cl114 a5 p14 hu)
    let p16 := fun hu => cl264 hu p15
    cl34 a3 p9 p16
  have cl560 : col 25 = 2 → col 38 ≠ 0 → col 35 ≠ 2 → col 4 ≠ 1 → col 39 ≠ 2 → col 32 ≠ 2 → col 12 ≠ 1 → col 20 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl557 a0 hu a2 a3 a4 a5 a6 a7)
    let p1 := fun hu => cl199 p0 hu
    let p2 := fun hu => cl387 a0 hu
    let p3 := of_not_ne (fun hu => cl154 a1 hu p2)
    let p4 := fun hu => cl428 p3 hu
    cl158 p1 p4 a4
  have cl561 : col 43 = 0 → col 18 ≠ 2 → col 41 = 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl187 hu a2
    let p1 := of_not_ne (fun hu => cl2 p0 hu a3)
    let p2 := fun hu => cl406 hu a0
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl556 hu a2 a3)
    let p5 := fun hu => cl229 hu p4
    let p6 := fun hu => cl349 hu a0
    let p7 := of_not_ne (fun hu => cl74 p6 hu a1)
    let p8 := fun hu => cl221 hu p7
    let p9 := of_not_ne (fun hu => cl18 p5 p8 hu)
    let p10 := fun hu => cl225 p9 hu
    let p11 := of_not_ne (fun hu => cl78 p3 hu p10)
    let p12 := fun hu => cl353 p11 hu
    let p13 := fun hu => cl268 hu a0
    let p14 := fun hu => cl397 hu a2
    let p15 := fun hu => cl379 hu a2
    let p16 := fun hu => cl168 a2 hu
    let p17 := fun hu => cl559 hu p12 p2 p13 p1 p14 p15 p16
    let p18 := of_not_ne (fun hu => cl554 hu a2 a3)
    let p19 := fun hu => cl309 p18 hu
    let p20 := of_not_ne (fun hu => cl130 hu p17 p19)
    let p21 := fun hu => cl217 hu p20
    let p22 := fun hu => cl212 hu p7
    let p23 := of_not_ne (fun hu => cl14 p21 p22 hu)
    let p24 := fun hu => cl216 p23 hu
    let p25 := of_not_ne (fun hu => cl122 p2 hu p24)
    let p26 := fun hu => cl395 hu p25
    let p27 := fun hu => cl415 p20 hu
    let p28 := of_not_ne (fun hu => cl471 p4 hu p8)
    let p29 := fun hu => cl345 p28 hu
    let p30 := fun hu => cl312 p18 hu
    let p31 := fun hu => cl53 hu p18
    let p32 := fun hu => cl182 p1 hu
    let p33 := fun hu => cl560 hu p27 p29 p8 p30 p19 p31 p32
    let p34 := fun hu => cl558 p20 p33 hu p22 p2 p13 a2 a3
    cl508 p1 p26 p34 p16
  have cl562 : col 32 = 0 → col 1 ≠ 0 → col 17 = 1 → col 14 ≠ 2 → col 8 ≠ 1 → col 0 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl131 a0 hu
    let p1 := fun hu => cl185 a5 hu
    let p2 := fun hu => cl526 hu a2 p0 p1
    let p3 := of_not_ne (fun hu => cl6 a1 hu p2)
    let p4 := fun hu => cl528 hu a2 a3 p0 p1
    let p5 := fun hu => cl182 a5 hu
    let p6 := of_not_ne (fun hu => cl525 p3 hu p4 p5)
    let p7 := fun hu => cl388 hu a0
    let p8 := of_not_ne (fun hu => cl544 p6 hu p7 p5)
    let p9 := fun hu => cl418 a0 hu
    let p10 := fun hu => cl179 a5 hu
    let p11 := of_not_ne (fun hu => cl538 p8 p9 hu p10)
    let p12 := fun hu => cl261 hu p11
    let p13 := of_not_ne (fun hu => cl34 hu a4 p12)
    let p14 := fun hu => cl235 hu a0
    let p15 := fun hu => cl234 hu p11
    let p16 := of_not_ne (fun hu => cl22 p14 hu p15)
    let p17 := fun hu => cl239 p16 hu
    cl552 p13 p17
  have cl563 : col 18 ≠ 2 → col 41 = 0 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl556 hu a1 a2)
    let p1 := fun hu => cl340 hu p0
    let p2 := fun hu => cl438 hu
    let p3 := fun hu => cl561 hu a0 a1 a2
    let p4 := fun hu => cl520 hu
    let p5 := of_not_ne (fun hu => cl174 p3 hu p4)
    let p6 := of_not_ne (fun hu => cl555 p5 a0 hu)
    let p7 := fun hu => cl227 p6 hu
    let p8 := of_not_ne (fun hu => cl98 p2 p7 hu)
    let p9 := fun hu => cl339 hu p8
    let p10 := of_not_ne (fun hu => cl70 p1 hu p9)
    let p11 := fun hu => cl344 p10 hu
    let p12 := fun hu => cl347 p10 hu
    let p13 := of_not_ne (fun hu => cl554 hu a1 a2)
    let p14 := fun hu => cl312 p13 hu
    let p15 := of_not_ne (fun hu => cl158 hu p12 p14)
    let p16 := fun hu => cl199 hu p15
    let p17 := fun hu => cl427 hu p15
    let p18 := fun hu => cl324 hu p8
    let p19 := fun hu => cl269 hu p5
    let p20 := fun hu => cl187 hu a1
    let p21 := of_not_ne (fun hu => cl2 p20 hu a2)
    let p22 := fun hu => cl562 hu p16 p10 p18 p19 p21
    let p23 := fun hu => cl309 p13 hu
    let p24 := of_not_ne (fun hu => cl130 p22 hu p23)
    let p25 := fun hu => cl416 p24 hu
    let p26 := of_not_ne (fun hu => cl154 p17 p25 hu)
    let p27 := fun hu => cl387 hu p26
    let p28 := fun hu => cl185 p21 hu
    let p29 := fun hu => cl421 hu a1
    let p30 := fun hu => cl410 p24 hu
    let p31 := of_not_ne (fun hu => cl138 p29 p30 hu)
    let p32 := fun hu => cl402 hu p31
    let p33 := of_not_ne (fun hu => cl118 hu p28 p32)
    let p34 := fun hu => cl316 hu p33
    let p35 := fun hu => cl182 p21 hu
    let p36 := fun hu => cl525 hu p27 p34 p35
    let p37 := of_not_ne (fun hu => cl6 p16 p36 hu)
    let p38 := fun hu => cl198 p37 hu
    let p39 := of_not_ne (fun hu => cl142 hu p11 p38)
    let p40 := fun hu => cl286 hu p39
    let p41 := fun hu => cl192 p37 hu
    let p42 := of_not_ne (fun hu => cl54 p34 hu p41)
    let p43 := fun hu => cl281 hu p42
    let p44 := fun hu => cl403 p33 hu
    let p45 := fun hu => cl413 p24 hu
    let p46 := of_not_ne (fun hu => cl146 p44 p45 hu)
    let p47 := fun hu => cl291 hu p46
    cl42 p40 p43 p47
  have cl564 : col 41 = 0 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl556 hu a0 a1)
    let p1 := fun hu => cl274 hu p0
    let p2 := of_not_ne (fun hu => cl563 hu a0 a1)
    let p3 := fun hu => cl273 hu p2
    let p4 := of_not_ne (fun hu => cl38 p1 hu p3)
    let p5 := fun hu => cl278 p4 hu
    let p6 := of_not_ne (fun hu => cl554 hu a0 a1)
    let p7 := fun hu => cl309 p6 hu
    let p8 := of_not_ne (fun hu => cl130 hu p5 p7)
    let p9 := fun hu => cl340 hu p0
    let p10 := fun hu => cl438 hu
    let p11 := fun hu => cl229 hu p0
    let p12 := fun hu => cl222 hu p2
    let p13 := of_not_ne (fun hu => cl18 p11 hu p12)
    let p14 := fun hu => cl227 p13 hu
    let p15 := of_not_ne (fun hu => cl98 p10 p14 hu)
    let p16 := fun hu => cl339 hu p15
    let p17 := of_not_ne (fun hu => cl70 p9 hu p16)
    let p18 := fun hu => cl324 hu p15
    let p19 := fun hu => cl537 hu p3 p5 a0
    let p20 := fun hu => cl187 hu a0
    let p21 := of_not_ne (fun hu => cl2 p20 hu a1)
    let p22 := of_not_ne (fun hu => cl562 p8 hu p17 p18 p19 p21)
    let p23 := fun hu => cl347 p17 hu
    let p24 := fun hu => cl312 p6 hu
    let p25 := of_not_ne (fun hu => cl158 hu p23 p24)
    cl199 p22 p25
  have cl565 : col 17 = 1 → col 14 ≠ 2 → col 8 ≠ 1 → col 39 ≠ 0 → col 12 ≠ 0 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl536 a2 a0 a6 a1 hu a5
    let p1 := of_not_ne (fun hu => cl50 a4 p0 hu)
    let p2 := fun hu => cl347 a0 hu
    let p3 := of_not_ne (fun hu => cl158 a3 p2 hu)
    cl312 p1 p3
  have cl567 : col 31 = 1 → col 30 ≠ 1 → col 9 ≠ 0 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl275 hu a0
    let p1 := of_not_ne (fun hu => cl38 a2 p0 hu)
    let p2 := fun hu => cl273 p1 hu
    let p3 := fun hu => cl230 hu a0
    let p4 := fun hu => cl555 hu p2 p3
    let p5 := fun hu => cl520 hu
    let p6 := of_not_ne (fun hu => cl174 hu p4 p5)
    let p7 := fun hu => cl349 hu p6
    let p8 := of_not_ne (fun hu => cl74 p7 hu p2)
    let p9 := fun hu => cl212 hu p8
    let p10 := fun hu => cl406 hu p6
    let p11 := of_not_ne (fun hu => cl122 p10 a1 hu)
    let p12 := fun hu => cl216 hu p11
    cl14 a3 p9 p12
  have cl568 : col 31 ≠ 0 → col 8 ≠ 1 → col 1 = 0 → col 32 = 0 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl235 hu a3
    let p1 := fun hu => cl307 hu a3
    let p2 := fun hu => cl376 hu a3
    let p3 := fun hu => cl564 hu a5
    let p4 := fun hu => cl188 a4 hu
    let p5 := of_not_ne (fun hu => cl166 p3 p4 hu)
    let p6 := fun hu => cl381 hu p5
    let p7 := of_not_ne (fun hu => cl90 p2 hu p6)
    let p8 := fun hu => cl374 p7 hu
    let p9 := fun hu => cl277 hu a3
    let p10 := fun hu => cl217 hu a3
    let p11 := fun hu => cl567 hu p8 p9 p10
    let p12 := of_not_ne (fun hu => cl126 a0 p11 hu)
    let p13 := fun hu => cl306 hu p12
    let p14 := of_not_ne (fun hu => cl50 p1 hu p13)
    let p15 := fun hu => cl543 hu a1 p14 a0 p13 a4 a5
    let p16 := of_not_ne (fun hu => cl34 hu a1 p15)
    let p17 := of_not_ne (fun hu => cl552 p16 hu)
    let p18 := fun hu => cl239 hu p17
    let p19 := fun hu => cl415 a3 hu
    let p20 := fun hu => cl311 p14 hu
    let p21 := of_not_ne (fun hu => cl524 a2 hu p19 p20)
    let p22 := fun hu => cl388 hu a3
    let p23 := fun hu => cl182 a4 hu
    let p24 := of_not_ne (fun hu => cl544 p21 hu p22 p23)
    let p25 := fun hu => cl418 a3 hu
    let p26 := fun hu => cl179 a4 hu
    let p27 := of_not_ne (fun hu => cl538 p24 p25 hu p26)
    let p28 := fun hu => cl234 hu p27
    cl22 p0 p18 p28
  have cl569 : col 8 ≠ 1 → col 1 = 0 → col 17 ≠ 2 → col 32 = 0 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl568 hu a0 a1 a3 a4 a5)
    let p1 := fun hu => cl340 hu p0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a2)
    let p3 := fun hu => cl199 a1 hu
    let p4 := fun hu => cl307 hu a3
    let p5 := of_not_ne (fun hu => cl565 p2 hu a0 p3 p4 a4 a5)
    let p6 := fun hu => cl438 hu
    let p7 := of_not_ne (fun hu => cl471 p0 a2 hu)
    let p8 := fun hu => cl227 p7 hu
    let p9 := of_not_ne (fun hu => cl98 p6 p8 hu)
    cl324 p5 p9
  have cl570 : col 39 = 1 → col 17 ≠ 2 → col 31 ≠ 1 → col 12 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl347 hu a0
    let p1 := of_not_ne (fun hu => cl70 hu p0 a1)
    let p2 := fun hu => cl340 p1 hu
    let p3 := fun hu => cl311 hu a0
    let p4 := of_not_ne (fun hu => cl50 a3 p3 hu)
    let p5 := fun hu => cl306 p4 hu
    cl126 p2 a2 p5
  have cl571 : col 1 = 0 → col 18 ≠ 1 → col 17 ≠ 2 → col 32 = 0 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl415 a3 hu
    let p1 := fun hu => cl376 hu a3
    let p2 := fun hu => cl564 hu a5
    let p3 := fun hu => cl188 a4 hu
    let p4 := of_not_ne (fun hu => cl166 p2 p3 hu)
    let p5 := fun hu => cl381 hu p4
    let p6 := of_not_ne (fun hu => cl90 p1 hu p5)
    let p7 := fun hu => cl374 p6 hu
    let p8 := fun hu => cl277 hu a3
    let p9 := fun hu => cl217 hu a3
    let p10 := fun hu => cl567 hu p7 p8 p9
    let p11 := fun hu => cl307 hu a3
    let p12 := fun hu => cl570 hu a2 p10 p11
    let p13 := of_not_ne (fun hu => cl524 a0 hu p0 p12)
    let p14 := of_not_ne (fun hu => cl569 hu a0 a2 a3 a4 a5)
    let p15 := of_not_ne (fun hu => cl535 p14 a1 p9 hu)
    let p16 := fun hu => cl334 hu p15
    let p17 := fun hu => cl179 a4 hu
    let p18 := of_not_ne (fun hu => cl66 p16 p17 hu)
    let p19 := fun hu => cl294 hu p18
    let p20 := fun hu => cl388 hu a3
    let p21 := fun hu => cl182 a4 hu
    cl544 p13 p19 p20 p21
  have cl572 : col 11 = 2 → col 18 ≠ 1 → col 32 = 0 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl217 hu a2
    let p1 := fun hu => cl294 a0 hu
    let p2 := of_not_ne (fun hu => cl66 hu a3 p1)
    let p3 := fun hu => cl334 p2 hu
    let p4 := fun hu => cl535 hu a1 p0 p3
    let p5 := fun hu => cl418 a2 hu
    let p6 := of_not_ne (fun hu => cl538 a0 p5 hu a3)
    let p7 := fun hu => cl261 hu p6
    let p8 := of_not_ne (fun hu => cl34 hu p4 p7)
    let p9 := fun hu => cl235 hu a2
    let p10 := fun hu => cl234 hu p6
    let p11 := of_not_ne (fun hu => cl22 p9 hu p10)
    let p12 := fun hu => cl239 p11 hu
    cl552 p8 p12
  have cl573 : col 31 ≠ 0 → col 17 ≠ 2 → col 32 = 0 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl277 hu a2
    let p1 := fun hu => cl376 hu a2
    let p2 := fun hu => cl564 hu a4
    let p3 := fun hu => cl188 a3 hu
    let p4 := of_not_ne (fun hu => cl166 p2 p3 hu)
    let p5 := fun hu => cl381 hu p4
    let p6 := of_not_ne (fun hu => cl90 p1 hu p5)
    let p7 := fun hu => cl374 p6 hu
    let p8 := fun hu => cl217 hu a2
    let p9 := fun hu => cl567 hu p7 p0 p8
    let p10 := of_not_ne (fun hu => cl126 a0 p9 hu)
    let p11 := fun hu => cl276 hu p10
    let p12 := of_not_ne (fun hu => cl38 p0 hu p11)
    let p13 := fun hu => cl272 p12 hu
    let p14 := fun hu => cl571 hu p13 a1 a2 a3 a4
    let p15 := fun hu => cl307 hu a2
    let p16 := fun hu => cl570 hu a1 p9 p15
    let p17 := fun hu => cl415 a2 hu
    let p18 := fun hu => cl179 a3 hu
    let p19 := fun hu => cl572 hu p13 a2 p18
    let p20 := fun hu => cl388 hu a2
    let p21 := fun hu => cl182 a3 hu
    let p22 := fun hu => cl544 hu p19 p20 p21
    let p23 := fun hu => cl306 hu p10
    let p24 := of_not_ne (fun hu => cl547 p16 p17 p22 p14 hu a0 p23 a3)
    let p25 := of_not_ne (fun hu => cl453 p24 hu a0 p23)
    let p26 := fun hu => cl131 a2 hu
    let p27 := fun hu => cl185 a3 hu
    let p28 := fun hu => cl526 hu p25 p26 p27
    let p29 := of_not_ne (fun hu => cl6 p14 hu p28)
    let p30 := fun hu => cl545 hu p14 p16 a0 p23
    let p31 := fun hu => cl528 hu p25 p30 p26 p27
    cl525 p29 p22 p31 p21
  have cl574 : col 17 ≠ 2 → col 32 = 0 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl573 hu a0 a1 a2 a3)
    let p1 := of_not_ne (fun hu => cl471 p0 a0 hu)
    let p2 := fun hu => cl221 p1 hu
    let p3 := fun hu => cl571 hu p2 a0 a1 a2 a3
    let p4 := fun hu => cl340 hu p0
    let p5 := of_not_ne (fun hu => cl70 p4 hu a0)
    let p6 := fun hu => cl131 a1 hu
    let p7 := fun hu => cl185 a2 hu
    let p8 := fun hu => cl526 hu p5 p6 p7
    let p9 := of_not_ne (fun hu => cl6 p3 hu p8)
    let p10 := fun hu => cl179 a2 hu
    let p11 := fun hu => cl572 hu p2 a1 p10
    let p12 := fun hu => cl388 hu a1
    let p13 := fun hu => cl182 a2 hu
    let p14 := fun hu => cl544 hu p11 p12 p13
    let p15 := fun hu => cl438 hu
    let p16 := fun hu => cl227 p1 hu
    let p17 := of_not_ne (fun hu => cl98 p15 p16 hu)
    let p18 := fun hu => cl324 hu p17
    let p19 := fun hu => cl528 hu p5 p18 p6 p7
    cl525 p9 p14 p19 p13
  have cl575 : col 32 = 0 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl217 hu a0
    let p1 := fun hu => cl376 hu a0
    let p2 := fun hu => cl564 hu a2
    let p3 := fun hu => cl188 a1 hu
    let p4 := of_not_ne (fun hu => cl166 p2 p3 hu)
    let p5 := fun hu => cl381 hu p4
    let p6 := of_not_ne (fun hu => cl90 p1 hu p5)
    let p7 := fun hu => cl374 p6 hu
    let p8 := fun hu => cl277 hu a0
    let p9 := fun hu => cl567 hu p7 p8 p0
    let p10 := of_not_ne (fun hu => cl574 hu a0 a1 a2)
    let p11 := fun hu => cl342 p10 hu
    let p12 := of_not_ne (fun hu => cl126 hu p9 p11)
    let p13 := fun hu => cl229 hu p12
    let p14 := fun hu => cl438 hu
    let p15 := fun hu => cl339 p10 hu
    let p16 := of_not_ne (fun hu => cl98 p14 hu p15)
    let p17 := fun hu => cl227 hu p16
    let p18 := of_not_ne (fun hu => cl18 p13 p17 hu)
    let p19 := fun hu => cl222 p18 hu
    let p20 := fun hu => cl555 hu p19 p17
    let p21 := fun hu => cl506 a0 hu
    let p22 := of_not_ne (fun hu => cl174 hu p20 p21)
    let p23 := fun hu => cl349 hu p22
    let p24 := of_not_ne (fun hu => cl74 p23 hu p19)
    let p25 := fun hu => cl212 hu p24
    let p26 := fun hu => cl406 hu p22
    let p27 := of_not_ne (fun hu => cl122 p26 p7 hu)
    let p28 := fun hu => cl216 hu p27
    cl14 p0 p25 p28
  have cl576 : col 32 = 1 → col 17 = 2 → col 34 ≠ 2 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl339 a1 hu
    let p2 := of_not_ne (fun hu => cl98 p0 hu p1)
    let p3 := fun hu => cl323 hu p2
    let p4 := fun hu => cl434 hu
    let p5 := fun hu => cl209 hu a0
    let p6 := of_not_ne (fun hu => cl10 p4 p5 hu)
    let p7 := fun hu => cl207 p6 hu
    let p8 := of_not_ne (fun hu => cl58 hu p3 p7)
    let p9 := fun hu => cl345 a1 hu
    let p10 := fun hu => cl329 hu a0
    let p11 := of_not_ne (fun hu => cl449 p8 hu p9 p10)
    let p12 := fun hu => cl413 a0 hu
    let p13 := fun hu => cl410 a0 hu
    let p14 := of_not_ne (fun hu => cl138 hu p13 a2)
    let p15 := fun hu => cl400 hu p14
    let p16 := of_not_ne (fun hu => cl118 p15 a3 hu)
    let p17 := fun hu => cl405 p16 hu
    let p18 := of_not_ne (fun hu => cl146 hu p12 p17)
    cl289 p11 p18
  have cl577 : col 8 = 1 → col 27 ≠ 0 → col 28 ≠ 2 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl37 a0 hu
    let p1 := fun hu => cl476 hu a1 a3 p0
    let p2 := fun hu => cl263 a0 hu
    cl114 p1 p2 a2
  have cl578 : col 40 ≠ 1 → col 32 = 2 → col 8 ≠ 0 → col 28 ≠ 2 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl420 a1 hu
    let p1 := of_not_ne (fun hu => cl162 hu a0 p0)
    let p2 := fun hu => cl391 hu p1
    let p3 := fun hu => cl577 hu p2 a3 a4
    let p4 := of_not_ne (fun hu => cl34 a2 p3 hu)
    let p5 := fun hu => cl261 p4 hu
    let p6 := fun hu => cl267 p4 hu
    cl527 a1 a0 p5 p6
  have cl579 : col 25 = 1 → col 32 = 2 → col 8 ≠ 0 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl564 hu a4
    let p1 := fun hu => cl188 a3 hu
    let p2 := of_not_ne (fun hu => cl166 p0 p1 hu)
    let p3 := fun hu => cl399 hu p2
    let p4 := fun hu => cl179 a3 hu
    let p5 := of_not_ne (fun hu => cl578 hu a1 a2 p3 p4)
    let p6 := fun hu => cl302 hu p5
    let p7 := fun hu => cl390 hu a1
    let p8 := of_not_ne (fun hu => cl454 a0 p6 hu p7 a4)
    let p9 := fun hu => cl331 p8 hu
    let p10 := fun hu => cl577 hu p9 p3 p4
    let p11 := of_not_ne (fun hu => cl34 a2 p10 hu)
    let p12 := fun hu => cl383 a0 hu
    let p13 := of_not_ne (fun hu => cl106 hu p12 p7)
    let p14 := fun hu => cl298 hu p13
    let p15 := of_not_ne (fun hu => cl46 p14 p6 hu)
    let p16 := fun hu => cl163 hu p5
    let p17 := of_not_ne (fun hu => cl538 p15 p16 hu p4)
    cl261 p11 p17
  have cl580 : col 27 = 2 → col 8 ≠ 0 → col 28 ≠ 2 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl112 hu a0
    let p1 := fun hu => cl577 hu p0 a2 a3
    let p2 := fun hu => cl261 hu a0
    cl34 a1 p1 p2
  have cl581 : col 32 = 1 → col 11 ≠ 2 → col 4 ≠ 1 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl410 a0 hu
    let p2 := fun hu => cl564 hu a4
    let p3 := fun hu => cl188 a3 hu
    let p4 := of_not_ne (fun hu => cl166 p2 p3 hu)
    let p5 := fun hu => cl423 hu p4
    let p6 := of_not_ne (fun hu => cl138 hu p1 p5)
    let p7 := fun hu => cl400 hu p6
    let p8 := of_not_ne (fun hu => cl507 p7 a4 hu a1 a0 a2)
    let p9 := fun hu => cl346 hu p8
    let p10 := fun hu => cl185 a3 hu
    let p11 := fun hu => cl576 a0 hu p5 p10
    let p12 := of_not_ne (fun hu => cl70 p9 hu p11)
    let p13 := fun hu => cl338 p12 hu
    let p14 := fun hu => cl310 hu p8
    let p15 := fun hu => cl308 hu a0
    let p16 := of_not_ne (fun hu => cl50 p14 p15 hu)
    let p17 := fun hu => cl306 p16 hu
    let p18 := fun hu => cl446 hu p17 p9 a2
    cl98 p0 p13 p18
  have cl582 : col 11 ≠ 2 → col 8 ≠ 1 → col 18 = 1 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl575 hu a3 a4
    let p1 := fun hu => cl221 hu a2
    let p2 := fun hu => cl581 hu a0 p1 a3 a4
    let p3 := of_not_ne (fun hu => cl130 p0 p2 hu)
    let p4 := fun hu => cl350 a2 hu
    let p5 := fun hu => cl520 hu
    let p6 := of_not_ne (fun hu => cl174 hu p4 p5)
    let p7 := fun hu => cl268 hu p6
    let p8 := fun hu => cl564 hu a4
    let p9 := fun hu => cl188 a3 hu
    let p10 := of_not_ne (fun hu => cl166 p8 p9 hu)
    let p11 := fun hu => cl399 hu p10
    let p12 := fun hu => cl179 a3 hu
    let p13 := of_not_ne (fun hu => cl578 hu p3 p7 p11 p12)
    let p14 := fun hu => cl302 hu p13
    let p15 := of_not_ne (fun hu => cl46 hu p14 a0)
    let p16 := fun hu => cl298 p15 hu
    let p17 := fun hu => cl182 a3 hu
    let p18 := fun hu => cl544 hu a0 p16 p17
    let p19 := fun hu => cl330 hu p3
    let p20 := fun hu => cl434 hu
    let p21 := fun hu => cl210 hu p3
    let p22 := of_not_ne (fun hu => cl10 p20 hu p21)
    let p23 := fun hu => cl206 p22 hu
    let p24 := of_not_ne (fun hu => cl34 p7 a1 hu)
    let p25 := fun hu => cl267 p24 hu
    let p26 := fun hu => cl580 hu p7 p11 p12
    let p27 := fun hu => cl542 p3 hu p19 p23 p25 p26 p12 a4
    let p28 := fun hu => cl579 hu p3 p7 a3 a4
    let p29 := fun hu => cl417 p3 hu
    let p30 := fun hu => cl272 hu a2
    let p31 := fun hu => cl279 hu p3
    let p32 := of_not_ne (fun hu => cl38 hu p30 p31)
    let p33 := fun hu => cl274 p32 hu
    let p34 := fun hu => cl309 hu p3
    let p35 := fun hu => cl543 p24 a1 hu p33 p34 a3 a4
    let p36 := of_not_ne (fun hu => cl50 hu p35 p34)
    let p37 := fun hu => cl310 p36 hu
    cl553 p18 p27 p28 p29 p37 p33 p34 a3
  have cl583 : col 11 = 2 → col 18 = 1 → col 32 ≠ 0 → col 34 ≠ 2 → col 28 ≠ 2 → col 29 ≠ 1 → col 20 ≠ 1 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl294 a0 hu
    let p1 := of_not_ne (fun hu => cl66 hu a7 p0)
    let p2 := fun hu => cl331 p1 hu
    let p3 := fun hu => cl350 a1 hu
    let p4 := fun hu => cl520 hu
    let p5 := of_not_ne (fun hu => cl174 hu p3 p4)
    let p6 := fun hu => cl268 hu p5
    let p7 := fun hu => cl580 hu p6 a4 a7
    let p8 := of_not_ne (fun hu => cl110 p2 hu p7)
    let p9 := fun hu => cl392 p8 hu
    let p10 := fun hu => cl577 hu p2 a4 a7
    let p11 := of_not_ne (fun hu => cl34 p6 p10 hu)
    let p12 := fun hu => cl267 p11 hu
    let p13 := fun hu => cl527 hu p9 p7 p12
    let p14 := of_not_ne (fun hu => cl130 a2 hu p13)
    let p15 := fun hu => cl308 hu p14
    let p16 := fun hu => cl438 hu
    let p17 := fun hu => cl413 p14 hu
    let p18 := fun hu => cl410 p14 hu
    let p19 := of_not_ne (fun hu => cl138 hu p18 a3)
    let p20 := fun hu => cl400 hu p19
    let p21 := of_not_ne (fun hu => cl118 p20 a5 hu)
    let p22 := fun hu => cl405 p21 hu
    let p23 := of_not_ne (fun hu => cl146 hu p17 p22)
    let p24 := fun hu => cl289 hu p23
    let p25 := fun hu => cl297 a0 hu
    let p26 := of_not_ne (fun hu => cl82 hu a6 p25)
    let p27 := fun hu => cl313 hu p26
    let p28 := fun hu => cl318 hu p21
    let p29 := of_not_ne (fun hu => cl54 p27 hu p28)
    let p30 := of_not_ne (fun hu => cl444 p29 p24 hu p14)
    let p31 := fun hu => cl198 p30 hu
    let p32 := fun hu => cl329 hu p14
    let p33 := fun hu => cl449 hu p24 p31 p32
    let p34 := fun hu => cl434 hu
    let p35 := fun hu => cl209 hu p14
    let p36 := of_not_ne (fun hu => cl10 p34 p35 hu)
    let p37 := fun hu => cl207 p36 hu
    let p38 := of_not_ne (fun hu => cl58 p33 hu p37)
    let p39 := fun hu => cl323 p38 hu
    let p40 := of_not_ne (fun hu => cl98 p16 p39 hu)
    let p41 := fun hu => cl326 p38 hu
    let p42 := of_not_ne (fun hu => cl142 hu p41 p31)
    let p43 := fun hu => cl343 hu p42
    let p44 := fun hu => cl221 hu a1
    let p45 := of_not_ne (fun hu => cl446 p40 hu p43 p44)
    let p46 := fun hu => cl306 hu p45
    let p47 := of_not_ne (fun hu => cl50 hu p15 p46)
    let p48 := fun hu => cl576 p14 hu a3 a5
    let p49 := of_not_ne (fun hu => cl70 p43 hu p48)
    let p50 := fun hu => cl347 p49 hu
    let p51 := fun hu => cl201 p30 hu
    let p52 := of_not_ne (fun hu => cl158 hu p50 p51)
    cl310 p47 p52
  have cl584 : col 18 = 1 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl575 hu a1 a2
    let p1 := fun hu => cl564 hu a2
    let p2 := fun hu => cl188 a1 hu
    let p3 := of_not_ne (fun hu => cl166 p1 p2 hu)
    let p4 := fun hu => cl423 hu p3
    let p5 := fun hu => cl399 hu p3
    let p6 := fun hu => cl185 a1 hu
    let p7 := fun hu => cl182 a1 hu
    let p8 := fun hu => cl179 a1 hu
    let p9 := fun hu => cl583 hu a0 p0 p4 p5 p6 p7 p8
    let p10 := fun hu => cl221 hu a0
    let p11 := fun hu => cl581 hu p9 p10 a1 a2
    let p12 := of_not_ne (fun hu => cl130 p0 p11 hu)
    let p13 := fun hu => cl350 a0 hu
    let p14 := fun hu => cl520 hu
    let p15 := of_not_ne (fun hu => cl174 hu p13 p14)
    let p16 := fun hu => cl268 hu p15
    let p17 := of_not_ne (fun hu => cl578 hu p12 p16 p5 p8)
    let p18 := fun hu => cl302 hu p17
    let p19 := of_not_ne (fun hu => cl582 p9 hu a0 a1 a2)
    let p20 := of_not_ne (fun hu => cl577 p19 hu p5 p8)
    let p21 := fun hu => cl331 hu p20
    let p22 := of_not_ne (fun hu => cl46 hu p18 p9)
    let p23 := fun hu => cl298 p22 hu
    let p24 := fun hu => cl544 hu p9 p23 p7
    let p25 := fun hu => cl434 hu
    let p26 := fun hu => cl210 hu p12
    let p27 := of_not_ne (fun hu => cl10 p25 hu p26)
    let p28 := fun hu => cl206 p27 hu
    let p29 := fun hu => cl579 hu p12 p16 a1 a2
    let p30 := fun hu => cl414 p12 hu
    let p31 := fun hu => cl330 hu p12
    let p32 := fun hu => cl295 p22 hu
    let p33 := fun hu => cl468 hu p28 p29 p30 p31 p32 a2
    let p34 := fun hu => cl417 p12 hu
    let p35 := fun hu => cl272 hu a0
    let p36 := fun hu => cl279 hu p12
    let p37 := of_not_ne (fun hu => cl38 hu p35 p36)
    let p38 := fun hu => cl274 p37 hu
    let p39 := fun hu => cl309 hu p12
    let p40 := of_not_ne (fun hu => cl553 p24 p33 p29 p34 hu p38 p39 a1)
    let p41 := of_not_ne (fun hu => cl453 p40 hu p38 p39)
    let p42 := fun hu => cl159 p40 hu
    let p43 := fun hu => cl545 hu p33 p42 p38 p39
    let p44 := fun hu => cl310 hu p40
    let p45 := of_not_ne (fun hu => cl50 p44 hu p39)
    cl523 p18 p21 p41 p43 p45 a1 a2
  have cl585 : col 31 ≠ 0 → col 39 = 0 → col 39 ≠ 1 → col 1 ≠ 0 → col 16 ≠ 0 → col 11 ≠ 1 → col 12 ≠ 2 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl453 a1 hu a0 a6)
    let p1 := fun hu => cl545 hu a3 a2 a0 a6
    let p2 := fun hu => cl310 hu a1
    let p3 := of_not_ne (fun hu => cl50 p2 hu a6)
    cl523 a5 a4 p0 p1 p3 a7 a8
  have cl586 : col 39 = 0 → col 4 ≠ 1 → col 39 ≠ 1 → col 1 ≠ 0 → col 16 ≠ 0 → col 11 ≠ 1 → col 12 ≠ 2 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl310 hu a0
    let p1 := of_not_ne (fun hu => cl50 p0 hu a6)
    let p2 := fun hu => cl346 hu a0
    let p3 := of_not_ne (fun hu => cl585 hu a0 a2 a3 a4 a5 a6 a7 a8)
    let p4 := fun hu => cl229 hu p3
    let p5 := fun hu => cl531 hu p1 p2 p4 a7 a8
    let p6 := fun hu => cl520 hu
    let p7 := of_not_ne (fun hu => cl174 hu p5 p6)
    let p8 := fun hu => cl349 hu p7
    let p9 := fun hu => cl584 hu a7 a8
    let p10 := of_not_ne (fun hu => cl18 p4 a1 hu)
    let p11 := fun hu => cl222 p10 hu
    cl74 p8 p9 p11
  have cl587 : col 4 ≠ 1 → col 25 ≠ 2 → col 1 ≠ 0 → col 16 ≠ 0 → col 11 ≠ 1 → col 25 ≠ 1 → col 38 ≠ 2 → col 12 ≠ 2 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl102 hu a5 a1)
    let p1 := fun hu => cl385 p0 hu
    let p2 := of_not_ne (fun hu => cl154 p1 hu a6)
    let p3 := fun hu => cl428 p2 hu
    let p4 := fun hu => cl586 hu a0 p3 a2 a3 a4 a7 a8 a9
    let p5 := of_not_ne (fun hu => cl158 p4 p3 hu)
    let p6 := fun hu => cl348 hu p5
    let p7 := fun hu => cl471 hu p6 a0
    cl547 p3 p1 a1 a2 p4 p7 a7 a8
  have cl588 : col 39 ≠ 0 → col 35 ≠ 0 → col 14 ≠ 2 → col 25 ≠ 2 → col 1 ≠ 0 → col 25 ≠ 1 → col 38 ≠ 2 → col 12 ≠ 2 → col 0 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl102 hu a5 a3)
    let p1 := fun hu => cl385 p0 hu
    let p2 := of_not_ne (fun hu => cl154 p1 hu a6)
    let p3 := fun hu => cl428 p2 hu
    let p4 := of_not_ne (fun hu => cl158 a0 p3 hu)
    let p5 := fun hu => cl201 hu p4
    let p6 := of_not_ne (fun hu => cl553 a3 a4 a5 a6 a0 hu a7 a8)
    let p7 := fun hu => cl304 hu p6
    let p8 := of_not_ne (fun hu => cl50 p7 hu a7)
    cl539 a3 p1 p5 a1 a2 p8 a8
  have cl589 : col 32 = 2 → col 11 ≠ 2 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl436 hu
    let p1 := fun hu => cl369 hu a0
    let p2 := of_not_ne (fun hu => cl86 p0 hu p1)
    let p3 := fun hu => cl371 p2 hu
    let p4 := fun hu => cl552 hu p3
    let p5 := fun hu => cl564 hu a3
    let p6 := fun hu => cl188 a2 hu
    let p7 := of_not_ne (fun hu => cl166 p5 p6 hu)
    let p8 := fun hu => cl399 hu p7
    let p9 := fun hu => cl179 a2 hu
    let p10 := of_not_ne (fun hu => cl578 hu a0 p4 p8 p9)
    let p11 := fun hu => cl302 hu p10
    let p12 := of_not_ne (fun hu => cl46 hu p11 a1)
    let p13 := fun hu => cl292 p12 hu
    let p14 := fun hu => cl434 hu
    let p15 := fun hu => cl210 hu a0
    let p16 := of_not_ne (fun hu => cl10 p14 hu p15)
    let p17 := fun hu => cl206 p16 hu
    let p18 := fun hu => cl438 hu
    let p19 := fun hu => cl298 p12 hu
    let p20 := fun hu => cl182 a2 hu
    let p21 := fun hu => cl544 hu a1 p19 p20
    let p22 := fun hu => cl579 hu a0 p4 a2 a3
    let p23 := fun hu => cl414 a0 hu
    let p24 := fun hu => cl330 hu a0
    let p25 := fun hu => cl295 p12 hu
    let p26 := fun hu => cl468 hu p17 p22 p23 p24 p25 a3
    let p27 := fun hu => cl417 a0 hu
    let p28 := fun hu => cl309 hu a0
    let p29 := of_not_ne (fun hu => cl587 hu p21 p26 p13 p11 p22 p27 p28 a2 a3)
    let p30 := fun hu => cl227 p29 hu
    let p31 := of_not_ne (fun hu => cl98 p18 p30 hu)
    let p32 := fun hu => cl324 hu p31
    let p33 := of_not_ne (fun hu => cl58 hu p17 p32)
    let p34 := fun hu => cl325 p33 hu
    let p35 := of_not_ne (fun hu => cl588 hu p34 p32 p21 p26 p22 p27 p28 a2)
    let p36 := fun hu => cl346 hu p35
    let p37 := fun hu => cl339 hu p31
    let p38 := of_not_ne (fun hu => cl70 p36 hu p37)
    let p39 := fun hu => cl310 hu p35
    let p40 := of_not_ne (fun hu => cl50 p39 hu p28)
    cl523 p11 p13 p38 p32 p40 a2 a3
  have cl590 : col 1 ≠ 2 → col 1 ≠ 1 → col 10 ≠ 0 → col 29 ≠ 0 → col 32 = 1 → col 11 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl444 hu a2 a0 a4
    let p1 := fun hu => cl389 hu a4
    cl448 a0 p0 a1 a3 p1 a5 a6
  have cl591 : col 39 = 1 → col 10 ≠ 0 → col 29 ≠ 0 → col 17 ≠ 2 → col 32 = 1 → col 11 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl200 hu a0
    let p1 := of_not_ne (fun hu => cl590 hu p0 a1 a2 a4 a5 a6)
    let p2 := fun hu => cl198 p1 hu
    let p3 := fun hu => cl329 hu a4
    let p4 := fun hu => cl449 hu a1 p2 p3
    let p5 := fun hu => cl434 hu
    let p6 := fun hu => cl209 hu a4
    let p7 := of_not_ne (fun hu => cl10 p5 p6 hu)
    let p8 := fun hu => cl207 p7 hu
    let p9 := of_not_ne (fun hu => cl58 p4 hu p8)
    let p10 := fun hu => cl347 hu a0
    let p11 := of_not_ne (fun hu => cl70 hu p10 a3)
    let p12 := fun hu => cl343 p11 hu
    let p13 := of_not_ne (fun hu => cl142 p12 hu p2)
    cl326 p9 p13
  have cl592 : col 11 ≠ 2 → col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl575 hu a1 a2
    let p1 := fun hu => cl589 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => cl130 p0 hu p1)
    let p3 := fun hu => cl377 hu p2
    let p4 := fun hu => cl564 hu a2
    let p5 := fun hu => cl188 a1 hu
    let p6 := of_not_ne (fun hu => cl166 p4 p5 hu)
    let p7 := fun hu => cl381 hu p6
    let p8 := of_not_ne (fun hu => cl90 hu p3 p7)
    let p9 := fun hu => cl373 p8 hu
    let p10 := fun hu => cl584 hu a1 a2
    let p11 := of_not_ne (fun hu => cl581 p2 a0 hu a1 a2)
    let p12 := fun hu => cl230 p11 hu
    let p13 := fun hu => cl413 p2 hu
    let p14 := fun hu => cl410 p2 hu
    let p15 := fun hu => cl423 hu p6
    let p16 := of_not_ne (fun hu => cl138 hu p14 p15)
    let p17 := fun hu => cl400 hu p16
    let p18 := fun hu => cl185 a1 hu
    let p19 := of_not_ne (fun hu => cl118 p17 p18 hu)
    let p20 := fun hu => cl405 p19 hu
    let p21 := of_not_ne (fun hu => cl146 hu p13 p20)
    let p22 := fun hu => cl289 hu p21
    let p23 := fun hu => cl576 p2 hu p15 p18
    let p24 := fun hu => cl591 hu p22 p17 p23 p2 a0 a2
    let p25 := fun hu => cl445 hu p17 p2 a0 a2
    let p26 := of_not_ne (fun hu => cl158 hu p24 p25)
    let p27 := fun hu => cl310 hu p26
    let p28 := fun hu => cl308 hu p2
    let p29 := of_not_ne (fun hu => cl50 p27 p28 hu)
    let p30 := fun hu => cl306 p29 hu
    let p31 := of_not_ne (fun hu => cl126 hu p12 p30)
    let p32 := fun hu => cl274 hu p31
    let p33 := fun hu => cl278 hu p2
    let p34 := of_not_ne (fun hu => cl38 p32 p33 hu)
    let p35 := fun hu => cl273 p34 hu
    let p36 := of_not_ne (fun hu => cl74 hu p10 p35)
    let p37 := fun hu => cl349 p36 hu
    let p38 := fun hu => cl520 hu
    let p39 := of_not_ne (fun hu => cl174 p37 hu p38)
    let p40 := fun hu => cl407 hu p39
    let p41 := fun hu => cl211 hu p36
    let p42 := fun hu => cl218 hu p2
    let p43 := of_not_ne (fun hu => cl14 p41 p42 hu)
    let p44 := fun hu => cl216 p43 hu
    cl122 p9 p40 p44
  have cl593 : col 32 = 1 → col 30 ≠ 1 → col 13 ≠ 0 → col 18 ≠ 1 → col 34 ≠ 2 → col 22 ≠ 2 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl413 a0 hu
    let p1 := fun hu => cl410 a0 hu
    let p2 := of_not_ne (fun hu => cl138 hu p1 a4)
    let p3 := fun hu => cl400 hu p2
    let p4 := of_not_ne (fun hu => cl118 p3 a6 hu)
    let p5 := fun hu => cl405 p4 hu
    let p6 := of_not_ne (fun hu => cl146 hu p0 p5)
    let p7 := fun hu => cl289 hu p6
    let p8 := fun hu => cl318 hu p4
    let p9 := of_not_ne (fun hu => cl54 a2 hu p8)
    let p10 := of_not_ne (fun hu => cl444 p9 p7 hu a0)
    let p11 := fun hu => cl198 p10 hu
    let p12 := fun hu => cl329 hu a0
    let p13 := fun hu => cl449 hu p7 p11 p12
    let p14 := fun hu => cl434 hu
    let p15 := fun hu => cl209 hu a0
    let p16 := of_not_ne (fun hu => cl10 p14 p15 hu)
    let p17 := fun hu => cl207 p16 hu
    let p18 := of_not_ne (fun hu => cl58 p13 hu p17)
    let p19 := fun hu => cl326 p18 hu
    let p20 := of_not_ne (fun hu => cl142 hu p19 p11)
    let p21 := fun hu => cl343 hu p20
    let p22 := fun hu => cl576 a0 hu a4 a6
    let p23 := of_not_ne (fun hu => cl70 p21 hu p22)
    let p24 := fun hu => cl347 p23 hu
    let p25 := fun hu => cl201 p10 hu
    let p26 := of_not_ne (fun hu => cl158 hu p24 p25)
    let p27 := fun hu => cl310 hu p26
    let p28 := fun hu => cl308 hu a0
    let p29 := fun hu => cl278 hu a0
    let p30 := fun hu => cl218 hu a0
    let p31 := fun hu => cl377 hu a0
    let p32 := of_not_ne (fun hu => cl90 hu p31 a5)
    let p33 := fun hu => cl373 p32 hu
    let p34 := of_not_ne (fun hu => cl122 p33 a1 hu)
    let p35 := fun hu => cl216 hu p34
    let p36 := of_not_ne (fun hu => cl14 hu p30 p35)
    let p37 := fun hu => cl211 p36 hu
    let p38 := of_not_ne (fun hu => cl74 p37 a3 hu)
    let p39 := fun hu => cl273 hu p38
    let p40 := of_not_ne (fun hu => cl38 hu p29 p39)
    let p41 := fun hu => cl274 p40 hu
    let p42 := fun hu => cl341 p23 hu
    let p43 := of_not_ne (fun hu => cl126 p41 p42 hu)
    let p44 := fun hu => cl306 hu p43
    cl50 p27 p28 p44
  have cl594 : col 0 = 1 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl179 a0 hu
    let p1 := of_not_ne (fun hu => cl592 hu a0 a1)
    let p2 := fun hu => cl294 p1 hu
    let p3 := of_not_ne (fun hu => cl66 hu p0 p2)
    let p4 := fun hu => cl331 p3 hu
    let p5 := fun hu => cl436 hu
    let p6 := fun hu => cl575 hu a0 a1
    let p7 := fun hu => cl334 p3 hu
    let p8 := fun hu => cl564 hu a1
    let p9 := fun hu => cl188 a0 hu
    let p10 := of_not_ne (fun hu => cl166 p8 p9 hu)
    let p11 := fun hu => cl399 hu p10
    let p12 := of_not_ne (fun hu => cl114 p7 hu p11)
    let p13 := fun hu => cl395 p12 hu
    let p14 := fun hu => cl182 a0 hu
    let p15 := fun hu => cl297 p1 hu
    let p16 := of_not_ne (fun hu => cl82 hu p14 p15)
    let p17 := fun hu => cl313 hu p16
    let p18 := fun hu => cl584 hu a0 a1
    let p19 := fun hu => cl423 hu p10
    let p20 := fun hu => cl381 hu p10
    let p21 := fun hu => cl185 a0 hu
    let p22 := fun hu => cl593 hu p13 p17 p18 p19 p20 p21
    let p23 := of_not_ne (fun hu => cl130 p6 p22 hu)
    let p24 := fun hu => cl369 hu p23
    let p25 := of_not_ne (fun hu => cl86 p5 hu p24)
    let p26 := fun hu => cl371 p25 hu
    let p27 := fun hu => cl552 hu p26
    let p28 := fun hu => cl580 hu p27 p11 p0
    let p29 := of_not_ne (fun hu => cl110 p4 hu p28)
    let p30 := of_not_ne (fun hu => cl578 hu p23 p27 p11 p0)
    cl392 p29 p30
  have cl596 : col 25 ≠ 1 → col 13 = 1 → col 18 ≠ 1 → col 29 ≠ 1 → col 32 = 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl210 hu a4
    let p2 := of_not_ne (fun hu => cl10 p0 hu p1)
    let p3 := fun hu => cl206 p2 hu
    let p4 := fun hu => cl414 a4 hu
    let p5 := fun hu => cl330 hu a4
    let p6 := fun hu => cl594 hu a5
    let p7 := of_not_ne (fun hu => cl2 hu p6 a5)
    let p8 := fun hu => cl181 p7 hu
    let p9 := fun hu => cl468 hu p3 a0 p4 p5 p8 a5
    let p10 := fun hu => cl191 hu a1
    let p11 := of_not_ne (fun hu => cl6 p9 p10 hu)
    let p12 := fun hu => cl195 p11 hu
    let p13 := of_not_ne (fun hu => cl102 hu a0 p12)
    let p14 := fun hu => cl385 p13 hu
    let p15 := fun hu => cl417 a4 hu
    let p16 := of_not_ne (fun hu => cl154 p14 hu p15)
    let p17 := fun hu => cl428 p16 hu
    let p18 := fun hu => cl201 p11 hu
    let p19 := of_not_ne (fun hu => cl158 hu p17 p18)
    let p20 := fun hu => cl198 p11 hu
    let p21 := fun hu => cl455 hu p3 p20
    let p22 := fun hu => cl309 hu a4
    let p23 := of_not_ne (fun hu => cl453 p19 p21 hu p22)
    let p24 := fun hu => cl229 hu p23
    let p25 := fun hu => cl438 hu
    let p26 := fun hu => cl346 hu p19
    let p27 := of_not_ne (fun hu => cl70 p26 p21 hu)
    let p28 := fun hu => cl339 p27 hu
    let p29 := of_not_ne (fun hu => cl98 p25 hu p28)
    let p30 := fun hu => cl227 hu p29
    let p31 := of_not_ne (fun hu => cl18 p24 p30 hu)
    let p32 := fun hu => cl222 p31 hu
    let p33 := of_not_ne (fun hu => cl74 hu a2 p32)
    let p34 := fun hu => cl555 hu p32 p30
    let p35 := fun hu => cl520 hu
    let p36 := of_not_ne (fun hu => cl174 hu p34 p35)
    cl349 p33 p36
  have cl597 : col 11 = 1 → col 28 ≠ 2 → col 32 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl302 a0 hu
    let p1 := fun hu => cl293 a0 hu
    let p2 := of_not_ne (fun hu => cl578 p0 a2 hu a1 p1)
    let p3 := fun hu => cl436 hu
    let p4 := fun hu => cl369 hu a2
    let p5 := of_not_ne (fun hu => cl86 p3 hu p4)
    let p6 := fun hu => cl371 p5 hu
    cl552 p2 p6
  have cl598 : col 17 = 1 → col 13 = 0 → col 13 ≠ 2 → col 29 ≠ 1 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl528 a1 a0 hu a4 a3)
    let p1 := fun hu => cl438 hu
    let p2 := fun hu => cl338 a0 hu
    let p3 := of_not_ne (fun hu => cl98 p1 p2 hu)
    cl324 p0 p3
  have cl599 : col 17 = 0 → col 39 ≠ 1 → col 1 ≠ 0 → col 32 = 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl340 a0 hu
    let p1 := fun hu => cl434 hu
    let p2 := fun hu => cl210 hu a3
    let p3 := of_not_ne (fun hu => cl10 p1 hu p2)
    let p4 := fun hu => cl206 p3 hu
    let p5 := fun hu => cl414 a3 hu
    let p6 := fun hu => cl330 hu a3
    let p7 := fun hu => cl309 hu a3
    let p8 := fun hu => cl466 hu p0 p4 p5 p6 p7 a4
    let p9 := fun hu => cl346 a0 hu
    let p10 := of_not_ne (fun hu => cl158 p9 a1 hu)
    let p11 := fun hu => cl201 hu p10
    cl6 a2 p8 p11
  have cl600 : col 39 ≠ 1 → col 4 ≠ 2 → col 17 ≠ 1 → col 1 ≠ 0 → col 32 = 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl599 hu a0 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl70 p1 a2 hu)
    let p3 := fun hu => cl339 p2 hu
    let p4 := of_not_ne (fun hu => cl98 p0 hu p3)
    let p5 := fun hu => cl227 hu p4
    let p6 := of_not_ne (fun hu => cl18 hu p5 a1)
    let p7 := fun hu => cl348 p2 hu
    let p8 := of_not_ne (fun hu => cl158 hu a0 p7)
    let p9 := fun hu => cl309 hu a4
    let p10 := of_not_ne (fun hu => cl453 p8 a2 hu p9)
    cl229 p6 p10
  have cl601 : col 39 = 1 → col 1 ≠ 0 → col 25 ≠ 1 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl428 hu a0
    let p1 := of_not_ne (fun hu => cl154 hu p0 a3)
    let p2 := fun hu => cl385 hu p1
    let p3 := fun hu => cl200 hu a0
    let p4 := of_not_ne (fun hu => cl6 a1 p3 hu)
    let p5 := fun hu => cl195 p4 hu
    cl102 p2 a2 p5
  have cl602 : col 4 = 2 → col 18 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl222 a0 hu
    let p1 := of_not_ne (fun hu => cl74 hu a1 p0)
    let p2 := fun hu => cl21 hu a0
    let p3 := fun hu => cl555 hu p0 p2
    let p4 := fun hu => cl520 hu
    let p5 := of_not_ne (fun hu => cl174 hu p3 p4)
    cl349 p1 p5
  have cl603 : col 11 = 1 → col 32 = 2 → col 16 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl293 a0 hu
    let p1 := of_not_ne (fun hu => cl66 a2 p0 hu)
    let p2 := of_not_ne (fun hu => cl597 a0 hu a1)
    cl336 p1 p2
  have cl604 : col 18 ≠ 1 → col 29 ≠ 1 → col 32 = 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl210 hu a2
    let p2 := of_not_ne (fun hu => cl10 p0 hu p1)
    let p3 := fun hu => cl206 p2 hu
    let p4 := fun hu => cl594 hu a3
    let p5 := of_not_ne (fun hu => cl2 hu p4 a3)
    let p6 := fun hu => cl178 p5 hu
    let p7 := fun hu => cl603 hu a2 p6
    let p8 := fun hu => cl390 hu a2
    let p9 := fun hu => cl454 hu p7 p6 p8 a3
    let p10 := fun hu => cl414 a2 hu
    let p11 := fun hu => cl330 hu a2
    let p12 := fun hu => cl181 p5 hu
    let p13 := fun hu => cl468 hu p3 p9 p10 p11 p12 a3
    let p14 := fun hu => cl417 a2 hu
    let p15 := fun hu => cl601 hu p13 p9 p14
    let p16 := fun hu => cl602 hu a0
    let p17 := fun hu => cl596 p9 hu a0 a1 a2 a3
    let p18 := fun hu => cl184 p5 hu
    let p19 := of_not_ne (fun hu => cl118 p18 a1 hu)
    let p20 := fun hu => cl318 hu p19
    let p21 := of_not_ne (fun hu => cl54 hu p17 p20)
    let p22 := fun hu => cl133 hu a2
    let p23 := fun hu => cl598 hu p21 p20 a1 p22
    cl600 p15 p16 p23 p13 a2 p18
  have cl605 : col 29 ≠ 1 → col 32 = 2 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl210 hu a1
    let p2 := of_not_ne (fun hu => cl10 p0 hu p1)
    let p3 := fun hu => cl206 p2 hu
    let p4 := fun hu => cl594 hu a2
    let p5 := of_not_ne (fun hu => cl2 hu p4 a2)
    let p6 := fun hu => cl178 p5 hu
    let p7 := fun hu => cl603 hu a1 p6
    let p8 := fun hu => cl390 hu a1
    let p9 := fun hu => cl454 hu p7 p6 p8 a2
    let p10 := fun hu => cl414 a1 hu
    let p11 := fun hu => cl330 hu a1
    let p12 := fun hu => cl181 p5 hu
    let p13 := fun hu => cl468 hu p3 p9 p10 p11 p12 a2
    let p14 := fun hu => cl417 a1 hu
    let p15 := fun hu => cl601 hu p13 p9 p14
    let p16 := of_not_ne (fun hu => cl604 hu a0 a1 a2)
    let p17 := fun hu => cl272 hu p16
    let p18 := fun hu => cl279 hu a1
    let p19 := of_not_ne (fun hu => cl38 hu p17 p18)
    let p20 := fun hu => cl274 p19 hu
    let p21 := fun hu => cl309 hu a1
    let p22 := fun hu => cl184 p5 hu
    let p23 := fun hu => cl466 hu p20 p3 p10 p11 p21 p22
    let p24 := of_not_ne (fun hu => cl6 p13 p23 hu)
    let p25 := fun hu => cl201 p24 hu
    let p26 := of_not_ne (fun hu => cl158 hu p15 p25)
    let p27 := fun hu => cl198 p24 hu
    let p28 := fun hu => cl455 hu p3 p27
    cl453 p26 p28 p20 p21
  have cl606 : col 17 ≠ 1 → col 39 ≠ 1 → col 1 ≠ 0 → col 32 = 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl599 hu a1 a2 a3 a4
    let p1 := of_not_ne (fun hu => cl70 p0 a0 hu)
    let p2 := fun hu => cl348 p1 hu
    let p3 := of_not_ne (fun hu => cl158 hu a1 p2)
    let p4 := of_not_ne (fun hu => cl600 a1 hu a0 a2 a3 a4)
    let p5 := of_not_ne (fun hu => cl602 p4 hu)
    let p6 := fun hu => cl272 hu p5
    let p7 := fun hu => cl279 hu a3
    let p8 := of_not_ne (fun hu => cl38 hu p6 p7)
    let p9 := fun hu => cl274 p8 hu
    let p10 := fun hu => cl309 hu a3
    cl453 p3 a0 p9 p10
  have cl607 : col 32 = 2 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl210 hu a0
    let p2 := of_not_ne (fun hu => cl10 p0 hu p1)
    let p3 := fun hu => cl206 p2 hu
    let p4 := fun hu => cl438 hu
    let p5 := fun hu => cl594 hu a1
    let p6 := of_not_ne (fun hu => cl2 hu p5 a1)
    let p7 := fun hu => cl178 p6 hu
    let p8 := fun hu => cl603 hu a0 p7
    let p9 := fun hu => cl390 hu a0
    let p10 := fun hu => cl454 hu p8 p7 p9 a1
    let p11 := fun hu => cl414 a0 hu
    let p12 := fun hu => cl330 hu a0
    let p13 := fun hu => cl181 p6 hu
    let p14 := fun hu => cl468 hu p3 p10 p11 p12 p13 a1
    let p15 := fun hu => cl417 a0 hu
    let p16 := fun hu => cl601 hu p14 p10 p15
    let p17 := of_not_ne (fun hu => cl605 hu a0 a1)
    let p18 := fun hu => cl119 hu p17
    let p19 := of_not_ne (fun hu => cl606 hu p16 p14 a0 p18)
    let p20 := fun hu => cl338 p19 hu
    let p21 := of_not_ne (fun hu => cl98 p4 p20 hu)
    let p22 := fun hu => cl324 hu p21
    let p23 := of_not_ne (fun hu => cl58 hu p3 p22)
    let p24 := fun hu => cl319 p23 hu
    let p25 := fun hu => cl317 hu p17
    let p26 := fun hu => cl464 hu p25 p11 p18
    let p27 := of_not_ne (fun hu => cl455 p19 p3 hu)
    let p28 := fun hu => cl288 hu p27
    let p29 := of_not_ne (fun hu => cl42 p26 hu p28)
    let p30 := fun hu => cl284 p29 hu
    cl62 p24 p30 p12
  have cl608 : col 18 = 1 → col 9 ≠ 0 → col 17 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl272 hu a0
    let p1 := of_not_ne (fun hu => cl38 a1 p0 hu)
    let p2 := fun hu => cl73 a2 hu
    let p3 := fun hu => cl221 hu a0
    let p4 := fun hu => cl471 hu p2 p3
    let p5 := fun hu => cl341 a2 hu
    let p6 := of_not_ne (fun hu => cl126 p4 p5 hu)
    cl276 p1 p6
  have cl609 : col 43 = 1 → col 30 ≠ 2 → col 28 ≠ 1 → col 5 ≠ 0 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl269 hu a0
    let p1 := fun hu => cl407 hu a0
    let p2 := of_not_ne (fun hu => cl122 hu p1 a1)
    let p3 := fun hu => cl394 hu p2
    let p4 := of_not_ne (fun hu => cl114 p3 a2 hu)
    let p5 := fun hu => cl264 hu p4
    let p6 := of_not_ne (fun hu => cl34 hu p0 p5)
    let p7 := of_not_ne (fun hu => cl552 p6 hu)
    let p8 := fun hu => cl239 hu p7
    let p9 := fun hu => cl259 p6 hu
    let p10 := fun hu => cl336 hu p4
    let p11 := of_not_ne (fun hu => cl66 a4 hu p10)
    let p12 := fun hu => cl332 p11 hu
    let p13 := of_not_ne (fun hu => cl110 p9 p12 hu)
    let p14 := fun hu => cl234 hu p13
    cl22 a3 p8 p14
  have cl611 : col 29 ≠ 1 → col 32 ≠ 1 → col 13 ≠ 1 → col 17 = 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl118 a4 a0 hu)
    let p1 := fun hu => cl318 hu p0
    let p2 := fun hu => cl598 a3 hu p1 a0 a1
    cl54 p2 a2 p1
  have cl612 : col 32 = 0 → col 13 ≠ 1 → col 17 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl217 hu a0
    let p1 := fun hu => cl376 hu a0
    let p2 := fun hu => cl564 hu a3
    let p3 := fun hu => cl409 a0 hu
    let p4 := fun hu => cl131 a0 hu
    let p5 := fun hu => cl594 hu a3
    let p6 := of_not_ne (fun hu => cl2 hu p5 a3)
    let p7 := fun hu => cl184 p6 hu
    let p8 := of_not_ne (fun hu => cl611 hu p4 a1 a2 p7)
    let p9 := fun hu => cl401 p8 hu
    let p10 := of_not_ne (fun hu => cl138 p3 p9 hu)
    let p11 := fun hu => cl423 p10 hu
    let p12 := of_not_ne (fun hu => cl166 p2 hu p11)
    let p13 := fun hu => cl380 hu p12
    let p14 := of_not_ne (fun hu => cl90 p1 p13 hu)
    let p15 := fun hu => cl375 p14 hu
    let p16 := fun hu => cl398 hu p12
    let p17 := fun hu => cl235 hu a0
    let p18 := fun hu => cl178 p6 hu
    let p19 := fun hu => cl609 hu p15 p16 p17 p18
    let p20 := fun hu => cl506 a0 hu
    let p21 := of_not_ne (fun hu => cl174 hu p19 p20)
    let p22 := fun hu => cl406 hu p21
    let p23 := of_not_ne (fun hu => cl122 p22 hu p15)
    let p24 := fun hu => cl215 hu p23
    let p25 := fun hu => cl349 hu p21
    let p26 := fun hu => cl277 hu a0
    let p27 := fun hu => cl608 hu p26 a2
    let p28 := of_not_ne (fun hu => cl74 p25 p27 hu)
    let p29 := fun hu => cl213 hu p28
    cl14 p0 p24 p29
  have cl613 : col 11 = 2 → col 27 ≠ 2 → col 40 ≠ 1 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl303 a0 hu
    let p1 := of_not_ne (fun hu => cl162 hu a2 p0)
    let p2 := fun hu => cl391 hu p1
    let p3 := fun hu => cl294 a0 hu
    let p4 := of_not_ne (fun hu => cl66 a3 hu p3)
    let p5 := fun hu => cl332 p4 hu
    cl110 p2 p5 a1
  have cl614 : col 11 ≠ 2 → col 18 ≠ 0 → col 32 = 1 → col 17 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl278 hu a2
    let p1 := fun hu => cl594 hu a4
    let p2 := of_not_ne (fun hu => cl509 a4 p1 a0 a2 hu)
    let p3 := fun hu => cl221 p2 hu
    let p4 := of_not_ne (fun hu => cl74 a1 p3 hu)
    let p5 := fun hu => cl273 hu p4
    let p6 := of_not_ne (fun hu => cl38 hu p0 p5)
    let p7 := fun hu => cl341 a3 hu
    let p8 := fun hu => cl347 a3 hu
    let p9 := of_not_ne (fun hu => cl2 hu p1 a4)
    let p10 := fun hu => cl184 p9 hu
    let p11 := fun hu => cl445 hu p10 a2 a0 a4
    let p12 := of_not_ne (fun hu => cl158 hu p8 p11)
    let p13 := fun hu => cl310 hu p12
    let p14 := fun hu => cl308 hu a2
    let p15 := of_not_ne (fun hu => cl50 p13 p14 hu)
    let p16 := fun hu => cl306 p15 hu
    let p17 := of_not_ne (fun hu => cl126 hu p7 p16)
    cl274 p6 p17
  have cl615 : col 43 = 0 → col 32 = 1 → col 17 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl236 hu a1
    let p1 := fun hu => cl349 hu a0
    let p2 := of_not_ne (fun hu => cl614 hu p1 a1 a2 a3)
    let p3 := fun hu => cl419 a1 hu
    let p4 := fun hu => cl594 hu a3
    let p5 := of_not_ne (fun hu => cl2 hu p4 a3)
    let p6 := fun hu => cl178 p5 hu
    let p7 := of_not_ne (fun hu => cl613 p2 hu p3 p6)
    let p8 := fun hu => cl234 hu p7
    let p9 := of_not_ne (fun hu => cl22 hu p0 p8)
    let p10 := fun hu => cl238 p9 hu
    let p11 := fun hu => cl268 hu a0
    let p12 := fun hu => cl261 hu p7
    let p13 := of_not_ne (fun hu => cl34 p11 hu p12)
    let p14 := fun hu => cl266 p13 hu
    let p15 := fun hu => cl436 hu
    let p16 := fun hu => cl368 hu a1
    let p17 := of_not_ne (fun hu => cl86 p15 p16 hu)
    let p18 := fun hu => cl372 p17 hu
    cl134 p10 p14 p18
  have cl616 : col 27 = 2 → col 8 ≠ 1 → col 33 ≠ 2 → col 40 ≠ 1 → col 38 ≠ 1 → col 26 ≠ 1 → col 12 ≠ 1 → col 9 ≠ 1 → col 3 ≠ 1 → col 25 ≠ 1 → col 39 ≠ 1 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl393 a0 hu
    let p1 := of_not_ne (fun hu => cl162 hu a3 p0)
    let p2 := fun hu => cl301 hu p1
    let p3 := fun hu => cl333 hu a0
    let p4 := of_not_ne (fun hu => cl66 a11 hu p3)
    let p5 := fun hu => cl293 hu p4
    let p6 := of_not_ne (fun hu => cl46 p2 p5 hu)
    let p7 := fun hu => cl300 p6 hu
    let p8 := of_not_ne (fun hu => cl106 hu a5 p7)
    let p9 := fun hu => cl382 hu p8
    let p10 := of_not_ne (fun hu => cl102 p9 a9 hu)
    let p11 := fun hu => cl387 p10 hu
    let p12 := of_not_ne (fun hu => cl154 hu a4 p11)
    let p13 := fun hu => cl261 hu a0
    let p14 := of_not_ne (fun hu => cl34 hu a1 p13)
    let p15 := fun hu => cl262 p14 hu
    let p16 := fun hu => cl335 p4 hu
    let p17 := of_not_ne (fun hu => cl114 p15 p16 hu)
    let p18 := fun hu => cl396 p17 hu
    let p19 := of_not_ne (fun hu => cl548 p14 p18 a2 a7 a8 hu)
    let p20 := fun hu => cl304 hu p19
    let p21 := of_not_ne (fun hu => cl50 p20 a6 hu)
    let p22 := fun hu => cl312 p21 hu
    let p23 := of_not_ne (fun hu => cl158 hu a10 p22)
    cl427 p12 p23
  have cl617 : col 1 = 1 → col 17 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl594 hu a2
    let p1 := of_not_ne (fun hu => cl2 hu p0 a2)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl191 a0 hu
    let p4 := fun hu => cl612 hu p3 a1 a2
    let p5 := fun hu => cl607 hu a2
    let p6 := of_not_ne (fun hu => cl130 p4 hu p5)
    let p7 := fun hu => cl615 hu p6 a1 a2
    let p8 := fun hu => cl9 a0 hu
    let p9 := fun hu => cl518 p8 hu
    let p10 := of_not_ne (fun hu => cl174 p7 hu p9)
    let p11 := fun hu => cl407 hu p10
    let p12 := fun hu => cl269 hu p10
    let p13 := fun hu => cl436 hu
    let p14 := fun hu => cl368 hu p6
    let p15 := of_not_ne (fun hu => cl86 p13 p14 hu)
    let p16 := fun hu => cl372 p15 hu
    let p17 := fun hu => cl419 p6 hu
    let p18 := fun hu => cl416 p6 hu
    let p19 := fun hu => cl389 hu p6
    let p20 := fun hu => cl308 hu p6
    let p21 := fun hu => cl278 hu p6
    let p22 := fun hu => cl218 hu p6
    let p23 := fun hu => cl194 a0 hu
    let p24 := fun hu => cl200 a0 hu
    let p25 := fun hu => cl616 hu p12 p16 p17 p18 p19 p20 p21 p22 p23 p24 p2
    let p26 := fun hu => cl613 hu p25 p17 p2
    let p27 := of_not_ne (fun hu => cl614 p26 hu p6 a1 a2)
    let p28 := fun hu => cl211 hu p27
    let p29 := of_not_ne (fun hu => cl14 p28 p22 hu)
    let p30 := fun hu => cl216 p29 hu
    let p31 := of_not_ne (fun hu => cl122 hu p11 p30)
    let p32 := fun hu => cl394 hu p31
    let p33 := fun hu => cl564 hu a2
    let p34 := fun hu => cl373 hu p31
    let p35 := fun hu => cl377 hu p6
    let p36 := of_not_ne (fun hu => cl90 p34 p35 hu)
    let p37 := fun hu => cl381 p36 hu
    let p38 := of_not_ne (fun hu => cl166 p33 hu p37)
    let p39 := fun hu => cl398 hu p38
    let p40 := of_not_ne (fun hu => cl114 p32 p39 hu)
    let p41 := fun hu => cl336 hu p40
    let p42 := of_not_ne (fun hu => cl66 p2 hu p41)
    let p43 := of_not_ne (fun hu => cl609 p10 p30 p39 hu p2)
    let p44 := fun hu => cl232 p43 hu
    let p45 := of_not_ne (fun hu => cl110 p44 hu p25)
    cl332 p42 p45
  have cl618 : col 32 = 1 → col 12 ≠ 0 → col 17 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl419 a0 hu
    let p1 := fun hu => cl615 hu a0 a2 a3
    let p2 := fun hu => cl510 a0 hu
    let p3 := of_not_ne (fun hu => cl174 p1 hu p2)
    let p4 := fun hu => cl350 hu p3
    let p5 := fun hu => cl341 a2 hu
    let p6 := fun hu => cl308 hu a0
    let p7 := of_not_ne (fun hu => cl50 a1 p6 hu)
    let p8 := fun hu => cl306 p7 hu
    let p9 := of_not_ne (fun hu => cl126 hu p5 p8)
    let p10 := fun hu => cl274 hu p9
    let p11 := fun hu => cl278 hu a0
    let p12 := of_not_ne (fun hu => cl38 p10 p11 hu)
    let p13 := fun hu => cl273 p12 hu
    let p14 := of_not_ne (fun hu => cl74 hu p4 p13)
    let p15 := fun hu => cl211 hu p14
    let p16 := fun hu => cl218 hu a0
    let p17 := of_not_ne (fun hu => cl14 p15 p16 hu)
    let p18 := fun hu => cl216 p17 hu
    let p19 := fun hu => cl564 hu a3
    let p20 := fun hu => cl407 hu p3
    let p21 := of_not_ne (fun hu => cl122 hu p20 p18)
    let p22 := fun hu => cl373 hu p21
    let p23 := fun hu => cl377 hu a0
    let p24 := of_not_ne (fun hu => cl90 p22 p23 hu)
    let p25 := fun hu => cl381 p24 hu
    let p26 := of_not_ne (fun hu => cl166 p19 hu p25)
    let p27 := fun hu => cl398 hu p26
    let p28 := fun hu => cl594 hu a3
    let p29 := of_not_ne (fun hu => cl2 hu p28 a3)
    let p30 := fun hu => cl178 p29 hu
    let p31 := of_not_ne (fun hu => cl609 p3 p18 p27 hu p30)
    let p32 := fun hu => cl232 p31 hu
    let p33 := fun hu => cl394 hu p21
    let p34 := of_not_ne (fun hu => cl114 p33 p27 hu)
    let p35 := fun hu => cl336 hu p34
    let p36 := of_not_ne (fun hu => cl66 p30 hu p35)
    let p37 := fun hu => cl332 p36 hu
    let p38 := of_not_ne (fun hu => cl110 p32 p37 hu)
    let p39 := fun hu => cl393 p38 hu
    let p40 := of_not_ne (fun hu => cl162 hu p0 p39)
    let p41 := fun hu => cl301 hu p40
    let p42 := fun hu => cl293 hu p36
    let p43 := of_not_ne (fun hu => cl46 p41 p42 hu)
    let p44 := fun hu => cl181 p29 hu
    let p45 := fun hu => cl269 hu p3
    let p46 := fun hu => cl436 hu
    let p47 := fun hu => cl368 hu a0
    let p48 := of_not_ne (fun hu => cl86 p46 p47 hu)
    let p49 := fun hu => cl372 p48 hu
    let p50 := fun hu => cl416 a0 hu
    let p51 := fun hu => cl389 hu a0
    let p52 := fun hu => cl347 a2 hu
    let p53 := of_not_ne (fun hu => cl616 p38 p45 p49 p0 p50 p51 p6 p11 p16 hu p52 p30)
    let p54 := fun hu => cl365 hu p53
    let p55 := of_not_ne (fun hu => cl82 p44 p54 hu)
    cl297 p43 p55
  have cl619 : col 1 = 2 → col 17 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl347 a1 hu
    let p1 := fun hu => cl201 a0 hu
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl310 hu p2
    let p4 := fun hu => cl618 hu p3 a1 a2
    let p5 := fun hu => cl607 hu a2
    let p6 := of_not_ne (fun hu => cl130 hu p4 p5)
    let p7 := of_not_ne (fun hu => cl612 p6 hu a1 a2)
    let p8 := fun hu => cl198 a0 hu
    let p9 := fun hu => cl192 a0 hu
    let p10 := of_not_ne (fun hu => cl521 p8 p9 a1 p4 hu)
    cl317 p7 p10
  have cl620 : col 32 = 0 → col 17 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl617 hu a1 a2
    let p1 := fun hu => cl619 hu a1 a2
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl415 a0 hu
    let p4 := fun hu => cl347 a1 hu
    let p5 := of_not_ne (fun hu => cl524 p2 hu p3 p4)
    let p6 := fun hu => cl388 hu a0
    let p7 := of_not_ne (fun hu => cl612 a0 hu a1 a2)
    let p8 := fun hu => cl314 p7 hu
    let p9 := of_not_ne (fun hu => cl544 p5 hu p6 p8)
    let p10 := fun hu => cl594 hu a2
    let p11 := of_not_ne (fun hu => cl2 hu p10 a2)
    let p12 := fun hu => cl181 p11 hu
    let p13 := of_not_ne (fun hu => cl82 p12 p8 hu)
    cl297 p9 p13
  have cl621 : col 17 = 1 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl617 hu a0 a1
    let p1 := fun hu => cl619 hu a0 a1
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl199 p2 hu
    let p4 := fun hu => cl347 a0 hu
    let p5 := of_not_ne (fun hu => cl158 p3 p4 hu)
    let p6 := fun hu => cl594 hu a1
    let p7 := of_not_ne (fun hu => cl2 hu p6 a1)
    let p8 := fun hu => cl184 p7 hu
    let p9 := fun hu => cl620 hu a0 a1
    let p10 := fun hu => cl607 hu a1
    let p11 := of_not_ne (fun hu => cl130 p9 hu p10)
    let p12 := of_not_ne (fun hu => cl445 p5 p8 p11 hu a1)
    let p13 := fun hu => cl419 p11 hu
    let p14 := fun hu => cl178 p7 hu
    let p15 := of_not_ne (fun hu => cl613 p12 hu p13 p14)
    let p16 := fun hu => cl615 hu p11 a0 a1
    let p17 := fun hu => cl520 hu
    let p18 := of_not_ne (fun hu => cl174 p16 hu p17)
    let p19 := fun hu => cl269 hu p18
    let p20 := fun hu => cl436 hu
    let p21 := fun hu => cl368 hu p11
    let p22 := of_not_ne (fun hu => cl86 p20 p21 hu)
    let p23 := fun hu => cl372 p22 hu
    let p24 := fun hu => cl416 p11 hu
    let p25 := fun hu => cl389 hu p11
    let p26 := fun hu => cl308 hu p11
    let p27 := fun hu => cl278 hu p11
    let p28 := fun hu => cl218 hu p11
    let p29 := of_not_ne (fun hu => cl616 p15 p19 p23 p13 p24 p25 p26 p27 p28 hu p4 p14)
    let p30 := fun hu => cl49 hu p12
    let p31 := fun hu => cl300 p12 hu
    cl454 p29 p30 p14 p31 a1
  have cl622 : col 11 = 2 → col 39 ≠ 1 → col 32 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl236 hu a2
    let p1 := fun hu => cl419 a2 hu
    let p2 := fun hu => cl594 hu a3
    let p3 := of_not_ne (fun hu => cl2 hu p2 a3)
    let p4 := fun hu => cl178 p3 hu
    let p5 := of_not_ne (fun hu => cl613 a0 hu p1 p4)
    let p6 := fun hu => cl234 hu p5
    let p7 := of_not_ne (fun hu => cl22 hu p0 p6)
    let p8 := fun hu => cl436 hu
    let p9 := fun hu => cl368 hu a2
    let p10 := of_not_ne (fun hu => cl86 p8 p9 hu)
    let p11 := fun hu => cl372 p10 hu
    let p12 := fun hu => cl416 a2 hu
    let p13 := fun hu => cl389 hu a2
    let p14 := fun hu => cl308 hu a2
    let p15 := fun hu => cl278 hu a2
    let p16 := fun hu => cl218 hu a2
    let p17 := fun hu => cl49 hu a0
    let p18 := fun hu => cl300 a0 hu
    let p19 := fun hu => cl454 hu p17 p4 p18 a3
    let p20 := of_not_ne (fun hu => cl616 p5 hu p11 p1 p12 p13 p14 p15 p16 p19 a1 p4)
    let p21 := fun hu => cl266 p20 hu
    let p22 := of_not_ne (fun hu => cl134 hu p21 p11)
    cl238 p7 p22
  have cl623 : col 39 ≠ 1 → col 32 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl594 hu a2
    let p1 := of_not_ne (fun hu => cl2 hu p0 a2)
    let p2 := fun hu => cl184 p1 hu
    let p3 := fun hu => cl622 hu a0 a1 a2
    let p4 := fun hu => cl445 hu p2 a1 p3 a2
    let p5 := of_not_ne (fun hu => cl158 hu a0 p4)
    let p6 := fun hu => cl346 hu p5
    let p7 := fun hu => cl621 hu a2
    let p8 := of_not_ne (fun hu => cl70 p6 p7 hu)
    let p9 := fun hu => cl438 hu
    let p10 := of_not_ne (fun hu => cl509 a2 p0 p3 a1 hu)
    let p11 := fun hu => cl227 p10 hu
    let p12 := of_not_ne (fun hu => cl98 p9 p11 hu)
    cl339 p8 p12
  have cl624 : col 11 ≠ 2 → col 32 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl594 hu a2
    let p1 := of_not_ne (fun hu => cl2 hu p0 a2)
    let p2 := fun hu => cl184 p1 hu
    let p3 := of_not_ne (fun hu => cl623 hu a1 a2)
    let p4 := fun hu => cl438 hu
    let p5 := fun hu => cl159 hu p3
    let p6 := of_not_ne (fun hu => cl507 p2 a2 p5 a0 a1 hu)
    let p7 := fun hu => cl227 p6 hu
    let p8 := of_not_ne (fun hu => cl98 p4 p7 hu)
    let p9 := fun hu => cl339 hu p8
    let p10 := of_not_ne (fun hu => cl591 p3 hu p2 p9 a1 a0 a2)
    let p11 := fun hu => cl289 p10 hu
    let p12 := fun hu => cl413 a1 hu
    let p13 := of_not_ne (fun hu => cl146 p11 p12 hu)
    let p14 := fun hu => cl405 hu p13
    let p15 := of_not_ne (fun hu => cl118 p2 hu p14)
    let p16 := fun hu => cl317 hu p15
    let p17 := fun hu => cl200 hu p3
    let p18 := fun hu => cl389 hu a1
    let p19 := of_not_ne (fun hu => cl448 hu p16 p17 p2 p18 a0 a2)
    let p20 := fun hu => cl280 p10 hu
    let p21 := of_not_ne (fun hu => cl54 p20 p16 hu)
    cl192 p19 p21
  have cl625 : col 32 = 1 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl236 hu a0
    let p2 := of_not_ne (fun hu => cl624 hu a0 a1)
    let p3 := fun hu => cl419 a0 hu
    let p4 := fun hu => cl594 hu a1
    let p5 := of_not_ne (fun hu => cl2 hu p4 a1)
    let p6 := fun hu => cl178 p5 hu
    let p7 := of_not_ne (fun hu => cl613 p2 hu p3 p6)
    let p8 := fun hu => cl234 hu p7
    let p9 := of_not_ne (fun hu => cl22 hu p1 p8)
    let p10 := fun hu => cl238 p9 hu
    let p11 := fun hu => cl436 hu
    let p12 := fun hu => cl368 hu a0
    let p13 := of_not_ne (fun hu => cl86 p11 p12 hu)
    let p14 := fun hu => cl372 p13 hu
    let p15 := of_not_ne (fun hu => cl134 p10 hu p14)
    let p16 := fun hu => cl266 hu p15
    let p17 := fun hu => cl261 hu p7
    let p18 := of_not_ne (fun hu => cl34 hu p16 p17)
    let p19 := fun hu => cl262 p18 hu
    let p20 := fun hu => cl294 p2 hu
    let p21 := of_not_ne (fun hu => cl66 p6 hu p20)
    let p22 := fun hu => cl335 p21 hu
    let p23 := of_not_ne (fun hu => cl114 p19 p22 hu)
    let p24 := fun hu => cl396 p23 hu
    let p25 := fun hu => cl278 hu a0
    let p26 := fun hu => cl218 hu a0
    let p27 := of_not_ne (fun hu => cl548 p18 p24 p14 p25 p26 hu)
    let p28 := fun hu => cl229 hu p27
    let p29 := fun hu => cl435 hu
    let p30 := fun hu => cl353 hu p15
    let p31 := of_not_ne (fun hu => cl78 p29 p30 hu)
    let p32 := fun hu => cl225 hu p31
    let p33 := of_not_ne (fun hu => cl18 p28 hu p32)
    let p34 := fun hu => cl227 p33 hu
    let p35 := of_not_ne (fun hu => cl623 hu a0 a1)
    let p36 := fun hu => cl127 p27 hu
    let p37 := fun hu => cl304 hu p27
    let p38 := of_not_ne (fun hu => cl570 p35 hu p36 p37)
    let p39 := fun hu => cl339 p38 hu
    cl98 p0 p34 p39
  have cl626 : col 4 = 1 → col 39 = 1 → col 12 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl230 a0 hu
    let p1 := of_not_ne (fun hu => cl570 a1 hu p0 a2)
    let p2 := fun hu => cl438 hu
    let p3 := fun hu => cl227 a0 hu
    let p4 := of_not_ne (fun hu => cl98 p2 p3 hu)
    cl339 p1 p4
  have cl629 : col 15 ≠ 1 → col 14 ≠ 1 → col 10 ≠ 0 → col 35 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl449 hu a2 a3 a0
    let p1 := of_not_ne (fun hu => cl62 a4 a0 hu)
    let p2 := fun hu => cl321 hu p1
    cl58 p0 a1 p2
  have cl631 : col 30 ≠ 1 → col 39 = 1 → col 32 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl217 hu a2
    let p1 := fun hu => cl277 hu a2
    let p2 := fun hu => cl567 hu a0 p1 p0
    let p3 := fun hu => cl307 hu a2
    let p4 := fun hu => cl311 hu a1
    let p5 := of_not_ne (fun hu => cl50 p3 p4 hu)
    let p6 := fun hu => cl306 p5 hu
    let p7 := of_not_ne (fun hu => cl126 hu p2 p6)
    let p8 := fun hu => cl229 hu p7
    let p9 := fun hu => cl626 hu a1 p3
    let p10 := of_not_ne (fun hu => cl18 p8 p9 hu)
    let p11 := of_not_ne (fun hu => cl602 p10 hu)
    let p12 := fun hu => cl212 hu p11
    let p13 := of_not_ne (fun hu => cl14 p0 p12 hu)
    let p14 := fun hu => cl222 p10 hu
    let p15 := fun hu => cl555 hu p14 p9
    let p16 := fun hu => cl506 a2 hu
    let p17 := of_not_ne (fun hu => cl174 hu p15 p16)
    let p18 := fun hu => cl406 hu p17
    let p19 := of_not_ne (fun hu => cl122 p18 a0 hu)
    cl216 p13 p19
  have cl632 : col 35 ≠ 2 → col 35 ≠ 1 → col 15 ≠ 1 → col 10 ≠ 0 → col 4 ≠ 1 → col 31 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl629 a2 hu a3 a0 a6)
    let p1 := fun hu => cl438 hu
    let p2 := of_not_ne (fun hu => cl142 hu a1 a0)
    let p3 := fun hu => cl343 hu p2
    let p4 := fun hu => cl446 hu a5 p3 a4
    let p5 := of_not_ne (fun hu => cl98 p1 hu p4)
    cl323 p0 p5
  have cl633 : col 10 ≠ 0 → col 39 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl200 hu a1
    let p1 := fun hu => cl625 hu a2
    let p2 := fun hu => cl607 hu a2
    let p3 := of_not_ne (fun hu => cl130 hu p1 p2)
    let p4 := fun hu => cl412 p3 hu
    let p5 := fun hu => cl594 hu a2
    let p6 := of_not_ne (fun hu => cl2 hu p5 a2)
    let p7 := fun hu => cl184 p6 hu
    let p8 := fun hu => cl409 p3 hu
    let p9 := fun hu => cl564 hu a2
    let p10 := fun hu => cl376 hu p3
    let p11 := of_not_ne (fun hu => cl631 hu a1 p3)
    let p12 := fun hu => cl374 hu p11
    let p13 := of_not_ne (fun hu => cl90 p10 p12 hu)
    let p14 := fun hu => cl381 p13 hu
    let p15 := of_not_ne (fun hu => cl166 p9 hu p14)
    let p16 := fun hu => cl422 hu p15
    let p17 := of_not_ne (fun hu => cl138 p8 p16 hu)
    let p18 := fun hu => cl402 hu p17
    let p19 := of_not_ne (fun hu => cl118 p7 hu p18)
    let p20 := fun hu => cl404 p19 hu
    let p21 := of_not_ne (fun hu => cl146 p4 p20 hu)
    let p22 := fun hu => cl291 hu p21
    let p23 := of_not_ne (fun hu => cl42 a0 hu p22)
    let p24 := fun hu => cl287 p23 hu
    let p25 := fun hu => cl284 p23 hu
    let p26 := fun hu => cl307 hu p3
    let p27 := fun hu => cl626 hu a1 p26
    let p28 := fun hu => cl311 hu a1
    let p29 := of_not_ne (fun hu => cl50 p26 p28 hu)
    let p30 := fun hu => cl306 p29 hu
    let p31 := fun hu => cl328 hu p3
    let p32 := of_not_ne (fun hu => cl632 hu p24 p25 a0 p27 p30 p31)
    let p33 := fun hu => cl198 hu p32
    let p34 := of_not_ne (fun hu => cl6 hu p0 p33)
    let p35 := fun hu => cl181 p6 hu
    let p36 := fun hu => cl317 hu p19
    let p37 := fun hu => cl442 hu p35 p36 p33
    let p38 := fun hu => cl415 p3 hu
    let p39 := fun hu => cl428 hu a1
    let p40 := of_not_ne (fun hu => cl154 p38 p39 hu)
    let p41 := fun hu => cl387 hu p40
    let p42 := of_not_ne (fun hu => cl102 hu p37 p41)
    cl193 p34 p42
  have cl634 : col 39 = 1 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl200 hu a0
    let p1 := of_not_ne (fun hu => cl633 hu a0 a1)
    let p2 := fun hu => cl280 p1 hu
    let p3 := fun hu => cl594 hu a1
    let p4 := of_not_ne (fun hu => cl2 hu p3 a1)
    let p5 := fun hu => cl184 p4 hu
    let p6 := fun hu => cl625 hu a1
    let p7 := fun hu => cl607 hu a1
    let p8 := of_not_ne (fun hu => cl130 hu p6 p7)
    let p9 := fun hu => cl409 p8 hu
    let p10 := fun hu => cl564 hu a1
    let p11 := fun hu => cl376 hu p8
    let p12 := of_not_ne (fun hu => cl631 hu a0 p8)
    let p13 := fun hu => cl374 hu p12
    let p14 := of_not_ne (fun hu => cl90 p11 p13 hu)
    let p15 := fun hu => cl381 p14 hu
    let p16 := of_not_ne (fun hu => cl166 p10 hu p15)
    let p17 := fun hu => cl422 hu p16
    let p18 := of_not_ne (fun hu => cl138 p9 p17 hu)
    let p19 := fun hu => cl402 hu p18
    let p20 := of_not_ne (fun hu => cl118 p5 hu p19)
    let p21 := fun hu => cl317 hu p20
    let p22 := of_not_ne (fun hu => cl54 p2 p21 hu)
    let p23 := fun hu => cl192 hu p22
    let p24 := of_not_ne (fun hu => cl6 hu p0 p23)
    let p25 := fun hu => cl181 p4 hu
    let p26 := fun hu => cl442 hu p25 p21 p23
    let p27 := fun hu => cl415 p8 hu
    let p28 := fun hu => cl428 hu a0
    let p29 := of_not_ne (fun hu => cl154 p27 p28 hu)
    let p30 := fun hu => cl387 hu p29
    let p31 := of_not_ne (fun hu => cl102 hu p26 p30)
    cl193 p24 p31
  have cl635 : col 1 = 0 → col 10 = 0 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl625 hu a2
    let p1 := fun hu => cl607 hu a2
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl217 hu p2
    let p4 := fun hu => cl376 hu p2
    let p5 := fun hu => cl564 hu a2
    let p6 := fun hu => cl409 p2 hu
    let p7 := fun hu => cl594 hu a2
    let p8 := of_not_ne (fun hu => cl2 hu p7 a2)
    let p9 := fun hu => cl184 p8 hu
    let p10 := fun hu => cl190 a0 hu
    let p11 := fun hu => cl181 p8 hu
    let p12 := fun hu => cl415 p2 hu
    let p13 := fun hu => cl634 hu a2
    let p14 := of_not_ne (fun hu => cl524 a0 hu p12 p13)
    let p15 := fun hu => cl366 hu p14
    let p16 := of_not_ne (fun hu => cl82 p11 hu p15)
    let p17 := fun hu => cl314 hu p16
    let p18 := of_not_ne (fun hu => cl54 p10 p17 hu)
    let p19 := fun hu => cl318 p18 hu
    let p20 := of_not_ne (fun hu => cl118 p9 hu p19)
    let p21 := fun hu => cl401 p20 hu
    let p22 := of_not_ne (fun hu => cl138 p6 p21 hu)
    let p23 := fun hu => cl423 p22 hu
    let p24 := of_not_ne (fun hu => cl166 p5 hu p23)
    let p25 := fun hu => cl380 hu p24
    let p26 := of_not_ne (fun hu => cl90 p4 p25 hu)
    let p27 := fun hu => cl375 p26 hu
    let p28 := fun hu => cl398 hu p24
    let p29 := fun hu => cl235 hu p2
    let p30 := fun hu => cl178 p8 hu
    let p31 := fun hu => cl609 hu p27 p28 p29 p30
    let p32 := fun hu => cl8 a0 hu
    let p33 := fun hu => cl518 p32 hu
    let p34 := of_not_ne (fun hu => cl174 hu p31 p33)
    let p35 := fun hu => cl406 hu p34
    let p36 := of_not_ne (fun hu => cl122 p35 hu p27)
    let p37 := fun hu => cl215 hu p36
    let p38 := fun hu => cl349 hu p34
    let p39 := fun hu => cl277 hu p2
    let p40 := fun hu => cl621 hu a2
    let p41 := fun hu => cl199 a0 hu
    let p42 := of_not_ne (fun hu => cl158 p41 p13 hu)
    let p43 := fun hu => cl348 hu p42
    let p44 := of_not_ne (fun hu => cl70 hu p40 p43)
    let p45 := fun hu => cl340 p44 hu
    let p46 := fun hu => cl307 hu p2
    let p47 := fun hu => cl312 hu p42
    let p48 := of_not_ne (fun hu => cl50 p46 hu p47)
    let p49 := fun hu => cl305 p48 hu
    let p50 := of_not_ne (fun hu => cl126 p45 p49 hu)
    let p51 := fun hu => cl276 hu p50
    let p52 := of_not_ne (fun hu => cl38 p39 hu p51)
    let p53 := fun hu => cl272 p52 hu
    let p54 := of_not_ne (fun hu => cl74 p38 p53 hu)
    let p55 := fun hu => cl213 hu p54
    cl14 p3 p37 p55
  have cl636 : col 1 = 1 → col 10 = 0 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl625 hu a2
    let p1 := fun hu => cl607 hu a2
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl217 hu p2
    let p4 := fun hu => cl376 hu p2
    let p5 := fun hu => cl564 hu a2
    let p6 := fun hu => cl409 p2 hu
    let p7 := fun hu => cl594 hu a2
    let p8 := of_not_ne (fun hu => cl2 hu p7 a2)
    let p9 := fun hu => cl184 p8 hu
    let p10 := fun hu => cl280 a1 hu
    let p11 := fun hu => cl191 a0 hu
    let p12 := of_not_ne (fun hu => cl54 p10 p11 hu)
    let p13 := fun hu => cl318 p12 hu
    let p14 := of_not_ne (fun hu => cl118 p9 hu p13)
    let p15 := fun hu => cl401 p14 hu
    let p16 := of_not_ne (fun hu => cl138 p6 p15 hu)
    let p17 := fun hu => cl423 p16 hu
    let p18 := of_not_ne (fun hu => cl166 p5 hu p17)
    let p19 := fun hu => cl380 hu p18
    let p20 := of_not_ne (fun hu => cl90 p4 p19 hu)
    let p21 := fun hu => cl375 p20 hu
    let p22 := fun hu => cl398 hu p18
    let p23 := fun hu => cl235 hu p2
    let p24 := fun hu => cl178 p8 hu
    let p25 := fun hu => cl609 hu p21 p22 p23 p24
    let p26 := fun hu => cl9 a0 hu
    let p27 := fun hu => cl518 p26 hu
    let p28 := of_not_ne (fun hu => cl174 hu p25 p27)
    let p29 := fun hu => cl406 hu p28
    let p30 := of_not_ne (fun hu => cl122 p29 hu p21)
    let p31 := fun hu => cl215 hu p30
    let p32 := fun hu => cl349 hu p28
    let p33 := fun hu => cl277 hu p2
    let p34 := fun hu => cl621 hu a2
    let p35 := fun hu => cl286 a1 hu
    let p36 := fun hu => cl197 a0 hu
    let p37 := of_not_ne (fun hu => cl142 p35 p36 hu)
    let p38 := fun hu => cl345 hu p37
    let p39 := of_not_ne (fun hu => cl70 hu p34 p38)
    let p40 := fun hu => cl340 p39 hu
    let p41 := fun hu => cl307 hu p2
    let p42 := fun hu => cl346 p39 hu
    let p43 := fun hu => cl200 a0 hu
    let p44 := of_not_ne (fun hu => cl158 p42 p43 hu)
    let p45 := fun hu => cl312 hu p44
    let p46 := of_not_ne (fun hu => cl50 p41 hu p45)
    let p47 := fun hu => cl305 p46 hu
    let p48 := of_not_ne (fun hu => cl126 p40 p47 hu)
    let p49 := fun hu => cl276 hu p48
    let p50 := of_not_ne (fun hu => cl38 p33 hu p49)
    let p51 := fun hu => cl272 p50 hu
    let p52 := of_not_ne (fun hu => cl74 p32 p51 hu)
    let p53 := fun hu => cl213 hu p52
    cl14 p3 p31 p53
  have cl637 : col 10 = 0 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl625 hu a1
    let p1 := fun hu => cl607 hu a1
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl217 hu p2
    let p4 := fun hu => cl376 hu p2
    let p5 := fun hu => cl564 hu a1
    let p6 := fun hu => cl409 p2 hu
    let p7 := fun hu => cl594 hu a1
    let p8 := of_not_ne (fun hu => cl2 hu p7 a1)
    let p9 := fun hu => cl184 p8 hu
    let p10 := fun hu => cl280 a0 hu
    let p11 := fun hu => cl635 hu a0 a1
    let p12 := fun hu => cl636 hu a0 a1
    let p13 := of_not_ne (fun hu => cl6 p11 p12 hu)
    let p14 := fun hu => cl192 p13 hu
    let p15 := of_not_ne (fun hu => cl54 p10 hu p14)
    let p16 := fun hu => cl317 p15 hu
    let p17 := of_not_ne (fun hu => cl118 p9 p16 hu)
    let p18 := fun hu => cl402 p17 hu
    let p19 := of_not_ne (fun hu => cl138 p6 hu p18)
    let p20 := fun hu => cl422 p19 hu
    let p21 := of_not_ne (fun hu => cl166 p5 p20 hu)
    let p22 := fun hu => cl381 hu p21
    let p23 := of_not_ne (fun hu => cl90 p4 hu p22)
    let p24 := fun hu => cl374 p23 hu
    let p25 := fun hu => cl277 hu p2
    let p26 := fun hu => cl567 hu p24 p25 p3
    let p27 := fun hu => cl634 hu a1
    let p28 := fun hu => cl201 p13 hu
    let p29 := of_not_ne (fun hu => cl158 hu p27 p28)
    let p30 := fun hu => cl346 hu p29
    let p31 := fun hu => cl621 hu a1
    let p32 := of_not_ne (fun hu => cl70 p30 p31 hu)
    let p33 := fun hu => cl342 p32 hu
    let p34 := of_not_ne (fun hu => cl126 hu p26 p33)
    let p35 := fun hu => cl229 hu p34
    let p36 := fun hu => cl438 hu
    let p37 := fun hu => cl339 p32 hu
    let p38 := of_not_ne (fun hu => cl98 p36 hu p37)
    let p39 := fun hu => cl227 hu p38
    let p40 := of_not_ne (fun hu => cl18 p35 p39 hu)
    let p41 := of_not_ne (fun hu => cl602 p40 hu)
    let p42 := fun hu => cl212 hu p41
    let p43 := of_not_ne (fun hu => cl14 p3 p42 hu)
    let p44 := fun hu => cl222 p40 hu
    let p45 := fun hu => cl555 hu p44 p39
    let p46 := fun hu => cl520 hu
    let p47 := of_not_ne (fun hu => cl174 hu p45 p46)
    let p48 := fun hu => cl406 hu p47
    let p49 := of_not_ne (fun hu => cl122 p48 p24 hu)
    cl216 p43 p49
  have cl638 : col 1 = 2 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl625 hu a1
    let p1 := fun hu => cl607 hu a1
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl217 hu p2
    let p4 := fun hu => cl376 hu p2
    let p5 := fun hu => cl564 hu a1
    let p6 := fun hu => cl409 p2 hu
    let p7 := fun hu => cl594 hu a1
    let p8 := of_not_ne (fun hu => cl2 hu p7 a1)
    let p9 := fun hu => cl184 p8 hu
    let p10 := fun hu => cl412 p2 hu
    let p11 := fun hu => cl637 hu a1
    let p12 := fun hu => cl438 hu
    let p13 := fun hu => cl634 hu a1
    let p14 := fun hu => cl201 a0 hu
    let p15 := of_not_ne (fun hu => cl158 hu p13 p14)
    let p16 := fun hu => cl346 hu p15
    let p17 := fun hu => cl621 hu a1
    let p18 := of_not_ne (fun hu => cl70 p16 p17 hu)
    let p19 := fun hu => cl339 p18 hu
    let p20 := of_not_ne (fun hu => cl98 p12 hu p19)
    let p21 := fun hu => cl323 hu p20
    let p22 := fun hu => cl198 a0 hu
    let p23 := fun hu => cl328 hu p2
    let p24 := of_not_ne (fun hu => cl629 hu p21 p11 p22 p23)
    let p25 := fun hu => cl284 hu p24
    let p26 := of_not_ne (fun hu => cl42 p11 p25 hu)
    let p27 := fun hu => cl291 p26 hu
    let p28 := of_not_ne (fun hu => cl146 p10 hu p27)
    let p29 := fun hu => cl404 hu p28
    let p30 := of_not_ne (fun hu => cl118 p9 p29 hu)
    let p31 := fun hu => cl402 p30 hu
    let p32 := of_not_ne (fun hu => cl138 p6 hu p31)
    let p33 := fun hu => cl422 p32 hu
    let p34 := of_not_ne (fun hu => cl166 p5 p33 hu)
    let p35 := fun hu => cl381 hu p34
    let p36 := of_not_ne (fun hu => cl90 p4 hu p35)
    let p37 := fun hu => cl374 p36 hu
    let p38 := fun hu => cl277 hu p2
    let p39 := fun hu => cl567 hu p37 p38 p3
    let p40 := fun hu => cl342 p18 hu
    let p41 := of_not_ne (fun hu => cl126 hu p39 p40)
    let p42 := fun hu => cl229 hu p41
    let p43 := fun hu => cl227 hu p20
    let p44 := of_not_ne (fun hu => cl18 p42 p43 hu)
    let p45 := of_not_ne (fun hu => cl602 p44 hu)
    let p46 := fun hu => cl212 hu p45
    let p47 := of_not_ne (fun hu => cl14 p3 p46 hu)
    let p48 := fun hu => cl222 p44 hu
    let p49 := fun hu => cl555 hu p48 p43
    let p50 := fun hu => cl520 hu
    let p51 := of_not_ne (fun hu => cl174 hu p49 p50)
    let p52 := fun hu => cl406 hu p51
    let p53 := of_not_ne (fun hu => cl122 p52 p37 hu)
    cl216 p47 p53
  have cl639 : col 31 = 0 → col 30 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl625 hu a2
    let p1 := fun hu => cl607 hu a2
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl217 hu p2
    let p4 := fun hu => cl229 hu a0
    let p5 := fun hu => cl438 hu
    let p6 := fun hu => cl340 hu a0
    let p7 := fun hu => cl621 hu a2
    let p8 := of_not_ne (fun hu => cl70 p6 p7 hu)
    let p9 := fun hu => cl339 p8 hu
    let p10 := of_not_ne (fun hu => cl98 p5 hu p9)
    let p11 := fun hu => cl227 hu p10
    let p12 := of_not_ne (fun hu => cl18 p4 p11 hu)
    let p13 := of_not_ne (fun hu => cl602 p12 hu)
    let p14 := fun hu => cl212 hu p13
    let p15 := of_not_ne (fun hu => cl14 p3 p14 hu)
    let p16 := fun hu => cl222 p12 hu
    let p17 := fun hu => cl555 hu p16 p11
    let p18 := fun hu => cl520 hu
    let p19 := of_not_ne (fun hu => cl174 hu p17 p18)
    let p20 := fun hu => cl406 hu p19
    let p21 := of_not_ne (fun hu => cl122 p20 a1 hu)
    cl216 p15 p21
  have cl640 : col 36 ≠ 2 → col 30 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl625 hu a2
    let p1 := fun hu => cl607 hu a2
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl328 hu p2
    let p4 := fun hu => cl637 hu a2
    let p5 := fun hu => cl412 p2 hu
    let p6 := of_not_ne (fun hu => cl146 p5 hu a0)
    let p7 := fun hu => cl290 hu p6
    let p8 := of_not_ne (fun hu => cl42 p4 p7 hu)
    let p9 := fun hu => cl285 p8 hu
    let p10 := of_not_ne (fun hu => cl62 p3 hu p9)
    let p11 := fun hu => cl320 hu p10
    let p12 := fun hu => cl415 p2 hu
    let p13 := fun hu => cl621 hu a2
    let p14 := fun hu => cl639 hu a1 a2
    let p15 := fun hu => cl277 hu p2
    let p16 := fun hu => cl217 hu p2
    let p17 := fun hu => cl567 hu a1 p15 p16
    let p18 := of_not_ne (fun hu => cl126 p14 p17 hu)
    let p19 := fun hu => cl306 hu p18
    let p20 := fun hu => cl453 hu p13 p14 p19
    let p21 := fun hu => cl634 hu a2
    let p22 := of_not_ne (fun hu => cl158 p20 p21 hu)
    let p23 := fun hu => cl429 hu p22
    let p24 := of_not_ne (fun hu => cl154 p12 hu p23)
    let p25 := fun hu => cl386 hu p24
    let p26 := fun hu => cl594 hu a2
    let p27 := of_not_ne (fun hu => cl2 hu p26 a2)
    let p28 := fun hu => cl181 p27 hu
    let p29 := fun hu => cl468 hu p11 p25 a0 p9 p28 a2
    let p30 := fun hu => cl342 hu p18
    let p31 := of_not_ne (fun hu => cl70 hu p13 p30)
    let p32 := fun hu => cl343 p31 hu
    let p33 := fun hu => cl288 p8 hu
    let p34 := of_not_ne (fun hu => cl142 p32 hu p33)
    let p35 := fun hu => cl197 hu p34
    let p36 := fun hu => cl638 hu a2
    cl6 p29 p35 p36
  have cl641 : col 30 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl625 hu a1
    let p1 := fun hu => cl607 hu a1
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl376 hu p2
    let p4 := fun hu => cl564 hu a1
    let p5 := fun hu => cl409 p2 hu
    let p6 := fun hu => cl594 hu a1
    let p7 := of_not_ne (fun hu => cl2 hu p6 a1)
    let p8 := fun hu => cl184 p7 hu
    let p9 := of_not_ne (fun hu => cl640 hu a0 a1)
    let p10 := fun hu => cl405 hu p9
    let p11 := of_not_ne (fun hu => cl118 p8 hu p10)
    let p12 := fun hu => cl401 p11 hu
    let p13 := of_not_ne (fun hu => cl138 p5 p12 hu)
    let p14 := fun hu => cl423 p13 hu
    let p15 := of_not_ne (fun hu => cl166 p4 hu p14)
    let p16 := fun hu => cl380 hu p15
    let p17 := of_not_ne (fun hu => cl90 p3 p16 hu)
    let p18 := fun hu => cl375 p17 hu
    let p19 := of_not_ne (fun hu => cl122 hu a0 p18)
    let p20 := fun hu => cl398 hu p15
    let p21 := fun hu => cl235 hu p2
    let p22 := fun hu => cl178 p7 hu
    let p23 := fun hu => cl609 hu p18 p20 p21 p22
    let p24 := fun hu => cl520 hu
    let p25 := of_not_ne (fun hu => cl174 hu p23 p24)
    cl406 p19 p25
  have cl642 : col 0 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl625 hu a0
    let p1 := fun hu => cl607 hu a0
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl307 hu p2
    let p4 := fun hu => cl637 hu a0
    let p5 := fun hu => cl412 p2 hu
    let p6 := fun hu => cl594 hu a0
    let p7 := of_not_ne (fun hu => cl2 hu p6 a0)
    let p8 := fun hu => cl184 p7 hu
    let p9 := fun hu => cl409 p2 hu
    let p10 := fun hu => cl564 hu a0
    let p11 := fun hu => cl376 hu p2
    let p12 := of_not_ne (fun hu => cl641 hu a0)
    let p13 := fun hu => cl374 hu p12
    let p14 := of_not_ne (fun hu => cl90 p11 p13 hu)
    let p15 := fun hu => cl381 p14 hu
    let p16 := of_not_ne (fun hu => cl166 p10 hu p15)
    let p17 := fun hu => cl422 hu p16
    let p18 := of_not_ne (fun hu => cl138 p9 p17 hu)
    let p19 := fun hu => cl402 hu p18
    let p20 := of_not_ne (fun hu => cl118 p8 hu p19)
    let p21 := fun hu => cl404 p20 hu
    let p22 := of_not_ne (fun hu => cl146 p5 p21 hu)
    let p23 := fun hu => cl291 hu p22
    let p24 := of_not_ne (fun hu => cl42 p4 hu p23)
    let p25 := fun hu => cl287 p24 hu
    let p26 := fun hu => cl284 p24 hu
    let p27 := fun hu => cl407 p12 hu
    let p28 := fun hu => cl520 hu
    let p29 := of_not_ne (fun hu => cl174 hu p27 p28)
    let p30 := fun hu => cl349 hu p29
    let p31 := fun hu => cl217 hu p2
    let p32 := fun hu => cl215 hu p12
    let p33 := of_not_ne (fun hu => cl14 p31 p32 hu)
    let p34 := fun hu => cl213 p33 hu
    let p35 := of_not_ne (fun hu => cl74 p30 hu p34)
    let p36 := fun hu => cl221 hu p35
    let p37 := fun hu => cl277 hu p2
    let p38 := fun hu => cl272 hu p35
    let p39 := of_not_ne (fun hu => cl38 p37 p38 hu)
    let p40 := fun hu => cl276 p39 hu
    let p41 := fun hu => cl328 hu p2
    let p42 := of_not_ne (fun hu => cl632 hu p25 p26 p4 p36 p40 p41)
    let p43 := fun hu => cl345 hu p42
    let p44 := fun hu => cl471 hu p43 p36
    let p45 := of_not_ne (fun hu => cl126 p44 hu p40)
    let p46 := fun hu => cl305 hu p45
    let p47 := of_not_ne (fun hu => cl50 p3 p46 hu)
    let p48 := fun hu => cl621 hu a0
    let p49 := of_not_ne (fun hu => cl70 hu p48 p43)
    let p50 := fun hu => cl346 p49 hu
    let p51 := fun hu => cl634 hu a0
    let p52 := of_not_ne (fun hu => cl158 p50 p51 hu)
    cl312 p47 p52
  have cl643 : col 0 = 0 → False := fun a0 =>
    let p0 := fun hu => cl4 a0 hu
    cl642 p0
  have cl645 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl180 hu a0
    cl642 p0
  have cl646 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl183 hu a0
    cl642 p0
  have cl647 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl186 hu a0
    cl642 p0
  have cl648 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl189 hu a0
    cl642 p0
  have cl649 : col 32 = 0 → col 12 ≠ 2 → col 31 ≠ 0 → col 30 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl277 hu a0
    let p1 := fun hu => cl407 a3 hu
    let p2 := fun hu => cl506 a0 hu
    let p3 := of_not_ne (fun hu => cl174 hu p1 p2)
    let p4 := fun hu => cl349 hu p3
    let p5 := fun hu => cl217 hu a0
    let p6 := fun hu => cl215 hu a3
    let p7 := of_not_ne (fun hu => cl14 p5 p6 hu)
    let p8 := fun hu => cl213 p7 hu
    let p9 := of_not_ne (fun hu => cl74 p4 hu p8)
    let p10 := fun hu => cl272 hu p9
    let p11 := fun hu => cl307 hu a0
    let p12 := of_not_ne (fun hu => cl50 p11 hu a1)
    let p13 := fun hu => cl305 p12 hu
    let p14 := of_not_ne (fun hu => cl126 a2 p13 hu)
    let p15 := fun hu => cl276 hu p14
    cl38 p0 p10 p15
  have cl652 : col 14 = 2 → col 15 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl321 a0 hu
    let p1 := of_not_ne (fun hu => cl62 hu a1 p0)
    let p2 := fun hu => cl328 p1 hu
    let p3 := fun hu => cl434 hu
    let p4 := fun hu => cl207 hu a0
    let p5 := of_not_ne (fun hu => cl10 p3 hu p4)
    let p6 := fun hu => cl209 p5 hu
    cl130 p2 p6 a2
  have cl653 : col 31 ≠ 2 → col 17 ≠ 0 → col 14 ≠ 2 → col 15 ≠ 1 → col 10 ≠ 0 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl126 a5 hu a0)
    let p1 := fun hu => cl341 hu p0
    let p2 := of_not_ne (fun hu => cl70 a1 p1 hu)
    let p3 := fun hu => cl345 p2 hu
    let p4 := fun hu => cl449 hu a4 p3 a3
    let p5 := fun hu => cl438 hu
    let p6 := fun hu => cl230 hu p0
    let p7 := fun hu => cl446 hu a0 a1 p6
    let p8 := of_not_ne (fun hu => cl98 p5 hu p7)
    let p9 := fun hu => cl323 hu p8
    cl58 p4 p9 a2
  have cl654 : col 39 = 0 → col 15 ≠ 1 → col 10 ≠ 0 → col 31 ≠ 0 → col 32 ≠ 2 → col 30 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl310 hu a0
    let p1 := fun hu => cl346 hu a0
    let p2 := fun hu => cl652 hu a1 a4
    let p3 := of_not_ne (fun hu => cl653 hu p1 p2 a1 a2 a3)
    let p4 := fun hu => cl306 hu p3
    let p5 := of_not_ne (fun hu => cl50 p0 hu p4)
    let p6 := fun hu => cl649 hu p4 a3 a5
    let p7 := of_not_ne (fun hu => cl130 p6 hu a4)
    cl308 p5 p7
  have cl656 : col 12 ≠ 2 → col 12 ≠ 0 → col 31 ≠ 0 → col 32 ≠ 2 → col 30 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl649 hu a0 a2 a4
    let p1 := of_not_ne (fun hu => cl50 a1 hu a0)
    let p2 := fun hu => cl308 p1 hu
    cl130 p0 p2 a3
  have cl657 : col 15 ≠ 1 → col 39 = 0 → col 39 ≠ 2 → col 31 ≠ 0 → col 32 ≠ 2 → col 13 ≠ 1 → col 30 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl199 hu a1
    let p1 := fun hu => cl652 hu a0 a4
    let p2 := fun hu => cl310 hu a1
    let p3 := of_not_ne (fun hu => cl656 hu p2 a3 a4 a6)
    let p4 := fun hu => cl53 hu p3
    let p5 := fun hu => cl306 p3 hu
    let p6 := of_not_ne (fun hu => cl126 a3 hu p5)
    let p7 := fun hu => cl230 hu p6
    let p8 := fun hu => cl447 hu a2 p1 p4 p7
    let p9 := of_not_ne (fun hu => cl654 a1 a0 hu a3 a4 a6)
    let p10 := fun hu => cl280 p9 hu
    let p11 := of_not_ne (fun hu => cl54 p10 a5 hu)
    let p12 := fun hu => cl192 hu p11
    cl6 p0 p8 p12
  have cl659 : col 32 = 0 → col 25 ≠ 0 → col 1 ≠ 2 → col 38 ≠ 1 → col 11 ≠ 1 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl415 a0 hu
    let p1 := of_not_ne (fun hu => cl154 p0 a3 hu)
    let p2 := fun hu => cl387 hu p1
    let p3 := fun hu => cl388 hu a0
    let p4 := fun hu => cl504 hu p2 p3 a4
    let p5 := fun hu => cl646 hu
    let p6 := of_not_ne (fun hu => cl82 p4 hu p5)
    let p7 := of_not_ne (fun hu => cl102 a1 hu p2)
    cl365 p6 p7
  have cl660 : col 1 ≠ 2 → col 39 = 1 → col 5 ≠ 0 → col 16 ≠ 0 → col 32 ≠ 2 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl200 hu a1
    let p1 := of_not_ne (fun hu => cl6 hu p0 a0)
    let p2 := fun hu => cl193 p1 hu
    let p3 := fun hu => cl645 hu
    let p4 := of_not_ne (fun hu => cl66 a3 hu p3)
    let p5 := fun hu => cl293 hu p4
    let p6 := fun hu => cl428 hu a1
    let p7 := fun hu => cl659 hu p2 a0 p6 p5 a5
    let p8 := of_not_ne (fun hu => cl130 p7 hu a4)
    let p9 := fun hu => cl236 hu p8
    let p10 := of_not_ne (fun hu => cl22 a2 p9 hu)
    let p11 := fun hu => cl234 p10 hu
    let p12 := fun hu => cl419 p8 hu
    let p13 := fun hu => cl613 hu p11 p12 a3
    let p14 := of_not_ne (fun hu => cl46 hu p5 p13)
    let p15 := fun hu => cl295 p14 hu
    let p16 := fun hu => cl442 hu p15 a5 a0
    let p17 := of_not_ne (fun hu => cl102 p2 p16 hu)
    let p18 := fun hu => cl298 p14 hu
    let p19 := fun hu => cl389 hu p8
    let p20 := of_not_ne (fun hu => cl106 p18 p19 hu)
    cl384 p17 p20
  have cl662 : col 15 ≠ 1 → col 14 ≠ 1 → col 10 ≠ 0 → col 35 ≠ 2 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl449 hu a2 a3 a0
    let p1 := fun hu => cl652 hu a0 a4
    cl58 p0 a1 p1
  have cl663 : col 15 = 1 → col 10 ≠ 0 → col 36 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl329 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu p0 a3)
    let p2 := fun hu => cl412 p1 hu
    let p3 := fun hu => cl284 hu a0
    let p4 := of_not_ne (fun hu => cl42 a1 p3 hu)
    let p5 := fun hu => cl291 p4 hu
    cl146 p2 a2 p5
  have cl664 : col 1 = 2 → col 29 = 1 → col 17 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl317 hu a1
    let p1 := fun hu => cl192 a0 hu
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl280 hu p2
    let p4 := fun hu => cl404 a1 hu
    let p5 := fun hu => cl663 hu p3 p4 a3
    let p6 := fun hu => cl198 a0 hu
    let p7 := of_not_ne (fun hu => cl662 p5 hu p3 p6 a3)
    let p8 := fun hu => cl326 p7 hu
    let p9 := of_not_ne (fun hu => cl142 hu p8 p6)
    let p10 := fun hu => cl343 hu p9
    let p11 := fun hu => cl438 hu
    let p12 := fun hu => cl323 p7 hu
    let p13 := of_not_ne (fun hu => cl98 p11 p12 hu)
    let p14 := fun hu => cl339 hu p13
    cl70 p10 a2 p14
  have cl665 : col 31 = 0 → col 32 = 1 → col 1 = 1 → col 17 = 1 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl274 hu a0
    let p1 := fun hu => cl608 hu p0 a3
    let p2 := fun hu => cl278 hu a1
    let p3 := of_not_ne (fun hu => cl38 p0 p2 hu)
    let p4 := fun hu => cl273 p3 hu
    let p5 := of_not_ne (fun hu => cl74 hu p1 p4)
    let p6 := fun hu => cl349 p5 hu
    let p7 := fun hu => cl510 a1 hu
    let p8 := of_not_ne (fun hu => cl174 p6 hu p7)
    let p9 := fun hu => cl211 hu p5
    let p10 := fun hu => cl218 hu a1
    let p11 := of_not_ne (fun hu => cl14 p9 p10 hu)
    let p12 := fun hu => cl216 p11 hu
    let p13 := fun hu => cl200 a2 hu
    let p14 := fun hu => cl304 hu a0
    let p15 := fun hu => cl308 hu a1
    let p16 := of_not_ne (fun hu => cl50 p14 p15 hu)
    let p17 := fun hu => cl312 p16 hu
    let p18 := of_not_ne (fun hu => cl158 hu p13 p17)
    let p19 := fun hu => cl427 hu p18
    let p20 := fun hu => cl416 a1 hu
    let p21 := of_not_ne (fun hu => cl154 p19 p20 hu)
    let p22 := fun hu => cl387 hu p21
    let p23 := of_not_ne (fun hu => cl525 a2 p22 a4 hu)
    let p24 := fun hu => cl296 hu p23
    let p25 := fun hu => cl194 a2 hu
    let p26 := of_not_ne (fun hu => cl102 hu p25 p22)
    let p27 := fun hu => cl382 p26 hu
    let p28 := fun hu => cl389 hu a1
    let p29 := of_not_ne (fun hu => cl106 p27 p28 hu)
    let p30 := fun hu => cl300 hu p29
    let p31 := of_not_ne (fun hu => cl46 hu p24 p30)
    let p32 := fun hu => cl292 p31 hu
    let p33 := fun hu => cl645 hu
    let p34 := of_not_ne (fun hu => cl66 p32 hu p33)
    let p35 := fun hu => cl335 p34 hu
    let p36 := of_not_ne (fun hu => cl609 p8 p12 p35 hu p32)
    let p37 := fun hu => cl332 p34 hu
    let p38 := fun hu => cl269 hu p8
    let p39 := fun hu => cl436 hu
    let p40 := fun hu => cl368 hu a1
    let p41 := of_not_ne (fun hu => cl86 p39 p40 hu)
    let p42 := fun hu => cl372 p41 hu
    let p43 := fun hu => cl419 a1 hu
    let p44 := fun hu => cl616 hu p38 p42 p43 p20 p28 p15 p2 p10 p25 p13 p32
    let p45 := of_not_ne (fun hu => cl110 hu p37 p44)
    cl232 p36 p45
  have cl666 : col 16 ≠ 0 → col 11 ≠ 0 → col 33 ≠ 2 → col 40 ≠ 1 → col 38 ≠ 1 → col 26 ≠ 1 → col 12 ≠ 1 → col 9 ≠ 1 → col 5 ≠ 1 → col 3 ≠ 1 → col 25 ≠ 1 → col 39 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl645 hu
    let p1 := of_not_ne (fun hu => cl66 a0 hu p0)
    let p2 := fun hu => cl293 hu p1
    let p3 := of_not_ne (fun hu => cl46 a1 p2 hu)
    let p4 := of_not_ne (fun hu => cl613 p3 hu a3 a0)
    let p5 := fun hu => cl234 hu p4
    let p6 := of_not_ne (fun hu => cl22 hu a8 p5)
    let p7 := of_not_ne (fun hu => cl616 p4 hu a2 a3 a4 a5 a6 a7 a9 a10 a11 a0)
    let p8 := fun hu => cl266 p7 hu
    let p9 := of_not_ne (fun hu => cl134 hu p8 a2)
    cl238 p6 p9
  have cl667 : col 30 = 2 → col 28 ≠ 0 → col 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl375 hu a0
    let p1 := of_not_ne (fun hu => cl90 hu a2 p0)
    let p2 := fun hu => cl379 p1 hu
    let p3 := fun hu => cl396 hu a0
    let p4 := of_not_ne (fun hu => cl114 a1 hu p3)
    let p5 := fun hu => cl398 p4 hu
    let p6 := fun hu => cl648 hu
    cl166 p2 p5 p6
  have cl671 : col 20 ≠ 1 → col 35 ≠ 2 → col 11 ≠ 1 → col 4 ≠ 1 → col 39 ≠ 2 → col 12 ≠ 1 → col 38 ≠ 0 → col 26 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl646 hu
    let p1 := of_not_ne (fun hu => cl82 hu a0 p0)
    let p2 := fun hu => cl560 hu a6 a1 a3 a4 a8 a5 a0
    cl504 p1 p2 a7 a2
  have cl672 : col 1 = 2 → col 13 ≠ 1 → col 32 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl192 a0 hu
    let p1 := of_not_ne (fun hu => cl54 hu a1 p0)
    let p2 := fun hu => cl664 a0 hu a3 a2
    let p3 := fun hu => cl647 hu
    let p4 := of_not_ne (fun hu => cl118 hu p2 p3)
    cl316 p1 p4
  have cl673 : col 13 ≠ 1 → col 39 = 0 → col 35 ≠ 2 → col 30 = 1 → col 39 ≠ 2 → col 32 ≠ 2 → col 17 ≠ 1 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl199 hu a1
    let p1 := fun hu => cl672 hu a0 a5 a6
    let p2 := of_not_ne (fun hu => cl6 p0 hu p1)
    let p3 := fun hu => cl197 p2 hu
    let p4 := of_not_ne (fun hu => cl142 hu p3 a2)
    let p5 := fun hu => cl286 hu p4
    let p6 := of_not_ne (fun hu => cl657 hu a1 a4 a7 a5 a0 a3)
    let p7 := fun hu => cl284 hu p6
    let p8 := of_not_ne (fun hu => cl42 p5 p7 hu)
    let p9 := fun hu => cl282 p8 hu
    let p10 := of_not_ne (fun hu => cl54 hu a0 p9)
    let p11 := of_not_ne (fun hu => cl663 p6 p5 hu a5)
    let p12 := fun hu => cl404 hu p11
    let p13 := fun hu => cl647 hu
    let p14 := of_not_ne (fun hu => cl118 hu p12 p13)
    cl316 p10 p14
  have cl674 : col 11 = 1 → col 40 ≠ 0 → col 27 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl293 a0 hu
    let p1 := fun hu => cl645 hu
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl331 p2 hu
    let p4 := fun hu => cl302 a0 hu
    let p5 := of_not_ne (fun hu => cl162 a1 p4 hu)
    let p6 := fun hu => cl393 hu p5
    cl110 p3 a2 p6
  have cl675 : col 35 ≠ 2 → col 12 = 2 → col 11 ≠ 1 → col 32 = 0 → col 32 ≠ 2 → col 17 ≠ 1 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl306 a1 hu
    let p1 := of_not_ne (fun hu => cl126 a6 hu p0)
    let p2 := fun hu => cl230 hu p1
    let p3 := fun hu => cl312 a1 hu
    let p4 := fun hu => cl53 hu a1
    let p5 := fun hu => cl415 a3 hu
    let p6 := fun hu => cl388 hu a3
    let p7 := of_not_ne (fun hu => cl671 hu a0 a2 p2 p3 p4 p5 p6 a4)
    let p8 := fun hu => cl314 hu p7
    let p9 := fun hu => cl277 hu a3
    let p10 := fun hu => cl217 hu a3
    let p11 := of_not_ne (fun hu => cl567 p1 hu p9 p10)
    let p12 := fun hu => cl673 p8 hu a0 p11 p3 a4 a5 a6
    let p13 := of_not_ne (fun hu => cl158 p12 hu p3)
    let p14 := fun hu => cl200 hu p13
    let p15 := fun hu => cl672 hu p8 a4 a5
    let p16 := of_not_ne (fun hu => cl6 hu p14 p15)
    let p17 := fun hu => cl428 hu p13
    let p18 := of_not_ne (fun hu => cl659 a3 hu p15 p17 a2 p8)
    cl193 p16 p18
  have cl676 : col 12 = 2 → col 11 ≠ 1 → col 32 = 0 → col 32 ≠ 2 → col 17 ≠ 1 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl415 a2 hu
    let p1 := fun hu => cl312 a0 hu
    let p2 := of_not_ne (fun hu => cl675 hu a0 a1 a2 a3 a4 a5)
    let p3 := fun hu => cl327 hu p2
    let p4 := fun hu => cl53 hu a0
    let p5 := fun hu => cl306 a0 hu
    let p6 := of_not_ne (fun hu => cl126 a5 hu p5)
    let p7 := fun hu => cl230 hu p6
    let p8 := fun hu => cl447 hu p1 p3 p4 p7
    let p9 := fun hu => cl198 hu p2
    let p10 := of_not_ne (fun hu => cl6 hu p8 p9)
    let p11 := fun hu => cl199 p10 hu
    let p12 := of_not_ne (fun hu => cl158 p11 hu p1)
    let p13 := fun hu => cl428 hu p12
    let p14 := of_not_ne (fun hu => cl154 p0 p13 hu)
    let p15 := fun hu => cl387 hu p14
    let p16 := fun hu => cl388 hu a2
    let p17 := fun hu => cl504 hu p15 p16 a1
    let p18 := fun hu => cl193 p10 hu
    let p19 := of_not_ne (fun hu => cl659 a2 p18 p9 p13 a1 hu)
    let p20 := fun hu => cl314 p19 hu
    let p21 := fun hu => cl646 hu
    cl82 p17 p20 p21
  have cl677 : col 32 ≠ 2 → col 8 = 1 → col 17 ≠ 1 → col 31 ≠ 0 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl130 hu a4 a0)
    let p1 := fun hu => cl376 hu p0
    let p2 := fun hu => cl269 a1 hu
    let p3 := fun hu => cl506 p0 hu
    let p4 := of_not_ne (fun hu => cl174 hu p2 p3)
    let p5 := fun hu => cl406 hu p4
    let p6 := fun hu => cl418 p0 hu
    let p7 := fun hu => cl260 a1 hu
    let p8 := fun hu => cl674 hu p6 p7
    let p9 := fun hu => cl676 hu p8 p0 a0 a2 a3
    let p10 := fun hu => cl649 p0 p9 a3 hu
    let p11 := of_not_ne (fun hu => cl122 p5 p10 hu)
    let p12 := fun hu => cl375 hu p11
    let p13 := of_not_ne (fun hu => cl90 p1 hu p12)
    let p14 := fun hu => cl307 hu p0
    let p15 := of_not_ne (fun hu => cl50 p14 hu p9)
    let p16 := fun hu => cl305 p15 hu
    let p17 := of_not_ne (fun hu => cl126 a3 p16 hu)
    let p18 := fun hu => cl276 hu p17
    let p19 := fun hu => cl537 a1 p18 a4 hu
    let p20 := fun hu => cl648 hu
    let p21 := of_not_ne (fun hu => cl166 p19 hu p20)
    cl380 p13 p21
  have cl678 : col 35 = 2 → col 10 ≠ 0 → col 32 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl210 hu a2
    let p2 := of_not_ne (fun hu => cl10 p0 hu p1)
    let p3 := fun hu => cl206 p2 hu
    let p4 := fun hu => cl327 hu a0
    let p5 := of_not_ne (fun hu => cl58 hu p3 p4)
    let p6 := fun hu => cl288 hu a0
    let p7 := of_not_ne (fun hu => cl42 a1 hu p6)
    let p8 := fun hu => cl284 p7 hu
    let p9 := fun hu => cl330 hu a2
    let p10 := of_not_ne (fun hu => cl62 hu p8 p9)
    cl319 p5 p10
  have cl681 : col 13 = 0 → col 29 ≠ 0 → col 17 ≠ 1 → col 32 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl190 hu a0
    let p1 := of_not_ne (fun hu => cl606 a2 hu p0 a3 a1)
    let p2 := fun hu => cl313 a0 hu
    let p3 := fun hu => cl646 hu
    let p4 := of_not_ne (fun hu => cl82 p2 hu p3)
    let p5 := fun hu => cl365 p4 hu
    let p6 := fun hu => cl417 a3 hu
    cl601 p1 p0 p5 p6
  have cl682 : col 29 ≠ 0 → col 13 ≠ 1 → col 35 ≠ 2 → col 32 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl647 hu
    let p1 := of_not_ne (fun hu => cl118 a0 hu p0)
    let p2 := fun hu => cl434 hu
    let p3 := fun hu => cl210 hu a3
    let p4 := of_not_ne (fun hu => cl10 p2 hu p3)
    let p5 := fun hu => cl206 p4 hu
    let p6 := fun hu => cl455 hu p5 a2
    let p7 := fun hu => cl681 hu a0 p6 a3
    let p8 := fun hu => cl414 a3 hu
    let p9 := of_not_ne (fun hu => cl487 p1 p7 hu p8)
    let p10 := fun hu => cl287 p9 hu
    let p11 := of_not_ne (fun hu => cl142 hu p10 a2)
    let p12 := fun hu => cl196 hu p11
    let p13 := of_not_ne (fun hu => cl54 p7 a1 hu)
    let p14 := fun hu => cl192 hu p13
    let p15 := of_not_ne (fun hu => cl6 p12 hu p14)
    let p16 := of_not_ne (fun hu => cl606 p6 hu p12 a3 a0)
    cl200 p15 p16
  have cl683 : col 41 = 0 → col 32 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl436 hu
    let p1 := fun hu => cl369 hu a1
    let p2 := of_not_ne (fun hu => cl86 p0 hu p1)
    let p3 := fun hu => cl371 p2 hu
    let p4 := fun hu => cl552 hu p3
    let p5 := fun hu => cl279 hu a1
    let p6 := fun hu => cl133 hu a1
    let p7 := fun hu => cl537 hu p5 p6 a0
    let p8 := of_not_ne (fun hu => cl34 p4 p7 hu)
    let p9 := fun hu => cl264 p8 hu
    let p10 := fun hu => cl597 hu p9 a1
    let p11 := fun hu => cl261 p8 hu
    let p12 := fun hu => cl267 p8 hu
    let p13 := of_not_ne (fun hu => cl527 a1 hu p11 p12)
    let p14 := fun hu => cl163 hu p13
    let p15 := fun hu => cl397 hu a0
    let p16 := of_not_ne (fun hu => cl114 p15 hu p9)
    let p17 := fun hu => cl335 hu p16
    let p18 := fun hu => cl538 hu p14 p11 p17
    let p19 := of_not_ne (fun hu => cl46 hu p10 p18)
    let p20 := fun hu => cl645 hu
    let p21 := of_not_ne (fun hu => cl66 hu p17 p20)
    cl292 p19 p21
  have cl684 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl683 hu a0
    let p1 := fun hu => cl648 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl411 a0 hu
    let p4 := fun hu => cl643 hu
    let p5 := of_not_ne (fun hu => cl489 p2 hu p3 p4)
    let p6 := fun hu => cl119 hu p5
    let p7 := fun hu => cl317 hu p5
    let p8 := fun hu => cl414 a0 hu
    let p9 := fun hu => cl464 hu p7 p8 p6
    let p10 := fun hu => cl678 hu p9 a0
    cl682 p6 p7 p10 a0
  have cl685 : col 1 = 1 → col 25 ≠ 2 → col 17 = 1 → col 31 = 0 → col 32 = 1 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl665 a3 a4 a0 a2 hu)
    let p1 := fun hu => cl313 p0 hu
    let p2 := fun hu => cl646 hu
    let p3 := of_not_ne (fun hu => cl82 p1 hu p2)
    let p4 := fun hu => cl296 hu p3
    let p5 := fun hu => cl194 a0 hu
    let p6 := of_not_ne (fun hu => cl102 hu p5 a1)
    let p7 := fun hu => cl382 p6 hu
    let p8 := fun hu => cl389 hu a4
    let p9 := of_not_ne (fun hu => cl106 p7 p8 hu)
    let p10 := fun hu => cl300 hu p9
    cl46 a5 p4 p10
  have cl686 : col 20 = 1 → col 25 ≠ 2 → col 26 ≠ 1 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl365 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu p0 a1)
    let p2 := fun hu => cl382 p1 hu
    let p3 := fun hu => cl296 hu a0
    let p4 := of_not_ne (fun hu => cl46 a3 p3 hu)
    let p5 := fun hu => cl300 p4 hu
    cl106 p2 a2 p5
  have cl687 : col 16 = 0 → col 27 ≠ 1 → col 22 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl331 a0 hu
    let p1 := of_not_ne (fun hu => cl110 p0 a1 hu)
    let p2 := fun hu => cl261 hu p1
    let p3 := of_not_ne (fun hu => cl34 hu a3 p2)
    let p4 := fun hu => cl268 p3 hu
    let p5 := fun hu => cl520 hu
    let p6 := of_not_ne (fun hu => cl174 p4 hu p5)
    let p7 := fun hu => cl407 hu p6
    let p8 := fun hu => cl334 a0 hu
    let p9 := fun hu => cl667 hu p8 a2
    let p10 := of_not_ne (fun hu => cl122 hu p7 p9)
    let p11 := fun hu => cl214 hu p10
    let p12 := of_not_ne (fun hu => cl552 p3 hu)
    let p13 := fun hu => cl239 hu p12
    let p14 := fun hu => cl234 hu p1
    let p15 := of_not_ne (fun hu => cl22 hu p13 p14)
    let p16 := fun hu => cl235 p15 hu
    let p17 := fun hu => cl684 hu
    let p18 := of_not_ne (fun hu => cl130 p16 hu p17)
    let p19 := fun hu => cl218 hu p18
    let p20 := of_not_ne (fun hu => cl14 p11 p19 hu)
    let p21 := fun hu => cl213 p20 hu
    let p22 := of_not_ne (fun hu => cl555 p6 p21 hu)
    let p23 := fun hu => cl137 p12 hu
    let p24 := fun hu => cl278 hu p18
    let p25 := of_not_ne (fun hu => cl548 p3 p9 p23 p24 p19 hu)
    let p26 := fun hu => cl304 hu p25
    let p27 := fun hu => cl626 p22 hu p26
    let p28 := fun hu => cl308 hu p18
    let p29 := of_not_ne (fun hu => cl50 p26 p28 hu)
    let p30 := fun hu => cl312 p29 hu
    let p31 := of_not_ne (fun hu => cl158 hu p27 p30)
    let p32 := fun hu => cl427 hu p31
    let p33 := fun hu => cl416 p18 hu
    let p34 := of_not_ne (fun hu => cl154 p32 p33 hu)
    let p35 := fun hu => cl387 hu p34
    let p36 := fun hu => cl389 hu p18
    let p37 := fun hu => cl292 hu a0
    let p38 := fun hu => cl686 hu p35 p36 p37
    let p39 := fun hu => cl646 hu
    let p40 := of_not_ne (fun hu => cl82 hu p38 p39)
    let p41 := fun hu => cl313 hu p40
    let p42 := fun hu => cl199 hu p31
    let p43 := fun hu => cl340 hu p25
    let p44 := fun hu => cl438 hu
    let p45 := fun hu => cl227 p22 hu
    let p46 := of_not_ne (fun hu => cl98 p44 p45 hu)
    let p47 := fun hu => cl339 hu p46
    let p48 := of_not_ne (fun hu => cl70 p43 hu p47)
    let p49 := fun hu => cl685 hu p35 p48 p25 p18 p37
    let p50 := of_not_ne (fun hu => cl6 p42 p49 hu)
    let p51 := fun hu => cl192 p50 hu
    let p52 := of_not_ne (fun hu => cl54 p41 hu p51)
    let p53 := fun hu => cl317 p52 hu
    let p54 := fun hu => cl647 hu
    let p55 := of_not_ne (fun hu => cl118 hu p53 p54)
    let p56 := fun hu => cl403 p55 hu
    let p57 := fun hu => cl413 p18 hu
    let p58 := fun hu => cl344 p48 hu
    let p59 := fun hu => cl198 p50 hu
    let p60 := of_not_ne (fun hu => cl142 hu p58 p59)
    let p61 := fun hu => cl286 hu p60
    let p62 := fun hu => cl281 hu p52
    let p63 := of_not_ne (fun hu => cl42 p61 p62 hu)
    let p64 := fun hu => cl291 p63 hu
    cl146 p56 p57 p64
  have cl688 : col 20 = 0 → col 32 = 1 → col 16 ≠ 0 → col 22 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl313 hu a0
    let p1 := fun hu => cl295 hu a0
    let p2 := fun hu => cl645 hu
    let p3 := of_not_ne (fun hu => cl66 a2 hu p2)
    let p4 := fun hu => cl293 hu p3
    let p5 := of_not_ne (fun hu => cl46 p1 p4 hu)
    let p6 := fun hu => cl419 a1 hu
    let p7 := of_not_ne (fun hu => cl613 p5 hu p6 a2)
    let p8 := fun hu => cl261 hu p7
    let p9 := of_not_ne (fun hu => cl34 hu a4 p8)
    let p10 := fun hu => cl262 p9 hu
    let p11 := fun hu => cl667 hu p10 a3
    let p12 := fun hu => cl436 hu
    let p13 := fun hu => cl368 hu a1
    let p14 := of_not_ne (fun hu => cl86 p12 p13 hu)
    let p15 := fun hu => cl372 p14 hu
    let p16 := fun hu => cl278 hu a1
    let p17 := fun hu => cl218 hu a1
    let p18 := of_not_ne (fun hu => cl548 p9 p11 p15 p16 p17 hu)
    let p19 := fun hu => cl229 hu p18
    let p20 := fun hu => cl268 p9 hu
    let p21 := fun hu => cl510 a1 hu
    let p22 := of_not_ne (fun hu => cl174 p20 hu p21)
    let p23 := fun hu => cl350 hu p22
    let p24 := fun hu => cl602 hu p23
    let p25 := of_not_ne (fun hu => cl18 p19 hu p24)
    let p26 := fun hu => cl304 hu p18
    let p27 := fun hu => cl626 p25 hu p26
    let p28 := fun hu => cl308 hu a1
    let p29 := of_not_ne (fun hu => cl50 p26 p28 hu)
    let p30 := fun hu => cl312 p29 hu
    let p31 := of_not_ne (fun hu => cl158 hu p27 p30)
    let p32 := fun hu => cl199 hu p31
    let p33 := fun hu => cl416 a1 hu
    let p34 := fun hu => cl389 hu a1
    let p35 := fun hu => cl236 hu a1
    let p36 := of_not_ne (fun hu => cl666 a2 p1 p15 p6 p33 p34 p28 p16 p35 p17 hu p27)
    let p37 := fun hu => cl194 hu p36
    let p38 := of_not_ne (fun hu => cl6 p32 p37 hu)
    let p39 := fun hu => cl192 p38 hu
    let p40 := of_not_ne (fun hu => cl54 p0 hu p39)
    let p41 := fun hu => cl317 p40 hu
    let p42 := fun hu => cl647 hu
    let p43 := of_not_ne (fun hu => cl118 hu p41 p42)
    let p44 := fun hu => cl403 p43 hu
    let p45 := fun hu => cl413 a1 hu
    let p46 := fun hu => cl340 hu p18
    let p47 := fun hu => cl438 hu
    let p48 := fun hu => cl227 p25 hu
    let p49 := of_not_ne (fun hu => cl98 p47 p48 hu)
    let p50 := fun hu => cl339 hu p49
    let p51 := of_not_ne (fun hu => cl70 p46 hu p50)
    let p52 := fun hu => cl344 p51 hu
    let p53 := fun hu => cl198 p38 hu
    let p54 := of_not_ne (fun hu => cl142 hu p52 p53)
    let p55 := fun hu => cl286 hu p54
    let p56 := fun hu => cl281 hu p40
    let p57 := of_not_ne (fun hu => cl42 p55 p56 hu)
    let p58 := fun hu => cl291 p57 hu
    cl146 p44 p45 p58
  have cl689 : col 11 ≠ 0 → col 32 = 1 → col 16 ≠ 0 → col 22 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl645 hu
    let p1 := of_not_ne (fun hu => cl66 a2 hu p0)
    let p2 := fun hu => cl293 hu p1
    let p3 := of_not_ne (fun hu => cl46 a0 p2 hu)
    let p4 := fun hu => cl419 a1 hu
    let p5 := of_not_ne (fun hu => cl613 p3 hu p4 a2)
    let p6 := fun hu => cl261 hu p5
    let p7 := of_not_ne (fun hu => cl34 hu a4 p6)
    let p8 := fun hu => cl262 p7 hu
    let p9 := fun hu => cl667 hu p8 a3
    let p10 := fun hu => cl436 hu
    let p11 := fun hu => cl368 hu a1
    let p12 := of_not_ne (fun hu => cl86 p10 p11 hu)
    let p13 := fun hu => cl372 p12 hu
    let p14 := fun hu => cl278 hu a1
    let p15 := fun hu => cl218 hu a1
    let p16 := of_not_ne (fun hu => cl548 p7 p9 p13 p14 p15 hu)
    let p17 := fun hu => cl229 hu p16
    let p18 := fun hu => cl416 a1 hu
    let p19 := fun hu => cl389 hu a1
    let p20 := fun hu => cl308 hu a1
    let p21 := fun hu => cl236 hu a1
    let p22 := fun hu => cl688 hu a1 a2 a3 a4
    let p23 := fun hu => cl646 hu
    let p24 := of_not_ne (fun hu => cl82 p22 hu p23)
    let p25 := fun hu => cl365 p24 hu
    let p26 := of_not_ne (fun hu => cl666 a2 a0 p13 p4 p18 p19 p20 p14 p21 p15 p25 hu)
    let p27 := fun hu => cl304 hu p16
    let p28 := fun hu => cl626 hu p26 p27
    let p29 := fun hu => cl435 hu
    let p30 := of_not_ne (fun hu => cl686 p24 hu p19 a0)
    let p31 := fun hu => cl195 hu p30
    let p32 := fun hu => cl133 a1 hu
    let p33 := fun hu => cl314 hu p24
    let p34 := of_not_ne (fun hu => cl660 p31 p26 hu a2 p32 p33)
    let p35 := fun hu => cl238 p34 hu
    let p36 := of_not_ne (fun hu => cl134 p35 hu p13)
    let p37 := fun hu => cl353 hu p36
    let p38 := of_not_ne (fun hu => cl78 p29 p37 hu)
    let p39 := fun hu => cl225 hu p38
    cl18 p17 p28 p39
  have cl690 : col 39 = 1 → col 5 ≠ 0 → col 13 ≠ 1 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl684 hu
    let p1 := of_not_ne (fun hu => cl660 hu a0 a1 a3 p0 a2)
    let p2 := fun hu => cl347 hu a0
    cl672 p1 a2 p0 p2
  have cl691 : col 17 ≠ 1 → col 17 ≠ 0 → col 39 ≠ 2 → col 1 ≠ 0 → col 13 ≠ 1 → col 14 ≠ 2 → col 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl438 hu
    let p1 := of_not_ne (fun hu => cl70 a1 a0 hu)
    let p2 := fun hu => cl339 p1 hu
    let p3 := of_not_ne (fun hu => cl98 p0 hu p2)
    let p4 := fun hu => cl227 hu p3
    let p5 := fun hu => cl447 hu a2 a5 a6 p4
    let p6 := fun hu => cl684 hu
    let p7 := fun hu => cl672 hu a4 p6 a0
    cl6 a3 p5 p7
  have cl692 : col 18 = 0 → col 5 ≠ 0 → col 3 ≠ 1 → col 16 ≠ 0 → col 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl349 a0 hu
    let p1 := fun hu => cl520 hu
    let p2 := of_not_ne (fun hu => cl174 p0 hu p1)
    let p3 := fun hu => cl211 hu a0
    let p4 := of_not_ne (fun hu => cl14 p3 a2 hu)
    let p5 := fun hu => cl216 p4 hu
    cl609 p2 p5 a4 a1 a3
  have cl693 : col 32 = 1 → col 27 ≠ 1 → col 41 = 1 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl377 hu a0
    let p1 := fun hu => cl687 hu a1 p0 a3
    let p2 := of_not_ne (fun hu => cl689 hu a0 p1 p0 a3)
    let p3 := fun hu => cl301 p2 hu
    let p4 := fun hu => cl419 a0 hu
    let p5 := of_not_ne (fun hu => cl162 p3 p4 hu)
    let p6 := fun hu => cl393 hu p5
    let p7 := of_not_ne (fun hu => cl110 hu a1 p6)
    let p8 := fun hu => cl232 hu p7
    let p9 := fun hu => cl688 hu a0 p1 p0 a3
    let p10 := fun hu => cl646 hu
    let p11 := of_not_ne (fun hu => cl82 p9 hu p10)
    let p12 := fun hu => cl314 hu p11
    let p13 := fun hu => cl690 hu p8 p12 p1
    let p14 := fun hu => cl365 p11 hu
    let p15 := fun hu => cl298 p2 hu
    let p16 := fun hu => cl389 hu a0
    let p17 := of_not_ne (fun hu => cl106 p15 p16 hu)
    let p18 := fun hu => cl384 hu p17
    let p19 := of_not_ne (fun hu => cl102 hu p14 p18)
    let p20 := fun hu => cl385 p19 hu
    let p21 := fun hu => cl416 a0 hu
    let p22 := of_not_ne (fun hu => cl154 p20 p21 hu)
    let p23 := fun hu => cl429 p22 hu
    let p24 := of_not_ne (fun hu => cl158 hu p13 p23)
    let p25 := fun hu => cl346 hu p24
    let p26 := fun hu => cl193 hu p19
    let p27 := fun hu => cl329 hu a0
    let p28 := fun hu => cl133 a0 hu
    let p29 := fun hu => cl652 hu p27 p28
    let p30 := fun hu => cl308 hu a0
    let p31 := of_not_ne (fun hu => cl691 hu p25 p23 p26 p12 p29 p30)
    let p32 := fun hu => cl341 p31 hu
    let p33 := fun hu => cl310 hu p24
    let p34 := of_not_ne (fun hu => cl50 p33 p30 hu)
    let p35 := fun hu => cl306 p34 hu
    let p36 := of_not_ne (fun hu => cl126 hu p32 p35)
    let p37 := fun hu => cl274 hu p36
    let p38 := fun hu => cl278 hu a0
    let p39 := of_not_ne (fun hu => cl38 p37 p38 hu)
    let p40 := fun hu => cl218 hu a0
    let p41 := fun hu => cl398 hu a2
    let p42 := fun hu => cl692 hu p8 p40 p1 p41
    let p43 := fun hu => cl608 hu p37 p31
    let p44 := of_not_ne (fun hu => cl74 p42 p43 hu)
    cl273 p39 p44
  have cl694 : col 31 = 0 → col 1 ≠ 2 → col 39 ≠ 1 → col 13 ≠ 1 → col 31 ≠ 2 → col 4 ≠ 1 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl340 hu a0
    let p2 := fun hu => cl446 hu a4 p1 a5
    let p3 := of_not_ne (fun hu => cl98 p0 hu p2)
    let p4 := fun hu => cl323 hu p3
    let p5 := of_not_ne (fun hu => cl471 a0 hu a5)
    let p6 := fun hu => cl348 p5 hu
    let p7 := of_not_ne (fun hu => cl158 hu a2 p6)
    let p8 := fun hu => cl199 hu p7
    let p9 := of_not_ne (fun hu => cl6 p8 hu a1)
    let p10 := fun hu => cl197 p9 hu
    let p11 := fun hu => cl345 p5 hu
    let p12 := of_not_ne (fun hu => cl142 hu p10 p11)
    let p13 := fun hu => cl286 hu p12
    let p14 := of_not_ne (fun hu => cl629 hu p4 p13 p11 a6)
    let p15 := fun hu => cl684 hu
    let p16 := of_not_ne (fun hu => cl663 p14 p13 hu p15)
    let p17 := fun hu => cl404 hu p16
    let p18 := fun hu => cl647 hu
    let p19 := of_not_ne (fun hu => cl118 hu p17 p18)
    let p20 := fun hu => cl316 hu p19
    let p21 := fun hu => cl284 hu p14
    let p22 := of_not_ne (fun hu => cl42 p13 p21 hu)
    let p23 := fun hu => cl282 p22 hu
    cl54 p20 a3 p23
  have cl695 : col 20 = 1 → col 31 ≠ 2 → col 17 ≠ 1 → col 4 ≠ 1 → col 30 = 1 → col 32 = 0 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := fun hu => cl132 a5 hu
    let p2 := fun hu => cl672 hu p0 p1 a2
    let p3 := fun hu => cl235 hu a5
    let p4 := fun hu => cl690 hu p3 p0 a6
    let p5 := fun hu => cl328 hu a5
    let p6 := fun hu => cl694 hu p2 p4 p0 a1 a3 p5
    let p7 := of_not_ne (fun hu => cl649 a5 hu p6 a4)
    let p8 := fun hu => cl296 hu a0
    cl676 p7 p8 a5 p1 a2 p6
  have cl696 : col 31 ≠ 0 → col 39 ≠ 1 → col 25 ≠ 1 → col 17 ≠ 1 → col 30 = 1 → col 32 = 0 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl649 a5 hu a0 a4)
    let p1 := fun hu => cl132 a5 hu
    let p2 := of_not_ne (fun hu => cl676 p0 hu a5 p1 a3 a0)
    let p3 := fun hu => cl645 hu
    let p4 := of_not_ne (fun hu => cl66 a6 hu p3)
    cl293 p2 p4
  have cl697 : col 27 ≠ 1 → col 41 = 1 → col 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl693 hu a0 a1 a2
    let p1 := fun hu => cl684 hu
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl415 p2 hu
    let p4 := fun hu => cl277 hu p2
    let p5 := fun hu => cl376 hu p2
    let p6 := fun hu => cl380 hu a1
    let p7 := of_not_ne (fun hu => cl90 p5 p6 hu)
    let p8 := fun hu => cl375 p7 hu
    let p9 := fun hu => cl398 hu a1
    let p10 := fun hu => cl235 hu p2
    let p11 := fun hu => cl687 hu a0 p6 a2
    let p12 := fun hu => cl609 hu p8 p9 p10 p11
    let p13 := fun hu => cl519 a1 hu
    let p14 := of_not_ne (fun hu => cl174 hu p12 p13)
    let p15 := fun hu => cl349 hu p14
    let p16 := fun hu => cl217 hu p2
    let p17 := fun hu => cl406 hu p14
    let p18 := of_not_ne (fun hu => cl122 p17 hu p8)
    let p19 := fun hu => cl215 hu p18
    let p20 := of_not_ne (fun hu => cl14 p16 p19 hu)
    let p21 := fun hu => cl213 p20 hu
    let p22 := of_not_ne (fun hu => cl74 p15 hu p21)
    let p23 := fun hu => cl272 hu p22
    let p24 := of_not_ne (fun hu => cl38 p4 p23 hu)
    let p25 := fun hu => cl276 p24 hu
    let p26 := fun hu => cl608 p22 p4 hu
    let p27 := fun hu => cl221 hu p22
    let p28 := fun hu => cl695 hu p25 p26 p27 p18 p2 p11
    let p29 := fun hu => cl646 hu
    let p30 := of_not_ne (fun hu => cl82 hu p28 p29)
    let p31 := fun hu => cl388 hu p2
    let p32 := fun hu => cl645 hu
    let p33 := of_not_ne (fun hu => cl66 p11 hu p32)
    let p34 := fun hu => cl293 hu p33
    let p35 := of_not_ne (fun hu => cl504 p30 hu p31 p34)
    let p36 := fun hu => cl387 p35 hu
    let p37 := of_not_ne (fun hu => cl154 p3 hu p36)
    let p38 := fun hu => cl428 p37 hu
    let p39 := fun hu => cl105 hu p35
    let p40 := of_not_ne (fun hu => cl696 hu p38 p39 p26 p18 p2 p11)
    let p41 := fun hu => cl195 hu p35
    let p42 := fun hu => cl328 hu p2
    let p43 := of_not_ne (fun hu => cl694 p40 p41 p38 hu p25 p27 p42)
    let p44 := fun hu => cl191 hu p43
    let p45 := of_not_ne (fun hu => cl6 hu p44 p41)
    let p46 := of_not_ne (fun hu => cl471 p40 hu p27)
    let p47 := fun hu => cl348 p46 hu
    let p48 := of_not_ne (fun hu => cl158 hu p38 p47)
    cl199 p45 p48
  have cl698 : col 31 = 0 → col 17 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl229 hu a0
    let p2 := of_not_ne (fun hu => cl18 p1 hu a2)
    let p3 := fun hu => cl227 p2 hu
    let p4 := fun hu => cl340 hu a0
    let p5 := of_not_ne (fun hu => cl70 p4 a1 hu)
    let p6 := fun hu => cl339 p5 hu
    cl98 p0 p3 p6
  have cl699 : col 17 ≠ 1 → col 30 = 0 → col 30 ≠ 1 → col 18 ≠ 1 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl602 hu a3
    let p1 := fun hu => cl698 hu a0 p0
    let p2 := fun hu => cl550 a1 hu p1
    let p3 := fun hu => cl684 hu
    let p4 := of_not_ne (fun hu => cl130 hu p2 p3)
    let p5 := fun hu => cl572 hu a3 p4 a4
    let p6 := fun hu => cl388 hu p4
    let p7 := fun hu => cl645 hu
    let p8 := of_not_ne (fun hu => cl66 hu a4 p7)
    let p9 := fun hu => cl292 hu p8
    let p10 := of_not_ne (fun hu => cl46 p9 hu p5)
    let p11 := fun hu => cl296 p10 hu
    let p12 := fun hu => cl544 hu p5 p6 p11
    let p13 := fun hu => cl415 p4 hu
    let p14 := fun hu => cl631 a2 hu p4
    let p15 := fun hu => cl524 hu p12 p13 p14
    let p16 := fun hu => cl646 hu
    let p17 := of_not_ne (fun hu => cl82 hu p11 p16)
    let p18 := fun hu => cl313 hu p17
    let p19 := fun hu => cl525 hu p12 p18 p11
    let p20 := fun hu => cl277 hu p4
    let p21 := fun hu => cl214 hu a1
    let p22 := fun hu => cl567 hu a2 p20 p21
    let p23 := of_not_ne (fun hu => cl126 p1 p22 hu)
    let p24 := fun hu => cl306 hu p23
    let p25 := fun hu => cl453 hu a0 p1 p24
    let p26 := of_not_ne (fun hu => cl158 p25 p14 hu)
    let p27 := fun hu => cl201 hu p26
    cl6 p15 p19 p27
  have cl700 : col 32 ≠ 1 → col 17 = 1 → col 18 ≠ 1 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl645 hu
    let p1 := of_not_ne (fun hu => cl66 hu a3 p0)
    let p2 := fun hu => cl292 hu p1
    let p3 := fun hu => cl684 hu
    let p4 := of_not_ne (fun hu => cl130 hu a0 p3)
    let p5 := fun hu => cl572 hu a2 p4 a3
    let p6 := of_not_ne (fun hu => cl46 p2 hu p5)
    let p7 := fun hu => cl296 p6 hu
    let p8 := fun hu => cl646 hu
    let p9 := of_not_ne (fun hu => cl82 hu p7 p8)
    let p10 := fun hu => cl313 hu p9
    let p11 := fun hu => cl388 hu p4
    let p12 := fun hu => cl544 hu p5 p11 p7
    let p13 := fun hu => cl415 p4 hu
    let p14 := fun hu => cl347 a1 hu
    let p15 := fun hu => cl524 hu p12 p13 p14
    let p16 := fun hu => cl525 hu p12 p10 p7
    let p17 := of_not_ne (fun hu => cl6 p15 p16 hu)
    let p18 := fun hu => cl192 p17 hu
    let p19 := of_not_ne (fun hu => cl54 p10 hu p18)
    let p20 := fun hu => cl198 p17 hu
    let p21 := of_not_ne (fun hu => cl521 p20 p18 a1 a0 hu)
    cl317 p19 p21
  have cl701 : col 41 = 1 → col 8 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl697 hu a0 a1)
    let p1 := fun hu => cl332 hu p0
    let p2 := fun hu => cl645 hu
    let p3 := of_not_ne (fun hu => cl66 hu p1 p2)
    let p4 := fun hu => cl334 p3 hu
    let p5 := fun hu => cl398 hu a0
    let p6 := of_not_ne (fun hu => cl114 p4 p5 hu)
    let p7 := fun hu => cl264 hu p6
    let p8 := of_not_ne (fun hu => cl34 hu a1 p7)
    let p9 := fun hu => cl268 p8 hu
    let p10 := fun hu => cl519 a0 hu
    let p11 := of_not_ne (fun hu => cl174 p9 hu p10)
    let p12 := fun hu => cl407 hu p11
    let p13 := fun hu => cl380 hu a0
    let p14 := fun hu => cl667 hu p4 p13
    let p15 := of_not_ne (fun hu => cl122 hu p12 p14)
    let p16 := fun hu => cl350 hu p11
    let p17 := of_not_ne (fun hu => cl699 hu p15 p12 p16 p1)
    let p18 := fun hu => cl347 p17 hu
    let p19 := of_not_ne (fun hu => cl552 p8 hu)
    let p20 := fun hu => cl137 p19 hu
    let p21 := of_not_ne (fun hu => cl700 hu p17 p16 p1)
    let p22 := fun hu => cl278 hu p21
    let p23 := fun hu => cl218 hu p21
    let p24 := of_not_ne (fun hu => cl548 p8 p14 p20 p22 p23 hu)
    let p25 := fun hu => cl304 hu p24
    let p26 := fun hu => cl308 hu p21
    let p27 := of_not_ne (fun hu => cl50 p25 p26 hu)
    let p28 := fun hu => cl312 p27 hu
    let p29 := of_not_ne (fun hu => cl158 hu p18 p28)
    let p30 := fun hu => cl427 hu p29
    let p31 := fun hu => cl416 p21 hu
    let p32 := of_not_ne (fun hu => cl154 p30 p31 hu)
    let p33 := fun hu => cl387 hu p32
    let p34 := fun hu => cl389 hu p21
    let p35 := fun hu => cl292 hu p3
    let p36 := fun hu => cl686 hu p33 p34 p35
    let p37 := fun hu => cl646 hu
    let p38 := of_not_ne (fun hu => cl82 hu p36 p37)
    let p39 := fun hu => cl313 hu p38
    let p40 := fun hu => cl199 hu p29
    let p41 := fun hu => cl685 hu p33 p17 p24 p21 p35
    let p42 := of_not_ne (fun hu => cl6 p40 p41 hu)
    let p43 := fun hu => cl192 p42 hu
    let p44 := of_not_ne (fun hu => cl54 p39 hu p43)
    let p45 := fun hu => cl317 p44 hu
    let p46 := fun hu => cl647 hu
    let p47 := of_not_ne (fun hu => cl118 hu p45 p46)
    let p48 := fun hu => cl403 p47 hu
    let p49 := fun hu => cl413 p21 hu
    let p50 := fun hu => cl344 p17 hu
    let p51 := fun hu => cl198 p42 hu
    let p52 := of_not_ne (fun hu => cl142 hu p50 p51)
    let p53 := fun hu => cl286 hu p52
    let p54 := fun hu => cl281 hu p44
    let p55 := of_not_ne (fun hu => cl42 p53 p54 hu)
    let p56 := fun hu => cl291 p55 hu
    cl146 p48 p49 p56
  have cl702 : col 13 = 1 → col 36 ≠ 1 → col 10 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl317 a0 hu
    let p1 := fun hu => cl647 hu
    let p2 := of_not_ne (fun hu => cl118 hu p0 p1)
    let p3 := fun hu => cl403 p2 hu
    let p4 := fun hu => cl281 hu a0
    let p5 := of_not_ne (fun hu => cl42 a2 p4 hu)
    let p6 := fun hu => cl291 p5 hu
    cl146 p3 a1 p6
  have cl703 : col 32 = 1 → col 10 ≠ 0 → col 25 ≠ 2 → col 13 ≠ 2 → col 33 ≠ 2 → col 9 ≠ 0 → col 39 ≠ 1 → col 18 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl278 hu a0
    let p1 := of_not_ne (fun hu => cl38 a5 p0 hu)
    let p2 := fun hu => cl273 p1 hu
    let p3 := of_not_ne (fun hu => cl74 hu a7 p2)
    let p4 := fun hu => cl349 p3 hu
    let p5 := fun hu => cl510 a0 hu
    let p6 := of_not_ne (fun hu => cl174 p4 hu p5)
    let p7 := fun hu => cl701 hu a8
    let p8 := fun hu => cl648 hu
    let p9 := of_not_ne (fun hu => cl166 hu p7 p8)
    let p10 := fun hu => cl397 hu p9
    let p11 := fun hu => cl377 hu a0
    let p12 := fun hu => cl667 hu p10 p11
    let p13 := fun hu => cl413 a0 hu
    let p14 := fun hu => cl702 hu p13 a1
    let p15 := of_not_ne (fun hu => cl54 hu p14 a3)
    let p16 := fun hu => cl313 p15 hu
    let p17 := fun hu => cl646 hu
    let p18 := of_not_ne (fun hu => cl82 p16 hu p17)
    let p19 := fun hu => cl389 hu a0
    let p20 := of_not_ne (fun hu => cl686 p18 a2 p19 hu)
    let p21 := fun hu => cl292 p20 hu
    let p22 := fun hu => cl645 hu
    let p23 := of_not_ne (fun hu => cl66 p21 hu p22)
    let p24 := fun hu => cl335 p23 hu
    let p25 := of_not_ne (fun hu => cl609 p6 p12 p24 hu p21)
    let p26 := fun hu => cl332 p23 hu
    let p27 := fun hu => cl419 a0 hu
    let p28 := fun hu => cl416 a0 hu
    let p29 := fun hu => cl308 hu a0
    let p30 := fun hu => cl218 hu a0
    let p31 := fun hu => cl365 p18 hu
    let p32 := fun hu => cl616 hu a8 a4 p27 p28 p19 p29 p0 p30 p31 a6 p21
    let p33 := of_not_ne (fun hu => cl110 hu p26 p32)
    cl232 p25 p33
  have cl704 : col 32 ≠ 1 → col 17 = 1 → col 18 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl701 hu a3
    let p1 := fun hu => cl648 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl397 hu p2
    let p4 := of_not_ne (fun hu => cl700 a0 a1 a2 hu)
    let p5 := fun hu => cl335 p4 hu
    let p6 := of_not_ne (fun hu => cl114 p3 p5 hu)
    let p7 := fun hu => cl264 hu p6
    let p8 := of_not_ne (fun hu => cl34 hu a3 p7)
    let p9 := fun hu => cl396 p6 hu
    let p10 := fun hu => cl684 hu
    let p11 := of_not_ne (fun hu => cl130 hu a0 p10)
    let p12 := fun hu => cl235 hu p11
    let p13 := fun hu => cl67 hu p4
    let p14 := fun hu => cl609 hu p9 p5 p12 p13
    let p15 := fun hu => cl520 hu
    let p16 := of_not_ne (fun hu => cl174 hu p14 p15)
    cl268 p8 p16
  have cl705 : col 10 = 0 → col 31 = 0 → col 32 = 1 → col 17 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := fun hu => cl665 a1 a2 hu a3 p0
    let p2 := fun hu => cl286 a0 hu
    let p3 := fun hu => cl344 a3 hu
    let p4 := of_not_ne (fun hu => cl142 p2 p3 hu)
    let p5 := fun hu => cl198 hu p4
    let p6 := of_not_ne (fun hu => cl6 hu p1 p5)
    let p7 := fun hu => cl347 a3 hu
    let p8 := fun hu => cl304 hu a1
    let p9 := fun hu => cl308 hu a2
    let p10 := of_not_ne (fun hu => cl50 p8 p9 hu)
    let p11 := fun hu => cl312 p10 hu
    let p12 := of_not_ne (fun hu => cl158 hu p7 p11)
    cl199 p6 p12
  have cl706 : col 31 = 0 → col 17 = 1 → col 18 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl347 a1 hu
    let p1 := fun hu => cl304 hu a0
    let p2 := of_not_ne (fun hu => cl704 hu a1 a2 a3)
    let p3 := fun hu => cl308 hu p2
    let p4 := of_not_ne (fun hu => cl50 p1 p3 hu)
    let p5 := fun hu => cl312 p4 hu
    let p6 := of_not_ne (fun hu => cl158 hu p0 p5)
    let p7 := fun hu => cl199 hu p6
    let p8 := fun hu => cl705 hu a0 p2 a1
    let p9 := fun hu => cl427 hu p6
    let p10 := fun hu => cl416 p2 hu
    let p11 := of_not_ne (fun hu => cl154 p9 p10 hu)
    let p12 := fun hu => cl387 hu p11
    let p13 := fun hu => cl435 hu
    let p14 := fun hu => cl73 a1 hu
    let p15 := of_not_ne (fun hu => cl471 a0 p14 hu)
    let p16 := fun hu => cl224 p15 hu
    let p17 := of_not_ne (fun hu => cl78 p13 p16 hu)
    let p18 := fun hu => cl354 p17 hu
    let p19 := fun hu => cl274 hu a0
    let p20 := of_not_ne (fun hu => cl703 p2 p8 p12 hu p18 p19 p0 a2 a3)
    let p21 := fun hu => cl56 hu p20
    let p22 := fun hu => cl665 a0 p2 hu a1 p21
    let p23 := fun hu => cl192 hu p20
    cl6 p7 p22 p23
  have cl707 : col 17 = 1 → col 18 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl701 hu a2
    let p1 := fun hu => cl648 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl397 hu p2
    let p4 := of_not_ne (fun hu => cl704 hu a0 a1 a2)
    let p5 := fun hu => cl377 hu p4
    let p6 := fun hu => cl667 hu p3 p5
    let p7 := fun hu => cl436 hu
    let p8 := fun hu => cl368 hu p4
    let p9 := of_not_ne (fun hu => cl86 p7 p8 hu)
    let p10 := fun hu => cl372 p9 hu
    let p11 := fun hu => cl278 hu p4
    let p12 := fun hu => cl218 hu p4
    let p13 := fun hu => cl706 hu a0 a1 a2
    let p14 := fun hu => cl548 hu p6 p10 p11 p12 p13
    let p15 := of_not_ne (fun hu => cl34 p14 a2 hu)
    let p16 := fun hu => cl550 hu p4 p13
    let p17 := of_not_ne (fun hu => cl122 p16 hu p6)
    let p18 := fun hu => cl395 hu p17
    let p19 := of_not_ne (fun hu => cl114 p3 p18 hu)
    cl264 p15 p19
  have cl708 : col 32 = 1 → col 31 ≠ 0 → col 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl701 hu a2
    let p1 := fun hu => cl648 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl397 hu p2
    let p4 := fun hu => cl377 hu a0
    let p5 := fun hu => cl667 hu p3 p4
    let p6 := fun hu => cl436 hu
    let p7 := fun hu => cl368 hu a0
    let p8 := of_not_ne (fun hu => cl86 p6 p7 hu)
    let p9 := fun hu => cl372 p8 hu
    let p10 := fun hu => cl278 hu a0
    let p11 := fun hu => cl218 hu a0
    let p12 := fun hu => cl548 hu p5 p9 p10 p11 a1
    let p13 := of_not_ne (fun hu => cl34 p12 a2 hu)
    let p14 := fun hu => cl550 hu a0 a1
    let p15 := of_not_ne (fun hu => cl122 p14 hu p5)
    let p16 := fun hu => cl395 hu p15
    let p17 := of_not_ne (fun hu => cl114 p3 p16 hu)
    cl264 p13 p17
  have cl709 : col 28 ≠ 1 → col 18 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl707 hu a1 a2
    let p1 := fun hu => cl701 hu a2
    let p2 := fun hu => cl648 hu
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl397 hu p3
    let p5 := of_not_ne (fun hu => cl114 p4 a0 hu)
    let p6 := fun hu => cl264 hu p5
    let p7 := of_not_ne (fun hu => cl34 hu a2 p6)
    let p8 := fun hu => cl268 p7 hu
    let p9 := fun hu => cl520 hu
    let p10 := of_not_ne (fun hu => cl174 p8 hu p9)
    let p11 := fun hu => cl407 hu p10
    let p12 := fun hu => cl396 p5 hu
    let p13 := of_not_ne (fun hu => cl122 hu p11 p12)
    let p14 := fun hu => cl602 hu a1
    let p15 := fun hu => cl698 hu p0 p14
    let p16 := fun hu => cl708 hu p15 a2
    let p17 := fun hu => cl684 hu
    let p18 := of_not_ne (fun hu => cl130 hu p16 p17)
    let p19 := fun hu => cl235 hu p18
    let p20 := of_not_ne (fun hu => cl609 p10 p12 a0 p19 hu)
    let p21 := fun hu => cl67 p20 hu
    cl699 p0 p13 p11 a1 p21
  have cl710 : col 18 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl707 hu a0 a1
    let p1 := fun hu => cl602 hu a0
    let p2 := fun hu => cl698 hu p0 p1
    let p3 := fun hu => cl708 hu p2 a1
    let p4 := fun hu => cl684 hu
    let p5 := of_not_ne (fun hu => cl130 hu p3 p4)
    let p6 := of_not_ne (fun hu => cl709 hu a0 a1)
    let p7 := fun hu => cl335 hu p6
    let p8 := fun hu => cl572 hu a0 p5 p7
    let p9 := fun hu => cl388 hu p5
    let p10 := fun hu => cl645 hu
    let p11 := of_not_ne (fun hu => cl66 hu p7 p10)
    let p12 := fun hu => cl292 hu p11
    let p13 := of_not_ne (fun hu => cl46 p12 hu p8)
    let p14 := fun hu => cl296 p13 hu
    let p15 := fun hu => cl544 hu p8 p9 p14
    let p16 := fun hu => cl415 p5 hu
    let p17 := fun hu => cl395 p6 hu
    let p18 := fun hu => cl631 p17 hu p5
    let p19 := fun hu => cl524 hu p15 p16 p18
    let p20 := fun hu => cl646 hu
    let p21 := of_not_ne (fun hu => cl82 hu p14 p20)
    let p22 := fun hu => cl313 hu p21
    let p23 := fun hu => cl525 hu p15 p22 p14
    let p24 := fun hu => cl277 hu p5
    let p25 := fun hu => cl217 hu p5
    let p26 := fun hu => cl567 hu p17 p24 p25
    let p27 := of_not_ne (fun hu => cl126 p2 p26 hu)
    let p28 := fun hu => cl306 hu p27
    let p29 := fun hu => cl453 hu p0 p2 p28
    let p30 := of_not_ne (fun hu => cl158 p29 p18 hu)
    let p31 := fun hu => cl201 hu p30
    cl6 p19 p23 p31
  have cl711 : col 8 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl710 hu a0)
    let p1 := fun hu => cl212 hu p0
    let p2 := fun hu => cl350 p0 hu
    let p3 := fun hu => cl520 hu
    let p4 := of_not_ne (fun hu => cl174 hu p2 p3)
    let p5 := fun hu => cl406 hu p4
    let p6 := fun hu => cl701 hu a0
    let p7 := fun hu => cl648 hu
    let p8 := of_not_ne (fun hu => cl166 hu p6 p7)
    let p9 := fun hu => cl397 hu p8
    let p10 := fun hu => cl268 hu p4
    let p11 := of_not_ne (fun hu => cl34 p10 a0 hu)
    let p12 := fun hu => cl264 p11 hu
    let p13 := of_not_ne (fun hu => cl114 p9 hu p12)
    let p14 := fun hu => cl395 p13 hu
    let p15 := of_not_ne (fun hu => cl122 p5 p14 hu)
    let p16 := fun hu => cl216 hu p15
    let p17 := of_not_ne (fun hu => cl14 hu p1 p16)
    let p18 := fun hu => cl217 p17 hu
    let p19 := of_not_ne (fun hu => cl667 p15 p9 hu)
    let p20 := fun hu => cl377 p19 hu
    let p21 := fun hu => cl684 hu
    cl130 p18 p20 p21
  have cl714 : col 27 = 1 → False := fun a0 =>
    let p0 := fun hu => cl260 hu a0
    cl711 p0
  have cl715 : col 28 = 1 → False := fun a0 =>
    let p0 := fun hu => cl263 hu a0
    cl711 p0
  have cl716 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl266 hu a0
    cl711 p0
  have cl717 : col 43 = 1 → False := fun a0 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := fun hu => cl269 hu a0
    cl710 p0 p1
  have cl718 : col 43 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl717 hu
    let p1 := fun hu => cl520 hu
    cl174 a0 p0 p1
  have cl719 : col 18 = 0 → False := fun a0 =>
    let p0 := fun hu => cl349 a0 hu
    cl718 p0
  have cl720 : col 30 = 0 → False := fun a0 =>
    let p0 := fun hu => cl406 a0 hu
    cl718 p0
  have cl721 : col 30 = 2 → col 17 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl715 hu
    let p1 := fun hu => cl396 hu a0
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl334 hu p2
    let p4 := fun hu => cl645 hu
    let p5 := of_not_ne (fun hu => cl66 p3 hu p4)
    let p6 := fun hu => cl293 hu p5
    let p7 := fun hu => cl716 hu
    let p8 := fun hu => cl436 hu
    let p9 := fun hu => cl397 p2 hu
    let p10 := fun hu => cl648 hu
    let p11 := of_not_ne (fun hu => cl166 p9 hu p10)
    let p12 := fun hu => cl380 hu p11
    let p13 := fun hu => cl375 hu a0
    let p14 := of_not_ne (fun hu => cl90 hu p12 p13)
    let p15 := fun hu => cl376 p14 hu
    let p16 := fun hu => cl684 hu
    let p17 := of_not_ne (fun hu => cl130 p15 hu p16)
    let p18 := fun hu => cl368 hu p17
    let p19 := of_not_ne (fun hu => cl86 p8 p18 hu)
    let p20 := fun hu => cl372 p19 hu
    let p21 := of_not_ne (fun hu => cl134 hu p7 p20)
    let p22 := fun hu => cl238 hu p21
    let p23 := fun hu => cl236 hu p17
    let p24 := of_not_ne (fun hu => cl22 p22 p23 hu)
    let p25 := fun hu => cl234 p24 hu
    let p26 := fun hu => cl419 p17 hu
    let p27 := fun hu => cl613 hu p25 p26 p3
    let p28 := of_not_ne (fun hu => cl46 hu p6 p27)
    let p29 := fun hu => cl295 p28 hu
    let p30 := fun hu => cl646 hu
    let p31 := of_not_ne (fun hu => cl82 p29 hu p30)
    let p32 := fun hu => cl365 p31 hu
    let p33 := fun hu => cl298 p28 hu
    let p34 := fun hu => cl389 hu p17
    let p35 := of_not_ne (fun hu => cl106 p33 p34 hu)
    let p36 := fun hu => cl384 hu p35
    let p37 := of_not_ne (fun hu => cl102 hu p32 p36)
    let p38 := fun hu => cl385 p37 hu
    let p39 := fun hu => cl416 p17 hu
    let p40 := of_not_ne (fun hu => cl154 p38 p39 hu)
    let p41 := fun hu => cl429 p40 hu
    let p42 := fun hu => cl193 hu p37
    let p43 := fun hu => cl314 hu p31
    let p44 := fun hu => cl329 hu p17
    let p45 := fun hu => cl652 hu p44 p16
    let p46 := fun hu => cl308 hu p17
    let p47 := of_not_ne (fun hu => cl691 a1 hu p41 p42 p43 p45 p46)
    let p48 := fun hu => cl690 hu p22 p43 p3
    let p49 := of_not_ne (fun hu => cl158 hu p48 p41)
    cl346 p47 p49
  have cl722 : col 32 = 1 → col 16 = 1 → col 17 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl293 hu a1
    let p1 := fun hu => cl716 hu
    let p2 := fun hu => cl436 hu
    let p3 := fun hu => cl368 hu a0
    let p4 := of_not_ne (fun hu => cl86 p2 p3 hu)
    let p5 := fun hu => cl372 p4 hu
    let p6 := of_not_ne (fun hu => cl134 hu p1 p5)
    let p7 := fun hu => cl238 hu p6
    let p8 := fun hu => cl236 hu a0
    let p9 := of_not_ne (fun hu => cl22 p7 p8 hu)
    let p10 := fun hu => cl234 p9 hu
    let p11 := fun hu => cl419 a0 hu
    let p12 := fun hu => cl67 hu a1
    let p13 := fun hu => cl613 hu p10 p11 p12
    let p14 := of_not_ne (fun hu => cl46 hu p0 p13)
    let p15 := fun hu => cl295 p14 hu
    let p16 := fun hu => cl646 hu
    let p17 := of_not_ne (fun hu => cl82 p15 hu p16)
    let p18 := fun hu => cl365 p17 hu
    let p19 := fun hu => cl298 p14 hu
    let p20 := fun hu => cl389 hu a0
    let p21 := of_not_ne (fun hu => cl106 p19 p20 hu)
    let p22 := fun hu => cl384 hu p21
    let p23 := of_not_ne (fun hu => cl102 hu p18 p22)
    let p24 := fun hu => cl385 p23 hu
    let p25 := fun hu => cl416 a0 hu
    let p26 := of_not_ne (fun hu => cl154 p24 p25 hu)
    let p27 := fun hu => cl429 p26 hu
    let p28 := fun hu => cl193 hu p23
    let p29 := fun hu => cl314 hu p17
    let p30 := fun hu => cl329 hu a0
    let p31 := fun hu => cl133 a0 hu
    let p32 := fun hu => cl652 hu p30 p31
    let p33 := fun hu => cl308 hu a0
    let p34 := of_not_ne (fun hu => cl691 a2 hu p27 p28 p29 p32 p33)
    let p35 := fun hu => cl690 hu p7 p29 p12
    let p36 := of_not_ne (fun hu => cl158 hu p35 p27)
    cl346 p34 p36
  have cl723 : col 16 = 1 → col 17 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl684 hu
    let p1 := of_not_ne (fun hu => cl711 hu)
    let p2 := fun hu => cl722 hu a0 a1
    let p3 := of_not_ne (fun hu => cl677 p0 p1 a1 hu p2)
    let p4 := fun hu => cl128 p3 hu
    let p5 := of_not_ne (fun hu => cl698 p3 a1 hu)
    let p6 := fun hu => cl21 hu p5
    let p7 := fun hu => cl720 hu
    let p8 := fun hu => cl721 hu a1
    let p9 := of_not_ne (fun hu => cl122 p7 hu p8)
    let p10 := of_not_ne (fun hu => cl130 hu p2 p0)
    let p11 := fun hu => cl67 hu a0
    let p12 := fun hu => cl695 hu p4 a1 p6 p9 p10 p11
    let p13 := fun hu => cl646 hu
    let p14 := of_not_ne (fun hu => cl82 hu p12 p13)
    let p15 := fun hu => cl388 hu p10
    let p16 := fun hu => cl293 hu a0
    let p17 := of_not_ne (fun hu => cl504 p14 hu p15 p16)
    let p18 := fun hu => cl415 p10 hu
    let p19 := of_not_ne (fun hu => cl471 p3 hu p6)
    let p20 := fun hu => cl345 p19 hu
    let p21 := fun hu => cl348 p19 hu
    let p22 := of_not_ne (fun hu => cl560 p17 p18 p20 p6 p21 p0 hu p12)
    let p23 := fun hu => cl311 p22 hu
    let p24 := of_not_ne (fun hu => cl158 hu p23 p21)
    let p25 := fun hu => cl199 hu p24
    let p26 := fun hu => cl195 hu p17
    let p27 := fun hu => cl328 hu p10
    let p28 := of_not_ne (fun hu => cl694 p3 p26 p23 hu p4 p6 p27)
    let p29 := fun hu => cl191 hu p28
    cl6 p25 p29 p26
  have cl724 : col 1 ≠ 2 → col 1 ≠ 0 → col 39 ≠ 1 → col 4 ≠ 1 → col 15 ≠ 0 → col 31 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl6 a1 hu a0)
    let p1 := fun hu => cl191 p0 hu
    let p2 := fun hu => cl128 a5 hu
    cl694 a5 a0 a2 p1 p2 a3 a4
  have cl725 : col 1 = 2 → col 32 = 0 → col 17 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl132 a1 hu
    let p1 := of_not_ne (fun hu => cl672 a0 hu p0 a2)
    let p2 := fun hu => cl314 p1 hu
    let p3 := fun hu => cl646 hu
    let p4 := of_not_ne (fun hu => cl82 hu p2 p3)
    let p5 := fun hu => cl195 a0 hu
    let p6 := fun hu => cl388 hu a1
    let p7 := fun hu => cl418 a1 hu
    let p8 := fun hu => cl714 hu
    let p9 := fun hu => cl674 hu p7 p8
    cl504 p4 p5 p6 p9
  have cl726 : col 39 ≠ 1 → col 1 ≠ 2 → col 39 ≠ 2 → col 4 ≠ 1 → col 15 ≠ 0 → col 31 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl158 hu a0 a2)
    let p1 := fun hu => cl199 hu p0
    cl724 a1 p1 a0 a3 a4 a5
  have cl727 : col 32 ≠ 1 → col 17 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl684 hu
    let p1 := of_not_ne (fun hu => cl130 hu a0 p0)
    let p2 := fun hu => cl725 hu p1 a1
    let p3 := of_not_ne (fun hu => cl711 hu)
    let p4 := of_not_ne (fun hu => cl677 p0 p3 a1 hu a0)
    let p5 := of_not_ne (fun hu => cl698 p4 a1 hu)
    let p6 := fun hu => cl21 hu p5
    let p7 := of_not_ne (fun hu => cl471 p4 hu p6)
    let p8 := fun hu => cl348 p7 hu
    let p9 := fun hu => cl328 hu p1
    let p10 := of_not_ne (fun hu => cl726 hu p2 p8 p6 p9 p4)
    let p11 := fun hu => cl200 hu p10
    let p12 := of_not_ne (fun hu => cl6 hu p11 p2)
    let p13 := fun hu => cl193 p12 hu
    let p14 := fun hu => cl428 hu p10
    let p15 := fun hu => cl418 p1 hu
    let p16 := fun hu => cl714 hu
    let p17 := fun hu => cl674 hu p15 p16
    let p18 := fun hu => cl345 p7 hu
    let p19 := fun hu => cl311 hu p10
    let p20 := fun hu => cl415 p1 hu
    let p21 := fun hu => cl388 hu p1
    let p22 := of_not_ne (fun hu => cl671 hu p18 p17 p6 p8 p19 p20 p21 p0)
    let p23 := fun hu => cl314 hu p22
    cl659 p1 p13 p2 p14 p17 p23
  have cl728 : col 17 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl727 hu a0)
    let p1 := fun hu => cl236 hu p0
    let p2 := fun hu => cl723 hu a0
    let p3 := fun hu => cl645 hu
    let p4 := of_not_ne (fun hu => cl66 hu p2 p3)
    let p5 := fun hu => cl331 p4 hu
    let p6 := fun hu => cl714 hu
    let p7 := of_not_ne (fun hu => cl110 p5 p6 hu)
    let p8 := fun hu => cl234 hu p7
    let p9 := of_not_ne (fun hu => cl22 hu p1 p8)
    let p10 := fun hu => cl716 hu
    let p11 := fun hu => cl436 hu
    let p12 := fun hu => cl368 hu p0
    let p13 := of_not_ne (fun hu => cl86 p11 p12 hu)
    let p14 := fun hu => cl372 p13 hu
    let p15 := of_not_ne (fun hu => cl134 hu p10 p14)
    cl238 p9 p15
  have cl729 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl71 a0 hu
    cl728 p0
  have cl731 : col 24 = 1 → False := fun a0 =>
    let p0 := fun hu => cl338 hu a0
    cl728 p0
  have cl732 : col 31 = 1 → False := fun a0 =>
    let p0 := fun hu => cl341 hu a0
    cl728 p0
  have cl734 : col 39 = 1 → False := fun a0 =>
    let p0 := fun hu => cl347 hu a0
    cl728 p0
  have cl735 : col 24 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl731 hu
    cl98 p0 p1 a0
  have cl738 : col 32 = 1 → False := fun a0 =>
    let p0 := fun hu => cl732 hu
    let p1 := fun hu => cl734 hu
    let p2 := fun hu => cl714 hu
    let p3 := fun hu => cl716 hu
    let p4 := fun hu => cl436 hu
    let p5 := fun hu => cl368 hu a0
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl372 p6 hu
    let p8 := of_not_ne (fun hu => cl134 hu p3 p7)
    let p9 := fun hu => cl238 hu p8
    let p10 := fun hu => cl236 hu a0
    let p11 := of_not_ne (fun hu => cl22 p9 p10 hu)
    let p12 := fun hu => cl234 p11 hu
    let p13 := of_not_ne (fun hu => cl110 hu p2 p12)
    let p14 := fun hu => cl391 p13 hu
    let p15 := fun hu => cl674 hu p14 p2
    let p16 := fun hu => cl419 a0 hu
    let p17 := fun hu => cl331 hu p13
    let p18 := fun hu => cl613 hu p12 p16 p17
    let p19 := of_not_ne (fun hu => cl46 hu p15 p18)
    let p20 := fun hu => cl295 p19 hu
    let p21 := fun hu => cl646 hu
    let p22 := of_not_ne (fun hu => cl82 p20 hu p21)
    let p23 := fun hu => cl365 p22 hu
    let p24 := fun hu => cl298 p19 hu
    let p25 := fun hu => cl389 hu a0
    let p26 := of_not_ne (fun hu => cl106 p24 p25 hu)
    let p27 := fun hu => cl384 hu p26
    let p28 := of_not_ne (fun hu => cl102 hu p23 p27)
    let p29 := fun hu => cl385 p28 hu
    let p30 := fun hu => cl416 a0 hu
    let p31 := of_not_ne (fun hu => cl154 p29 p30 hu)
    let p32 := fun hu => cl429 p31 hu
    let p33 := of_not_ne (fun hu => cl158 hu p1 p32)
    let p34 := fun hu => cl310 hu p33
    let p35 := fun hu => cl308 hu a0
    let p36 := of_not_ne (fun hu => cl50 p34 p35 hu)
    let p37 := fun hu => cl306 p36 hu
    let p38 := of_not_ne (fun hu => cl126 hu p0 p37)
    let p39 := fun hu => cl274 hu p38
    let p40 := fun hu => cl278 hu a0
    let p41 := of_not_ne (fun hu => cl38 p39 p40 hu)
    let p42 := fun hu => cl719 hu
    let p43 := of_not_ne (fun hu => cl735 hu)
    let p44 := fun hu => cl729 hu
    let p45 := of_not_ne (fun hu => cl446 p43 p37 p44 hu)
    let p46 := fun hu => cl221 p45 hu
    let p47 := of_not_ne (fun hu => cl74 p42 p46 hu)
    cl273 p41 p47
  have cl739 : col 32 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl738 hu
    let p1 := fun hu => cl684 hu
    cl130 a0 p0 p1
  have cl740 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl217 a0 hu
    cl739 p0
  have cl742 : col 9 = 0 → False := fun a0 =>
    let p0 := fun hu => cl277 a0 hu
    cl739 p0
  have cl745 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl376 a0 hu
    cl739 p0
  have cl751 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl735 hu)
    let p1 := fun hu => cl742 hu
    let p2 := fun hu => cl272 hu a0
    let p3 := of_not_ne (fun hu => cl38 p1 p2 hu)
    let p4 := fun hu => cl276 p3 hu
    let p5 := fun hu => cl729 hu
    let p6 := fun hu => cl221 hu a0
    cl446 p0 p4 p5 p6
  have cl753 : col 18 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl719 hu
    let p1 := fun hu => cl751 hu
    cl74 p0 p1 a0
  have cl755 : col 28 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl711 hu)
    let p1 := fun hu => cl751 hu
    let p2 := fun hu => cl740 hu
    cl535 p0 p1 p2 a0
  have cl756 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl213 a0 hu
    cl753 p0
  have cl760 : col 41 = 0 → False := fun a0 =>
    let p0 := fun hu => cl397 hu a0
    cl755 p0
  have cl761 : col 3 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl740 hu
    let p1 := fun hu => cl756 hu
    cl14 p0 a0 p1
  have cl763 : col 41 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl760 hu
    let p1 := fun hu => cl648 hu
    cl166 p0 a0 p1
  have cl764 : col 30 = 1 → False := fun a0 =>
    let p0 := fun hu => cl215 hu a0
    cl761 p0
  have cl765 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl380 a0 hu
    cl763 p0
  have cl767 : col 30 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl720 hu
    let p1 := fun hu => cl764 hu
    cl122 p0 p1 a0
  have cl768 : col 22 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl745 hu
    let p1 := fun hu => cl765 hu
    cl90 p0 p1 a0
  have cl770 : False := 
    let p0 := of_not_ne (fun hu => cl768 hu)
    let p1 := of_not_ne (fun hu => cl767 hu)
    cl375 p0 p1
  exact cl770
