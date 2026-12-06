import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27527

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

end PEqualNP.Outside.L_lib_27527

open PEqualNP.Outside.L_lib_27527 in
theorem PEqualNP.Outside.L_lib_27527 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 5), (0, 13), (0, 16), (0, 19), (1, 13), (1, 17), (1, 19), (1, 37), (2, 10), (2, 15), (2, 21), (2, 34), (3, 4), (3, 18), (3, 32), (3, 33), (4, 14), (4, 20), (4, 30), (5, 20), (5, 22), (6, 8), (6, 11), (6, 22), (6, 28), (7, 11), (7, 24), (7, 43), (8, 24), (8, 40), (9, 24), (9, 38), (9, 42), (10, 13), (10, 16), (10, 25), (11, 27), (11, 40), (12, 23), (12, 31), (12, 42), (12, 43), (13, 15), (14, 18), (14, 26), (14, 35), (15, 37), (15, 39), (16, 22), (17, 30), (17, 33), (17, 39), (18, 21), (18, 34), (19, 20), (19, 30), (20, 26), (21, 33), (21, 39), (22, 25), (22, 35), (22, 38), (23, 24), (23, 40), (24, 26), (24, 27), (24, 29), (24, 31), (24, 41), (25, 34), (27, 28), (28, 38), (28, 41), (29, 42), (29, 43), (30, 32), (31, 36), (32, 37), (32, 39), (33, 37), (34, 35), (36, 38), (36, 41), (36, 42), (40, 43)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 7) (col0 24) (col0 n)
  have h : ∀ e ∈ [(0, 5), (0, 13), (0, 16), (0, 19), (1, 13), (1, 17), (1, 19), (1, 37), (2, 10), (2, 15), (2, 21), (2, 34), (3, 4), (3, 18), (3, 32), (3, 33), (4, 14), (4, 20), (4, 30), (5, 20), (5, 22), (6, 8), (6, 11), (6, 22), (6, 28), (7, 11), (7, 24), (7, 43), (8, 24), (8, 40), (9, 24), (9, 38), (9, 42), (10, 13), (10, 16), (10, 25), (11, 27), (11, 40), (12, 23), (12, 31), (12, 42), (12, 43), (13, 15), (14, 18), (14, 26), (14, 35), (15, 37), (15, 39), (16, 22), (17, 30), (17, 33), (17, 39), (18, 21), (18, 34), (19, 20), (19, 30), (20, 26), (21, 33), (21, 39), (22, 25), (22, 35), (22, 38), (23, 24), (23, 40), (24, 26), (24, 27), (24, 29), (24, 31), (24, 41), (25, 34), (27, 28), (28, 38), (28, 41), (29, 42), (29, 43), (30, 32), (31, 36), (32, 37), (32, 39), (33, 37), (34, 35), (36, 38), (36, 41), (36, 42), (40, 43)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 7) (col0 24) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 7 = 0 := perm_left (col0 7) (col0 24)
  have cv0 : col 24 = 1 := perm_right (col0 7) (col0 24) h_uv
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
  have ⟨e81, h⟩ := peel h
  have ⟨e82, h⟩ := peel h
  have ⟨e83, h⟩ := peel h
  have e84 := (peel h).1
  have cl0 : col 7 ≠ 0 → False := fun h => h cu0
  have cl1 : col 24 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl4 : col 0 = 0 → col 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl11 : col 2 = 0 → col 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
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
  have cl60 : col 14 = 0 → col 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl64 : col 15 = 0 → col 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl72 : col 17 = 0 → col 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl89 : col 21 = 1 → col 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl123 : col 30 = 0 → col 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl137 : col 33 = 1 → col 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl174 : col 43 ≠ 0 → col 43 ≠ 1 → col 43 ≠ 2 → False := fun h0 h1 h2 => fc (col 43) h0 h1 h2
  have cl178 : col 0 = 0 → col 5 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl180 : col 0 = 2 → col 5 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl181 : col 0 = 0 → col 13 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl182 : col 0 = 1 → col 13 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl183 : col 0 = 2 → col 13 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl184 : col 0 = 0 → col 16 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl186 : col 0 = 2 → col 16 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl187 : col 0 = 0 → col 19 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl188 : col 0 = 1 → col 19 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl189 : col 0 = 2 → col 19 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl190 : col 1 = 0 → col 13 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl191 : col 1 = 1 → col 13 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl192 : col 1 = 2 → col 13 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl193 : col 1 = 0 → col 17 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl194 : col 1 = 1 → col 17 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl195 : col 1 = 2 → col 17 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl196 : col 1 = 0 → col 19 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl197 : col 1 = 1 → col 19 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl198 : col 1 = 2 → col 19 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl199 : col 1 = 0 → col 37 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl200 : col 1 = 1 → col 37 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl201 : col 1 = 2 → col 37 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl202 : col 2 = 0 → col 10 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl203 : col 2 = 1 → col 10 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl204 : col 2 = 2 → col 10 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl205 : col 2 = 0 → col 15 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl206 : col 2 = 1 → col 15 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl207 : col 2 = 2 → col 15 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl208 : col 2 = 0 → col 21 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl209 : col 2 = 1 → col 21 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl210 : col 2 = 2 → col 21 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl211 : col 2 = 0 → col 34 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl212 : col 2 = 1 → col 34 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl213 : col 2 = 2 → col 34 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl214 : col 3 = 0 → col 4 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl215 : col 3 = 1 → col 4 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl216 : col 3 = 2 → col 4 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl217 : col 3 = 0 → col 18 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl218 : col 3 = 1 → col 18 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl219 : col 3 = 2 → col 18 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl220 : col 3 = 0 → col 32 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl221 : col 3 = 1 → col 32 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl222 : col 3 = 2 → col 32 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl223 : col 3 = 0 → col 33 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl224 : col 3 = 1 → col 33 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl225 : col 3 = 2 → col 33 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl226 : col 4 = 0 → col 14 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl227 : col 4 = 1 → col 14 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl228 : col 4 = 2 → col 14 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl229 : col 4 = 0 → col 20 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl230 : col 4 = 1 → col 20 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl231 : col 4 = 2 → col 20 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl232 : col 4 = 0 → col 30 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl233 : col 4 = 1 → col 30 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl234 : col 4 = 2 → col 30 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl235 : col 5 = 0 → col 20 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl237 : col 5 = 2 → col 20 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl239 : col 5 = 1 → col 22 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl241 : col 6 = 0 → col 8 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl243 : col 6 = 2 → col 8 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl245 : col 6 = 1 → col 11 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl246 : col 6 = 2 → col 11 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl247 : col 6 = 0 → col 22 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl249 : col 6 = 2 → col 22 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl250 : col 6 = 0 → col 28 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl251 : col 6 = 1 → col 28 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl252 : col 6 = 2 → col 28 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl253 : col 7 = 0 → col 11 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl259 : col 7 = 0 → col 43 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl263 : col 8 = 1 → col 24 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl265 : col 8 = 0 → col 40 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl267 : col 8 = 2 → col 40 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl269 : col 9 = 1 → col 24 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl271 : col 9 = 0 → col 38 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl273 : col 9 = 2 → col 38 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl274 : col 9 = 0 → col 42 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl276 : col 9 = 2 → col 42 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl277 : col 10 = 0 → col 13 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl278 : col 10 = 1 → col 13 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl279 : col 10 = 2 → col 13 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl280 : col 10 = 0 → col 16 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl282 : col 10 = 2 → col 16 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl283 : col 10 = 0 → col 25 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl285 : col 10 = 2 → col 25 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl288 : col 11 = 2 → col 27 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl290 : col 11 = 1 → col 40 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl291 : col 11 = 2 → col 40 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl292 : col 12 = 0 → col 23 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl294 : col 12 = 2 → col 23 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl295 : col 12 = 0 → col 31 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl297 : col 12 = 2 → col 31 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl298 : col 12 = 0 → col 42 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl299 : col 12 = 1 → col 42 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl300 : col 12 = 2 → col 42 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl302 : col 12 = 1 → col 43 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl303 : col 12 = 2 → col 43 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl304 : col 13 = 0 → col 15 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl305 : col 13 = 1 → col 15 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl306 : col 13 = 2 → col 15 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl307 : col 14 = 0 → col 18 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl308 : col 14 = 1 → col 18 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl309 : col 14 = 2 → col 18 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl310 : col 14 = 0 → col 26 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl312 : col 14 = 2 → col 26 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl313 : col 14 = 0 → col 35 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl315 : col 14 = 2 → col 35 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl316 : col 15 = 0 → col 37 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl317 : col 15 = 1 → col 37 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl318 : col 15 = 2 → col 37 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl319 : col 15 = 0 → col 39 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl320 : col 15 = 1 → col 39 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl321 : col 15 = 2 → col 39 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl323 : col 16 = 1 → col 22 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl325 : col 17 = 0 → col 30 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl326 : col 17 = 1 → col 30 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl327 : col 17 = 2 → col 30 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl328 : col 17 = 0 → col 33 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl329 : col 17 = 1 → col 33 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl330 : col 17 = 2 → col 33 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl331 : col 17 = 0 → col 39 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl332 : col 17 = 1 → col 39 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl333 : col 17 = 2 → col 39 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl334 : col 18 = 0 → col 21 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl335 : col 18 = 1 → col 21 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl336 : col 18 = 2 → col 21 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl337 : col 18 = 0 → col 34 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl338 : col 18 = 1 → col 34 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl339 : col 18 = 2 → col 34 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl340 : col 19 = 0 → col 20 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl341 : col 19 = 1 → col 20 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl342 : col 19 = 2 → col 20 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl343 : col 19 = 0 → col 30 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl344 : col 19 = 1 → col 30 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl345 : col 19 = 2 → col 30 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl346 : col 20 = 0 → col 26 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl348 : col 20 = 2 → col 26 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl349 : col 21 = 0 → col 33 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl350 : col 21 = 1 → col 33 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl351 : col 21 = 2 → col 33 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl352 : col 21 = 0 → col 39 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl353 : col 21 = 1 → col 39 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl354 : col 21 = 2 → col 39 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl356 : col 22 = 1 → col 25 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl359 : col 22 = 1 → col 35 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl361 : col 22 = 0 → col 38 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl363 : col 22 = 2 → col 38 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl365 : col 23 = 1 → col 24 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl367 : col 23 = 0 → col 40 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl369 : col 23 = 2 → col 40 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl371 : col 24 = 1 → col 26 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl374 : col 24 = 1 → col 27 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl377 : col 24 = 1 → col 29 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl380 : col 24 = 1 → col 31 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl383 : col 24 = 1 → col 41 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl385 : col 25 = 0 → col 34 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl387 : col 25 = 2 → col 34 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl388 : col 27 = 0 → col 28 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl392 : col 28 = 1 → col 38 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl393 : col 28 = 2 → col 38 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl394 : col 28 = 0 → col 41 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl396 : col 28 = 2 → col 41 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl397 : col 29 = 0 → col 42 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl402 : col 29 = 2 → col 43 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl403 : col 30 = 0 → col 32 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl404 : col 30 = 1 → col 32 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl405 : col 30 = 2 → col 32 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl406 : col 31 = 0 → col 36 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl408 : col 31 = 2 → col 36 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl409 : col 32 = 0 → col 37 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl410 : col 32 = 1 → col 37 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl411 : col 32 = 2 → col 37 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl412 : col 32 = 0 → col 39 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl413 : col 32 = 1 → col 39 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl414 : col 32 = 2 → col 39 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl415 : col 33 = 0 → col 37 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl416 : col 33 = 1 → col 37 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl417 : col 33 = 2 → col 37 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl418 : col 34 = 0 → col 35 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl420 : col 34 = 2 → col 35 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl421 : col 36 = 0 → col 38 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl422 : col 36 = 1 → col 38 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl423 : col 36 = 2 → col 38 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl424 : col 36 = 0 → col 41 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl426 : col 36 = 2 → col 41 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl428 : col 36 = 1 → col 42 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl429 : col 36 = 2 → col 42 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl431 : col 40 = 1 → col 43 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl432 : col 40 = 2 → col 43 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl437 : col 11 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl253 p0 a0
  have cl438 : col 43 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl259 p0 a0
  have cl439 : col 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl263 a0 p0
  have cl440 : col 9 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl269 a0 p0
  have cl441 : col 23 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl365 a0 p0
  have cl442 : col 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl371 p0 a0
  have cl443 : col 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl374 p0 a0
  have cl444 : col 29 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl377 p0 a0
  have cl445 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl380 p0 a0
  have cl446 : col 41 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl383 p0 a0
  have cl447 : col 33 = 1 → col 18 ≠ 1 → col 14 ≠ 2 → col 1 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl224 hu a0
    let p1 := fun hu => cl350 hu a0
    let p2 := fun hu => cl354 hu a4
    let p3 := of_not_ne (fun hu => cl86 hu p1 p2)
    let p4 := fun hu => cl334 hu p3
    let p5 := of_not_ne (fun hu => cl74 p4 a1 hu)
    let p6 := fun hu => cl219 hu p5
    let p7 := of_not_ne (fun hu => cl14 hu p0 p6)
    let p8 := fun hu => cl214 p7 hu
    let p9 := fun hu => cl329 hu a0
    let p10 := fun hu => cl333 hu a4
    let p11 := of_not_ne (fun hu => cl70 hu p9 p10)
    let p12 := fun hu => cl325 p11 hu
    let p13 := fun hu => cl220 p7 hu
    let p14 := fun hu => cl414 hu a4
    let p15 := of_not_ne (fun hu => cl130 p13 hu p14)
    let p16 := fun hu => cl404 hu p15
    let p17 := of_not_ne (fun hu => cl122 p12 p16 hu)
    let p18 := fun hu => cl234 hu p17
    let p19 := of_not_ne (fun hu => cl18 p8 hu p18)
    let p20 := fun hu => cl227 p19 hu
    let p21 := of_not_ne (fun hu => cl58 hu p20 a2)
    let p22 := fun hu => cl310 p21 hu
    let p23 := fun hu => cl442 hu
    let p24 := fun hu => cl193 hu p11
    let p25 := of_not_ne (fun hu => cl6 p24 hu a3)
    let p26 := fun hu => cl197 p25 hu
    let p27 := fun hu => cl345 hu p17
    let p28 := of_not_ne (fun hu => cl78 hu p26 p27)
    let p29 := fun hu => cl340 p28 hu
    let p30 := fun hu => cl230 p19 hu
    let p31 := of_not_ne (fun hu => cl82 p29 p30 hu)
    let p32 := fun hu => cl348 p31 hu
    cl106 p22 p23 p32
  have cl448 : col 0 = 2 → col 13 ≠ 0 → col 2 ≠ 1 → col 15 ≠ 2 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl183 a0 hu
    let p1 := of_not_ne (fun hu => cl54 a1 hu p0)
    let p2 := fun hu => cl305 p1 hu
    let p3 := of_not_ne (fun hu => cl62 hu p2 a3)
    let p4 := fun hu => cl205 hu p3
    let p5 := fun hu => cl186 a0 hu
    let p6 := of_not_ne (fun hu => cl66 hu a4 p5)
    let p7 := fun hu => cl280 hu p6
    let p8 := fun hu => cl278 hu p1
    let p9 := of_not_ne (fun hu => cl42 p7 p8 hu)
    let p10 := fun hu => cl204 hu p9
    cl10 p4 a2 p10
  have cl449 : col 30 = 0 → col 3 ≠ 0 → col 18 ≠ 1 → col 14 ≠ 2 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl403 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a4)
    let p2 := fun hu => cl221 hu p1
    let p3 := of_not_ne (fun hu => cl14 a1 p2 hu)
    let p4 := fun hu => cl219 p3 hu
    let p5 := of_not_ne (fun hu => cl74 hu a2 p4)
    let p6 := fun hu => cl307 hu p5
    let p7 := fun hu => cl232 hu a0
    let p8 := fun hu => cl216 p3 hu
    let p9 := of_not_ne (fun hu => cl18 p7 hu p8)
    let p10 := fun hu => cl227 p9 hu
    cl58 p6 p10 a3
  have cl450 : col 34 = 1 → col 14 ≠ 2 → col 37 = 2 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl338 hu a0
    let p1 := fun hu => cl201 hu a2
    let p2 := fun hu => cl447 hu p0 a1 p1 a3
    let p3 := fun hu => cl417 hu a2
    let p4 := of_not_ne (fun hu => cl134 hu p2 p3)
    let p5 := fun hu => cl328 hu p4
    let p6 := fun hu => cl333 hu a3
    let p7 := of_not_ne (fun hu => cl70 p5 hu p6)
    let p8 := fun hu => cl194 hu p7
    let p9 := of_not_ne (fun hu => cl6 hu p8 p1)
    let p10 := fun hu => cl196 p9 hu
    let p11 := fun hu => cl223 hu p4
    let p12 := fun hu => cl411 hu a2
    let p13 := fun hu => cl449 hu p11 p0 a1 p12
    let p14 := fun hu => cl326 p7 hu
    let p15 := of_not_ne (fun hu => cl122 p13 p14 hu)
    let p16 := fun hu => cl345 hu p15
    let p17 := of_not_ne (fun hu => cl78 p10 hu p16)
    let p18 := fun hu => cl341 p17 hu
    let p19 := fun hu => cl188 hu p17
    let p20 := fun hu => cl190 p9 hu
    let p21 := fun hu => cl212 hu a0
    let p22 := fun hu => cl318 hu a2
    let p23 := fun hu => cl323 hu a4
    let p24 := fun hu => cl448 hu p20 p21 p22 p23
    let p25 := of_not_ne (fun hu => cl2 hu p19 p24)
    let p26 := fun hu => cl178 p25 hu
    let p27 := fun hu => cl239 hu a4
    let p28 := of_not_ne (fun hu => cl22 p26 p27 hu)
    let p29 := fun hu => cl237 p28 hu
    let p30 := of_not_ne (fun hu => cl82 hu p18 p29)
    let p31 := fun hu => cl229 hu p30
    let p32 := fun hu => cl234 hu p15
    let p33 := of_not_ne (fun hu => cl18 p31 hu p32)
    let p34 := fun hu => cl227 p33 hu
    let p35 := of_not_ne (fun hu => cl58 hu p34 a1)
    let p36 := fun hu => cl307 p35 hu
    let p37 := fun hu => cl215 hu p33
    let p38 := of_not_ne (fun hu => cl14 p11 p37 hu)
    let p39 := fun hu => cl219 p38 hu
    cl74 p36 p0 p39
  have cl451 : col 18 = 1 → col 30 = 2 → col 14 ≠ 2 → col 37 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl335 a0 hu
    let p1 := fun hu => cl354 hu a4
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl349 p2 hu
    let p4 := fun hu => cl417 hu a3
    let p5 := of_not_ne (fun hu => cl134 p3 hu p4)
    let p6 := fun hu => cl329 hu p5
    let p7 := fun hu => cl327 hu a1
    let p8 := of_not_ne (fun hu => cl70 hu p6 p7)
    let p9 := fun hu => cl193 hu p8
    let p10 := fun hu => cl201 hu a3
    let p11 := of_not_ne (fun hu => cl6 p9 hu p10)
    let p12 := fun hu => cl308 hu a0
    let p13 := of_not_ne (fun hu => cl58 hu p12 a2)
    let p14 := fun hu => cl226 hu p13
    let p15 := fun hu => cl234 hu a1
    let p16 := of_not_ne (fun hu => cl18 p14 hu p15)
    let p17 := fun hu => cl230 p16 hu
    let p18 := fun hu => cl310 p13 hu
    let p19 := fun hu => cl442 hu
    let p20 := of_not_ne (fun hu => cl106 p18 p19 hu)
    let p21 := fun hu => cl348 hu p20
    let p22 := of_not_ne (fun hu => cl82 hu p17 p21)
    let p23 := fun hu => cl340 hu p22
    let p24 := fun hu => cl345 hu a1
    let p25 := of_not_ne (fun hu => cl78 p23 hu p24)
    cl197 p11 p25
  have cl452 : col 30 = 2 → col 35 = 2 → col 37 = 2 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl315 hu a1
    let p1 := fun hu => cl451 hu a0 p0 a2 a3
    let p2 := fun hu => cl201 hu a2
    let p3 := fun hu => cl447 hu p1 p0 p2 a3
    let p4 := fun hu => cl417 hu a2
    let p5 := of_not_ne (fun hu => cl134 hu p3 p4)
    let p6 := fun hu => cl328 hu p5
    let p7 := fun hu => cl327 hu a0
    let p8 := of_not_ne (fun hu => cl70 p6 hu p7)
    let p9 := fun hu => cl194 hu p8
    let p10 := of_not_ne (fun hu => cl6 hu p9 p2)
    let p11 := fun hu => cl196 p10 hu
    let p12 := fun hu => cl345 hu a0
    let p13 := of_not_ne (fun hu => cl78 p11 hu p12)
    let p14 := fun hu => cl188 hu p13
    let p15 := fun hu => cl190 p10 hu
    let p16 := fun hu => cl349 hu p5
    let p17 := fun hu => cl354 hu a3
    let p18 := of_not_ne (fun hu => cl86 p16 hu p17)
    let p19 := fun hu => cl209 hu p18
    let p20 := fun hu => cl318 hu a2
    let p21 := fun hu => cl323 hu a4
    let p22 := fun hu => cl448 hu p15 p19 p20 p21
    let p23 := of_not_ne (fun hu => cl2 hu p14 p22)
    let p24 := fun hu => cl178 p23 hu
    let p25 := fun hu => cl239 hu a4
    let p26 := fun hu => cl223 hu p5
    let p27 := fun hu => cl450 hu p0 a2 a3 a4
    let p28 := fun hu => cl420 hu a1
    let p29 := of_not_ne (fun hu => cl138 hu p27 p28)
    let p30 := fun hu => cl337 hu p29
    let p31 := of_not_ne (fun hu => cl74 p30 p1 hu)
    let p32 := fun hu => cl219 hu p31
    let p33 := of_not_ne (fun hu => cl14 p26 hu p32)
    let p34 := fun hu => cl215 p33 hu
    let p35 := fun hu => cl234 hu a0
    let p36 := of_not_ne (fun hu => cl18 hu p34 p35)
    let p37 := fun hu => cl229 p36 hu
    let p38 := fun hu => cl341 p13 hu
    let p39 := of_not_ne (fun hu => cl82 p37 p38 hu)
    let p40 := fun hu => cl237 hu p39
    cl22 p24 p25 p40
  have cl453 : col 18 ≠ 1 → col 30 ≠ 2 → col 14 ≠ 2 → col 37 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl201 hu a3
    let p1 := fun hu => cl447 hu a0 a2 p0 a4
    let p2 := fun hu => cl417 hu a3
    let p3 := of_not_ne (fun hu => cl134 hu p1 p2)
    let p4 := fun hu => cl328 hu p3
    let p5 := fun hu => cl333 hu a4
    let p6 := of_not_ne (fun hu => cl70 p4 hu p5)
    let p7 := fun hu => cl223 hu p3
    let p8 := fun hu => cl411 hu a3
    let p9 := fun hu => cl449 hu p7 a0 a2 p8
    let p10 := of_not_ne (fun hu => cl122 p9 hu a1)
    cl326 p6 p10
  have cl454 : col 35 = 2 → col 37 = 2 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl452 hu a0 a1 a2 a3
    let p1 := fun hu => cl315 hu a0
    let p2 := of_not_ne (fun hu => cl453 hu p0 p1 a1 a2)
    let p3 := fun hu => cl335 p2 hu
    let p4 := fun hu => cl354 hu a2
    let p5 := of_not_ne (fun hu => cl86 hu p3 p4)
    let p6 := fun hu => cl349 p5 hu
    let p7 := fun hu => cl417 hu a1
    let p8 := of_not_ne (fun hu => cl134 p6 hu p7)
    let p9 := fun hu => cl329 hu p8
    let p10 := fun hu => cl333 hu a2
    let p11 := of_not_ne (fun hu => cl70 hu p9 p10)
    let p12 := fun hu => cl325 p11 hu
    let p13 := of_not_ne (fun hu => cl122 p12 hu p0)
    let p14 := fun hu => cl404 p13 hu
    let p15 := fun hu => cl411 hu a1
    let p16 := of_not_ne (fun hu => cl130 hu p14 p15)
    let p17 := fun hu => cl220 hu p16
    let p18 := fun hu => cl218 hu p2
    let p19 := fun hu => cl308 hu p2
    let p20 := of_not_ne (fun hu => cl58 hu p19 p1)
    let p21 := fun hu => cl226 hu p20
    let p22 := fun hu => cl233 hu p13
    let p23 := of_not_ne (fun hu => cl18 p21 p22 hu)
    let p24 := fun hu => cl216 hu p23
    cl14 p17 p18 p24
  have cl455 : col 18 = 1 → col 34 ≠ 0 → col 33 ≠ 2 → col 1 ≠ 2 → col 39 = 2 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl335 a0 hu
    let p1 := fun hu => cl354 hu a4
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl349 p2 hu
    let p4 := of_not_ne (fun hu => cl134 p3 hu a2)
    let p5 := fun hu => cl329 hu p4
    let p6 := fun hu => cl333 hu a4
    let p7 := of_not_ne (fun hu => cl70 hu p5 p6)
    let p8 := fun hu => cl193 hu p7
    let p9 := of_not_ne (fun hu => cl6 p8 hu a3)
    let p10 := fun hu => cl208 hu p2
    let p11 := fun hu => cl338 a0 hu
    let p12 := of_not_ne (fun hu => cl138 a1 p11 hu)
    let p13 := fun hu => cl213 hu p12
    let p14 := of_not_ne (fun hu => cl10 p10 hu p13)
    let p15 := fun hu => cl206 p14 hu
    let p16 := fun hu => cl321 hu a4
    let p17 := of_not_ne (fun hu => cl62 hu p15 p16)
    let p18 := fun hu => cl304 hu p17
    let p19 := fun hu => cl387 hu p12
    let p20 := of_not_ne (fun hu => cl102 hu a5 p19)
    let p21 := fun hu => cl283 hu p20
    let p22 := fun hu => cl203 p14 hu
    let p23 := of_not_ne (fun hu => cl42 p21 p22 hu)
    let p24 := fun hu => cl279 p23 hu
    let p25 := of_not_ne (fun hu => cl54 p18 hu p24)
    cl191 p9 p25
  have cl456 : col 30 ≠ 2 → col 37 = 2 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl239 hu a3
    let p1 := fun hu => cl442 hu
    let p2 := fun hu => cl359 a3 hu
    let p3 := fun hu => cl454 hu a1 a2 a3
    let p4 := of_not_ne (fun hu => cl142 hu p2 p3)
    let p5 := fun hu => cl418 hu p4
    let p6 := fun hu => cl417 hu a1
    let p7 := fun hu => cl201 hu a1
    let p8 := fun hu => cl356 a3 hu
    let p9 := fun hu => cl455 hu p5 p6 p7 a2 p8
    let p10 := of_not_ne (fun hu => cl453 p9 a0 hu a1 a2)
    let p11 := fun hu => cl312 p10 hu
    let p12 := of_not_ne (fun hu => cl106 hu p1 p11)
    let p13 := fun hu => cl346 hu p12
    let p14 := fun hu => cl309 p10 hu
    let p15 := of_not_ne (fun hu => cl74 hu p9 p14)
    let p16 := fun hu => cl334 p15 hu
    let p17 := fun hu => cl354 hu a2
    let p18 := of_not_ne (fun hu => cl86 p16 hu p17)
    let p19 := fun hu => cl350 p18 hu
    let p20 := of_not_ne (fun hu => cl134 hu p19 p6)
    let p21 := fun hu => cl328 hu p20
    let p22 := fun hu => cl333 hu a2
    let p23 := of_not_ne (fun hu => cl70 p21 hu p22)
    let p24 := fun hu => cl326 p23 hu
    let p25 := of_not_ne (fun hu => cl122 hu p24 a0)
    let p26 := fun hu => cl232 hu p25
    let p27 := fun hu => cl228 hu p10
    let p28 := of_not_ne (fun hu => cl18 p26 hu p27)
    let p29 := fun hu => cl230 p28 hu
    let p30 := of_not_ne (fun hu => cl82 p13 p29 hu)
    let p31 := fun hu => cl237 hu p30
    let p32 := of_not_ne (fun hu => cl22 hu p0 p31)
    let p33 := fun hu => cl178 hu p32
    let p34 := fun hu => cl194 hu p23
    let p35 := of_not_ne (fun hu => cl6 hu p34 p7)
    let p36 := fun hu => cl196 p35 hu
    let p37 := fun hu => cl342 hu p30
    let p38 := of_not_ne (fun hu => cl78 p36 hu p37)
    let p39 := fun hu => cl188 hu p38
    let p40 := fun hu => cl190 p35 hu
    let p41 := fun hu => cl209 hu p18
    let p42 := fun hu => cl318 hu a1
    let p43 := fun hu => cl323 hu a3
    let p44 := fun hu => cl448 hu p40 p41 p42 p43
    cl2 p33 p39 p44
  have cl457 : col 20 = 0 → col 4 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl229 hu a0
    let p1 := of_not_ne (fun hu => cl18 p0 hu a1)
    let p2 := fun hu => cl227 p1 hu
    let p3 := fun hu => cl346 a0 hu
    let p4 := fun hu => cl442 hu
    let p5 := of_not_ne (fun hu => cl106 p3 p4 hu)
    let p6 := fun hu => cl312 hu p5
    cl58 a2 p2 p6
  have cl458 : col 33 = 0 → col 37 = 2 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl328 hu a0
    let p1 := fun hu => cl333 hu a2
    let p2 := of_not_ne (fun hu => cl70 p0 hu p1)
    let p3 := fun hu => cl194 hu p2
    let p4 := fun hu => cl201 hu a1
    let p5 := of_not_ne (fun hu => cl6 hu p3 p4)
    let p6 := fun hu => cl196 p5 hu
    let p7 := of_not_ne (fun hu => cl456 hu a1 a2 a3)
    let p8 := fun hu => cl345 hu p7
    let p9 := of_not_ne (fun hu => cl78 p6 hu p8)
    let p10 := fun hu => cl188 hu p9
    let p11 := fun hu => cl190 p5 hu
    let p12 := fun hu => cl349 hu a0
    let p13 := fun hu => cl354 hu a2
    let p14 := of_not_ne (fun hu => cl86 p12 hu p13)
    let p15 := fun hu => cl209 hu p14
    let p16 := fun hu => cl318 hu a1
    let p17 := fun hu => cl323 hu a3
    let p18 := fun hu => cl448 hu p11 p15 p16 p17
    let p19 := of_not_ne (fun hu => cl2 hu p10 p18)
    let p20 := fun hu => cl178 p19 hu
    let p21 := fun hu => cl239 hu a3
    let p22 := fun hu => cl234 hu p7
    let p23 := fun hu => cl359 a3 hu
    let p24 := fun hu => cl454 hu a1 a2 a3
    let p25 := of_not_ne (fun hu => cl142 hu p23 p24)
    let p26 := fun hu => cl313 hu p25
    let p27 := fun hu => cl457 hu p22 p26
    let p28 := fun hu => cl341 p9 hu
    let p29 := of_not_ne (fun hu => cl82 p27 p28 hu)
    let p30 := fun hu => cl237 hu p29
    cl22 p20 p21 p30
  have cl459 : col 37 = 2 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl458 hu a0 a1 a2
    let p1 := fun hu => cl417 hu a0
    let p2 := of_not_ne (fun hu => cl134 p0 hu p1)
    let p3 := fun hu => cl359 a2 hu
    let p4 := fun hu => cl454 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => cl142 hu p3 p4)
    let p6 := fun hu => cl418 hu p5
    let p7 := fun hu => cl201 hu a0
    let p8 := fun hu => cl356 a2 hu
    let p9 := fun hu => cl455 hu p6 p1 p7 a1 p8
    let p10 := of_not_ne (fun hu => cl447 p2 p9 hu p7 a1)
    let p11 := fun hu => cl350 hu p2
    let p12 := fun hu => cl354 hu a1
    let p13 := of_not_ne (fun hu => cl86 hu p11 p12)
    let p14 := fun hu => cl334 hu p13
    let p15 := of_not_ne (fun hu => cl74 p14 p9 hu)
    cl309 p10 p15
  have cl460 : col 14 = 2 → col 1 ≠ 2 → col 33 = 1 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl350 hu a2
    let p1 := fun hu => cl354 hu a3
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl334 hu p2
    let p4 := fun hu => cl359 a4 hu
    let p5 := fun hu => cl315 a0 hu
    let p6 := of_not_ne (fun hu => cl142 hu p4 p5)
    let p7 := fun hu => cl418 hu p6
    let p8 := fun hu => cl137 a2 hu
    let p9 := fun hu => cl356 a4 hu
    let p10 := fun hu => cl455 hu p7 p8 a1 a3 p9
    let p11 := fun hu => cl309 a0 hu
    cl74 p3 p10 p11
  have cl461 : col 1 ≠ 2 → col 33 = 1 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl329 hu a1
    let p1 := fun hu => cl333 hu a2
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl193 hu p2
    let p4 := of_not_ne (fun hu => cl6 p3 hu a0)
    let p5 := fun hu => cl197 p4 hu
    let p6 := fun hu => cl325 p2 hu
    let p7 := fun hu => cl416 a1 hu
    let p8 := fun hu => cl459 hu a2 a3
    let p9 := of_not_ne (fun hu => cl150 hu p7 p8)
    let p10 := fun hu => cl409 hu p9
    let p11 := fun hu => cl414 hu a2
    let p12 := of_not_ne (fun hu => cl130 p10 hu p11)
    let p13 := fun hu => cl404 hu p12
    let p14 := of_not_ne (fun hu => cl122 p6 p13 hu)
    let p15 := fun hu => cl345 hu p14
    let p16 := of_not_ne (fun hu => cl78 hu p5 p15)
    let p17 := fun hu => cl340 p16 hu
    let p18 := fun hu => cl460 hu a0 a1 a2 a3
    let p19 := of_not_ne (fun hu => cl447 a1 hu p18 a0 a2)
    let p20 := fun hu => cl308 hu p19
    let p21 := of_not_ne (fun hu => cl58 hu p20 p18)
    let p22 := fun hu => cl226 hu p21
    let p23 := fun hu => cl234 hu p14
    let p24 := of_not_ne (fun hu => cl18 p22 hu p23)
    let p25 := fun hu => cl230 p24 hu
    let p26 := fun hu => cl310 p21 hu
    let p27 := fun hu => cl442 hu
    let p28 := of_not_ne (fun hu => cl106 p26 p27 hu)
    let p29 := fun hu => cl348 hu p28
    cl82 p17 p25 p29
  have cl462 : col 20 = 0 → col 0 ≠ 0 → col 19 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl340 hu a0
    let p1 := of_not_ne (fun hu => cl78 p0 hu a2)
    let p2 := fun hu => cl188 hu p1
    let p3 := fun hu => cl235 hu a0
    let p4 := of_not_ne (fun hu => cl22 p3 a3 hu)
    let p5 := fun hu => cl180 hu p4
    cl2 a1 p2 p5
  have cl463 : col 4 = 0 → col 14 ≠ 2 → col 18 ≠ 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl226 a0 hu
    let p1 := of_not_ne (fun hu => cl58 p0 hu a1)
    let p2 := fun hu => cl308 p1 hu
    let p3 := fun hu => cl214 hu a0
    let p4 := of_not_ne (fun hu => cl14 p3 a3 hu)
    let p5 := fun hu => cl219 p4 hu
    cl74 a2 p2 p5
  have cl464 : col 14 ≠ 2 → col 20 ≠ 0 → col 4 ≠ 2 → col 18 ≠ 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl463 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl18 p0 hu a2)
    let p2 := fun hu => cl227 p1 hu
    let p3 := of_not_ne (fun hu => cl58 hu p2 a0)
    let p4 := fun hu => cl310 p3 hu
    let p5 := fun hu => cl442 hu
    let p6 := fun hu => cl230 p1 hu
    let p7 := of_not_ne (fun hu => cl82 a1 p6 hu)
    let p8 := fun hu => cl348 p7 hu
    cl106 p4 p5 p8
  have cl465 : col 33 = 1 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl359 a2 hu
    let p1 := fun hu => cl416 a0 hu
    let p2 := fun hu => cl459 hu a1 a2
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := fun hu => cl316 hu p3
    let p5 := fun hu => cl321 hu a1
    let p6 := of_not_ne (fun hu => cl62 p4 hu p5)
    let p7 := fun hu => cl305 hu p6
    let p8 := of_not_ne (fun hu => cl461 hu a0 a1 a2)
    let p9 := fun hu => cl192 p8 hu
    let p10 := of_not_ne (fun hu => cl54 hu p7 p9)
    let p11 := fun hu => cl181 hu p10
    let p12 := fun hu => cl198 p8 hu
    let p13 := fun hu => cl239 hu a2
    let p14 := fun hu => cl462 hu p11 p12 p13
    let p15 := fun hu => cl329 hu a0
    let p16 := fun hu => cl333 hu a1
    let p17 := of_not_ne (fun hu => cl70 hu p15 p16)
    let p18 := fun hu => cl325 p17 hu
    let p19 := fun hu => cl409 hu p3
    let p20 := fun hu => cl414 hu a1
    let p21 := of_not_ne (fun hu => cl130 p19 hu p20)
    let p22 := fun hu => cl404 hu p21
    let p23 := of_not_ne (fun hu => cl122 p18 p22 hu)
    let p24 := fun hu => cl234 hu p23
    let p25 := fun hu => cl350 hu a0
    let p26 := fun hu => cl354 hu a1
    let p27 := of_not_ne (fun hu => cl86 hu p25 p26)
    let p28 := fun hu => cl334 hu p27
    let p29 := fun hu => cl224 hu a0
    let p30 := of_not_ne (fun hu => cl464 hu p14 p24 p28 p29)
    let p31 := fun hu => cl315 p30 hu
    let p32 := of_not_ne (fun hu => cl142 hu p0 p31)
    let p33 := fun hu => cl418 hu p32
    let p34 := fun hu => cl309 p30 hu
    let p35 := of_not_ne (fun hu => cl74 p28 hu p34)
    let p36 := fun hu => cl338 p35 hu
    let p37 := fun hu => cl208 hu p27
    let p38 := fun hu => cl206 hu p6
    let p39 := of_not_ne (fun hu => cl10 p37 p38 hu)
    let p40 := fun hu => cl213 p39 hu
    cl138 p33 p36 p40
  have cl466 : col 18 = 1 → col 34 ≠ 0 → col 3 ≠ 2 → col 37 ≠ 2 → col 32 ≠ 2 → col 21 ≠ 2 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl335 a0 hu
    let p1 := of_not_ne (fun hu => cl86 hu p0 a5)
    let p2 := fun hu => cl208 hu p1
    let p3 := fun hu => cl338 a0 hu
    let p4 := of_not_ne (fun hu => cl138 a1 p3 hu)
    let p5 := fun hu => cl213 hu p4
    let p6 := of_not_ne (fun hu => cl10 p2 hu p5)
    let p7 := fun hu => cl206 p6 hu
    let p8 := of_not_ne (fun hu => cl62 hu p7 a6)
    let p9 := fun hu => cl218 hu a0
    let p10 := of_not_ne (fun hu => cl14 hu p9 a2)
    let p11 := fun hu => cl220 p10 hu
    let p12 := of_not_ne (fun hu => cl130 p11 hu a4)
    let p13 := fun hu => cl410 p12 hu
    let p14 := of_not_ne (fun hu => cl150 hu p13 a3)
    cl316 p8 p14
  have cl467 : col 0 = 1 → col 19 ≠ 2 → col 13 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl188 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu p0 a1)
    let p2 := fun hu => cl196 hu p1
    let p3 := fun hu => cl182 a0 hu
    let p4 := of_not_ne (fun hu => cl54 a2 p3 hu)
    let p5 := fun hu => cl192 hu p4
    cl6 p2 a3 p5
  have cl468 : col 19 ≠ 2 → col 0 ≠ 2 → col 13 ≠ 0 → col 1 ≠ 1 → col 20 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl467 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => cl2 hu p0 a1)
    let p2 := fun hu => cl187 p1 hu
    let p3 := of_not_ne (fun hu => cl78 p2 hu a0)
    let p4 := fun hu => cl341 p3 hu
    let p5 := fun hu => cl178 p1 hu
    let p6 := of_not_ne (fun hu => cl22 p5 a5 hu)
    let p7 := fun hu => cl237 p6 hu
    cl82 a4 p4 p7
  have cl469 : col 14 = 2 → col 3 ≠ 2 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl359 a3 hu
    let p1 := fun hu => cl315 a0 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl418 hu p2
    let p4 := fun hu => cl459 hu a2 a3
    let p5 := fun hu => cl414 hu a2
    let p6 := fun hu => cl354 hu a2
    let p7 := fun hu => cl321 hu a2
    let p8 := fun hu => cl466 hu p3 a1 p4 p5 p6 p7
    let p9 := fun hu => cl309 a0 hu
    let p10 := of_not_ne (fun hu => cl74 hu p8 p9)
    let p11 := fun hu => cl217 hu p10
    let p12 := of_not_ne (fun hu => cl14 p11 hu a1)
    let p13 := fun hu => cl221 p12 hu
    let p14 := of_not_ne (fun hu => cl130 hu p13 p5)
    let p15 := fun hu => cl409 p14 hu
    let p16 := of_not_ne (fun hu => cl150 p15 hu p4)
    let p17 := fun hu => cl200 hu p16
    let p18 := fun hu => cl317 hu p16
    let p19 := of_not_ne (fun hu => cl62 hu p18 p7)
    let p20 := fun hu => cl304 hu p19
    let p21 := fun hu => cl334 p10 hu
    let p22 := of_not_ne (fun hu => cl86 p21 hu p6)
    let p23 := fun hu => cl209 hu p22
    let p24 := fun hu => cl323 hu a3
    let p25 := fun hu => cl448 hu p20 p23 p7 p24
    let p26 := fun hu => cl228 hu a0
    let p27 := fun hu => cl60 hu a0
    let p28 := fun hu => cl457 hu p26 p27
    let p29 := fun hu => cl239 hu a3
    let p30 := of_not_ne (fun hu => cl468 hu p25 p20 p17 p28 p29)
    let p31 := fun hu => cl198 hu p30
    let p32 := of_not_ne (fun hu => cl6 hu p17 p31)
    let p33 := fun hu => cl193 p32 hu
    let p34 := fun hu => cl215 p12 hu
    let p35 := of_not_ne (fun hu => cl18 hu p34 p26)
    let p36 := fun hu => cl232 p35 hu
    let p37 := fun hu => cl345 p30 hu
    let p38 := of_not_ne (fun hu => cl122 p36 hu p37)
    let p39 := fun hu => cl326 hu p38
    let p40 := fun hu => cl333 hu a2
    cl70 p33 p39 p40
  have cl470 : col 19 = 2 → col 30 ≠ 0 → col 1 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl198 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu a2 p0)
    let p2 := fun hu => cl193 p1 hu
    let p3 := fun hu => cl345 a0 hu
    let p4 := of_not_ne (fun hu => cl122 a1 hu p3)
    let p5 := fun hu => cl326 hu p4
    cl70 p2 p5 a3
  have cl471 : col 0 = 2 → col 18 ≠ 1 → col 13 ≠ 0 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl356 a4 hu
    let p1 := fun hu => cl323 hu a4
    let p2 := fun hu => cl186 a0 hu
    let p3 := of_not_ne (fun hu => cl66 hu p1 p2)
    let p4 := fun hu => cl280 hu p3
    let p5 := fun hu => cl321 hu a3
    let p6 := of_not_ne (fun hu => cl448 a0 a2 hu p5 p1)
    let p7 := fun hu => cl203 p6 hu
    let p8 := of_not_ne (fun hu => cl42 p4 p7 hu)
    let p9 := fun hu => cl285 p8 hu
    let p10 := of_not_ne (fun hu => cl102 hu p0 p9)
    let p11 := fun hu => cl385 p10 hu
    let p12 := fun hu => cl212 p6 hu
    let p13 := fun hu => cl209 p6 hu
    let p14 := fun hu => cl354 hu a3
    let p15 := of_not_ne (fun hu => cl86 hu p13 p14)
    let p16 := fun hu => cl334 hu p15
    let p17 := of_not_ne (fun hu => cl74 p16 a1 hu)
    let p18 := fun hu => cl339 p17 hu
    cl138 p11 p12 p18
  have cl472 : col 15 = 0 → col 3 ≠ 2 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl316 a0 hu
    let p1 := fun hu => cl459 hu a2 a3
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl410 hu p2
    let p4 := fun hu => cl414 hu a2
    let p5 := of_not_ne (fun hu => cl130 hu p3 p4)
    let p6 := fun hu => cl403 hu p5
    let p7 := fun hu => cl200 hu p2
    let p8 := fun hu => cl333 hu a2
    let p9 := fun hu => cl470 hu p6 p7 p8
    let p10 := fun hu => cl220 hu p5
    let p11 := of_not_ne (fun hu => cl14 p10 hu a1)
    let p12 := fun hu => cl218 p11 hu
    let p13 := fun hu => cl304 hu a0
    let p14 := fun hu => cl471 hu p12 p13 a2 a3
    let p15 := fun hu => cl239 hu a3
    let p16 := of_not_ne (fun hu => cl468 p9 p14 p13 p7 hu p15)
    let p17 := fun hu => cl229 hu p16
    let p18 := fun hu => cl215 p11 hu
    let p19 := of_not_ne (fun hu => cl18 p17 p18 hu)
    let p20 := fun hu => cl467 hu p9 p13 p7
    let p21 := of_not_ne (fun hu => cl2 hu p20 p14)
    let p22 := fun hu => cl187 p21 hu
    let p23 := of_not_ne (fun hu => cl78 p22 hu p9)
    let p24 := fun hu => cl344 p23 hu
    let p25 := of_not_ne (fun hu => cl122 p6 p24 hu)
    cl234 p19 p25
  have cl473 : col 20 ≠ 0 → col 19 ≠ 2 → col 18 ≠ 0 → col 30 ≠ 1 → col 3 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl464 a5 a0 hu a2 a4)
    let p1 := fun hu => cl234 p0 hu
    let p2 := of_not_ne (fun hu => cl122 hu a3 p1)
    let p3 := fun hu => cl343 hu p2
    let p4 := fun hu => cl231 p0 hu
    let p5 := of_not_ne (fun hu => cl82 a0 hu p4)
    let p6 := fun hu => cl341 hu p5
    cl78 p3 p6 a1
  have cl474 : col 19 ≠ 2 → col 18 ≠ 0 → col 30 ≠ 1 → col 3 ≠ 1 → col 1 ≠ 0 → col 13 ≠ 1 → col 14 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl473 hu a0 a1 a2 a3 a6)
    let p1 := fun hu => cl340 hu p0
    let p2 := of_not_ne (fun hu => cl78 p1 hu a0)
    let p3 := fun hu => cl197 hu p2
    let p4 := of_not_ne (fun hu => cl6 a4 p3 hu)
    let p5 := of_not_ne (fun hu => cl462 p0 hu a0 a7)
    let p6 := fun hu => cl181 p5 hu
    let p7 := of_not_ne (fun hu => cl54 p6 a5 hu)
    cl192 p4 p7
  have cl475 : col 3 ≠ 2 → col 39 = 2 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl472 hu a0 a1 a2
    let p1 := fun hu => cl321 hu a1
    let p2 := of_not_ne (fun hu => cl62 p0 hu p1)
    let p3 := fun hu => cl317 p2 hu
    let p4 := fun hu => cl459 hu a1 a2
    let p5 := of_not_ne (fun hu => cl150 hu p3 p4)
    let p6 := fun hu => cl409 hu p5
    let p7 := fun hu => cl414 hu a1
    let p8 := of_not_ne (fun hu => cl130 p6 hu p7)
    let p9 := fun hu => cl404 hu p8
    let p10 := fun hu => cl221 hu p8
    let p11 := of_not_ne (fun hu => cl14 hu p10 a0)
    let p12 := fun hu => cl217 p11 hu
    let p13 := fun hu => cl199 hu p5
    let p14 := fun hu => cl305 hu p2
    let p15 := fun hu => cl469 hu a0 a1 a2
    let p16 := fun hu => cl239 hu a2
    let p17 := of_not_ne (fun hu => cl474 hu p12 p9 p10 p13 p14 p15 p16)
    let p18 := fun hu => cl345 p17 hu
    let p19 := of_not_ne (fun hu => cl122 hu p9 p18)
    let p20 := fun hu => cl325 hu p19
    let p21 := fun hu => cl198 hu p17
    let p22 := of_not_ne (fun hu => cl6 p13 hu p21)
    let p23 := fun hu => cl194 p22 hu
    let p24 := fun hu => cl333 hu a1
    cl70 p20 p23 p24
  have cl476 : col 39 = 2 → col 22 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl465 hu a0 a1
    let p1 := of_not_ne (fun hu => cl475 hu a0 a1)
    let p2 := fun hu => cl225 p1 hu
    let p3 := of_not_ne (fun hu => cl134 hu p0 p2)
    let p4 := fun hu => cl415 p3 hu
    let p5 := fun hu => cl459 hu a0 a1
    let p6 := of_not_ne (fun hu => cl150 p4 hu p5)
    let p7 := fun hu => cl317 hu p6
    let p8 := fun hu => cl321 hu a0
    let p9 := of_not_ne (fun hu => cl62 hu p7 p8)
    let p10 := fun hu => cl304 hu p9
    let p11 := fun hu => cl349 hu p3
    let p12 := fun hu => cl354 hu a0
    let p13 := of_not_ne (fun hu => cl86 p11 hu p12)
    let p14 := fun hu => cl209 hu p13
    let p15 := fun hu => cl323 hu a1
    let p16 := fun hu => cl448 hu p10 p14 p8 p15
    let p17 := fun hu => cl328 hu p3
    let p18 := fun hu => cl333 hu a0
    let p19 := of_not_ne (fun hu => cl70 p17 hu p18)
    let p20 := fun hu => cl194 hu p19
    let p21 := fun hu => cl216 p1 hu
    let p22 := fun hu => cl335 hu p13
    let p23 := fun hu => cl219 p1 hu
    let p24 := of_not_ne (fun hu => cl74 hu p22 p23)
    let p25 := fun hu => cl307 hu p24
    let p26 := fun hu => cl457 hu p21 p25
    let p27 := fun hu => cl239 hu a1
    let p28 := of_not_ne (fun hu => cl468 hu p16 p10 p20 p26 p27)
    let p29 := fun hu => cl410 hu p6
    let p30 := fun hu => cl414 hu a0
    let p31 := of_not_ne (fun hu => cl130 hu p29 p30)
    let p32 := fun hu => cl403 hu p31
    cl470 p28 p32 p20 p18
  have cl477 : col 17 = 2 → col 1 ≠ 1 → col 30 ≠ 0 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl195 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu a1 p0)
    let p2 := fun hu => cl196 p1 hu
    let p3 := fun hu => cl327 a0 hu
    let p4 := of_not_ne (fun hu => cl122 a2 hu p3)
    let p5 := fun hu => cl344 hu p4
    cl78 p2 p5 a3
  have cl478 : col 1 ≠ 1 → col 17 ≠ 1 → col 37 ≠ 0 → col 30 ≠ 0 → col 33 ≠ 2 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl477 hu a0 a3 a5
    let p1 := of_not_ne (fun hu => cl70 hu a1 p0)
    let p2 := fun hu => cl328 p1 hu
    let p3 := of_not_ne (fun hu => cl134 p2 hu a4)
    let p4 := fun hu => cl416 p3 hu
    let p5 := fun hu => cl193 hu p1
    let p6 := of_not_ne (fun hu => cl6 p5 a0 hu)
    let p7 := fun hu => cl201 p6 hu
    cl150 a2 p4 p7
  have cl479 : col 18 = 0 → col 10 ≠ 2 → col 2 ≠ 0 → col 21 ≠ 1 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl334 a0 hu
    let p1 := of_not_ne (fun hu => cl86 p0 a3 hu)
    let p2 := fun hu => cl210 hu p1
    let p3 := of_not_ne (fun hu => cl10 a2 hu p2)
    let p4 := fun hu => cl203 p3 hu
    let p5 := of_not_ne (fun hu => cl42 hu p4 a1)
    let p6 := fun hu => cl283 p5 hu
    let p7 := fun hu => cl337 a0 hu
    let p8 := fun hu => cl212 p3 hu
    let p9 := of_not_ne (fun hu => cl138 p7 p8 hu)
    let p10 := fun hu => cl387 hu p9
    cl102 p6 a4 p10
  have cl480 : col 3 = 2 → col 32 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl356 a3 hu
    let p1 := fun hu => cl359 a3 hu
    let p2 := fun hu => cl222 a0 hu
    let p3 := of_not_ne (fun hu => cl130 hu a1 p2)
    let p4 := fun hu => cl412 p3 hu
    let p5 := fun hu => cl476 hu a3
    let p6 := of_not_ne (fun hu => cl158 p4 hu p5)
    let p7 := fun hu => cl332 hu p6
    let p8 := fun hu => cl409 p3 hu
    let p9 := fun hu => cl403 hu p3
    let p10 := fun hu => cl225 a0 hu
    let p11 := of_not_ne (fun hu => cl478 hu p7 p8 p9 p10 a2)
    let p12 := fun hu => cl197 p11 hu
    let p13 := of_not_ne (fun hu => cl78 hu p12 a2)
    let p14 := fun hu => cl340 p13 hu
    let p15 := fun hu => cl216 a0 hu
    let p16 := fun hu => cl320 hu p6
    let p17 := fun hu => cl200 p11 hu
    let p18 := of_not_ne (fun hu => cl150 p8 p17 hu)
    let p19 := fun hu => cl318 hu p18
    let p20 := of_not_ne (fun hu => cl62 hu p16 p19)
    let p21 := fun hu => cl304 hu p20
    let p22 := fun hu => cl191 p11 hu
    let p23 := of_not_ne (fun hu => cl54 p21 p22 hu)
    let p24 := fun hu => cl279 hu p23
    let p25 := fun hu => cl205 hu p20
    let p26 := fun hu => cl353 hu p6
    let p27 := fun hu => cl479 hu p24 p25 p26 p0
    let p28 := fun hu => cl17 hu a0
    let p29 := of_not_ne (fun hu => cl464 hu p14 p15 p27 p28)
    let p30 := fun hu => cl315 p29 hu
    let p31 := of_not_ne (fun hu => cl142 hu p1 p30)
    let p32 := fun hu => cl418 hu p31
    let p33 := fun hu => cl219 a0 hu
    let p34 := of_not_ne (fun hu => cl74 p27 hu p33)
    let p35 := fun hu => cl338 p34 hu
    let p36 := of_not_ne (fun hu => cl138 p32 p35 hu)
    let p37 := fun hu => cl387 hu p36
    let p38 := of_not_ne (fun hu => cl102 hu p0 p37)
    let p39 := fun hu => cl283 hu p38
    let p40 := fun hu => cl213 hu p36
    let p41 := of_not_ne (fun hu => cl10 p25 hu p40)
    let p42 := fun hu => cl203 p41 hu
    cl42 p39 p42 p24
  have cl481 : col 37 = 2 → col 18 ≠ 0 → col 21 ≠ 1 → col 3 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl411 hu a0
    let p1 := of_not_ne (fun hu => cl130 hu a4 p0)
    let p2 := fun hu => cl220 hu p1
    let p3 := of_not_ne (fun hu => cl14 p2 hu a3)
    let p4 := fun hu => cl224 p3 hu
    let p5 := fun hu => cl417 hu a0
    let p6 := of_not_ne (fun hu => cl134 hu p4 p5)
    let p7 := fun hu => cl349 hu p6
    let p8 := fun hu => cl218 p3 hu
    let p9 := of_not_ne (fun hu => cl74 a1 p8 hu)
    let p10 := fun hu => cl336 p9 hu
    cl86 p7 a2 p10
  have cl482 : col 33 = 0 → col 18 ≠ 0 → col 21 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl223 hu a0
    let p1 := of_not_ne (fun hu => cl14 p0 hu a3)
    let p2 := fun hu => cl218 p1 hu
    let p3 := fun hu => cl349 hu a0
    let p4 := of_not_ne (fun hu => cl86 p3 a2 hu)
    let p5 := fun hu => cl336 hu p4
    cl74 a1 p2 p5
  have cl483 : col 20 = 0 → col 30 ≠ 0 → col 3 ≠ 2 → col 32 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl340 hu a0
    let p1 := of_not_ne (fun hu => cl78 p0 hu a4)
    let p2 := fun hu => cl344 p1 hu
    let p3 := of_not_ne (fun hu => cl122 a1 p2 hu)
    let p4 := fun hu => cl405 p3 hu
    let p5 := of_not_ne (fun hu => cl130 hu a3 p4)
    let p6 := fun hu => cl220 hu p5
    let p7 := fun hu => cl229 hu a0
    let p8 := fun hu => cl234 hu p3
    let p9 := of_not_ne (fun hu => cl18 p7 hu p8)
    let p10 := fun hu => cl215 hu p9
    cl14 p6 p10 a2
  have cl484 : col 2 = 1 → col 10 ≠ 0 → col 30 ≠ 0 → col 21 ≠ 2 → col 15 ≠ 2 → col 37 ≠ 2 → col 18 ≠ 0 → col 3 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl356 a8 hu
    let p1 := fun hu => cl203 a0 hu
    let p2 := of_not_ne (fun hu => cl42 a1 p1 hu)
    let p3 := fun hu => cl285 p2 hu
    let p4 := of_not_ne (fun hu => cl102 hu p0 p3)
    let p5 := fun hu => cl385 p4 hu
    let p6 := fun hu => cl212 a0 hu
    let p7 := of_not_ne (fun hu => cl138 p5 p6 hu)
    let p8 := fun hu => cl339 hu p7
    let p9 := of_not_ne (fun hu => cl74 a6 hu p8)
    let p10 := fun hu => cl218 hu p9
    let p11 := of_not_ne (fun hu => cl14 hu p10 a7)
    let p12 := fun hu => cl214 p11 hu
    let p13 := fun hu => cl359 a8 hu
    let p14 := fun hu => cl420 p7 hu
    let p15 := of_not_ne (fun hu => cl142 hu p13 p14)
    let p16 := fun hu => cl313 hu p15
    let p17 := fun hu => cl308 hu p9
    let p18 := of_not_ne (fun hu => cl58 p16 p17 hu)
    let p19 := fun hu => cl228 hu p18
    let p20 := of_not_ne (fun hu => cl18 p12 hu p19)
    let p21 := of_not_ne (fun hu => cl466 p9 p5 a7 a5 hu a3 a4)
    let p22 := fun hu => cl405 hu p21
    let p23 := of_not_ne (fun hu => cl122 a2 hu p22)
    cl233 p20 p23
  have cl485 : col 15 = 0 → col 33 ≠ 0 → col 37 ≠ 2 → col 18 ≠ 0 → col 17 ≠ 1 → col 32 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl304 hu a0
    let p1 := fun hu => cl316 a0 hu
    let p2 := of_not_ne (fun hu => cl150 p1 hu a2)
    let p3 := fun hu => cl200 hu p2
    let p4 := fun hu => cl416 hu p2
    let p5 := of_not_ne (fun hu => cl134 a1 p4 hu)
    let p6 := fun hu => cl330 hu p5
    let p7 := of_not_ne (fun hu => cl70 hu a4 p6)
    let p8 := fun hu => cl325 p7 hu
    let p9 := fun hu => cl480 hu a5 a6 a7
    let p10 := fun hu => cl483 hu p8 p9 a5 a6
    let p11 := fun hu => cl239 hu a7
    let p12 := of_not_ne (fun hu => cl468 a6 hu p0 p3 p10 p11)
    let p13 := fun hu => cl64 a0 hu
    let p14 := fun hu => cl323 hu a7
    let p15 := of_not_ne (fun hu => cl448 p12 p0 hu p13 p14)
    let p16 := fun hu => cl351 hu p5
    let p17 := of_not_ne (fun hu => cl484 p15 hu p8 p16 p13 a2 a3 p9 a7)
    let p18 := fun hu => cl186 p12 hu
    let p19 := of_not_ne (fun hu => cl66 hu p14 p18)
    cl280 p17 p19
  have cl486 : col 34 = 2 → col 30 ≠ 0 → col 18 ≠ 0 → col 3 ≠ 2 → col 32 ≠ 1 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl339 hu a0
    let p1 := of_not_ne (fun hu => cl74 a2 hu p0)
    let p2 := fun hu => cl218 hu p1
    let p3 := of_not_ne (fun hu => cl14 hu p2 a3)
    let p4 := fun hu => cl214 p3 hu
    let p5 := fun hu => cl420 a0 hu
    let p6 := of_not_ne (fun hu => cl142 hu a5 p5)
    let p7 := fun hu => cl313 hu p6
    let p8 := fun hu => cl308 hu p1
    let p9 := of_not_ne (fun hu => cl58 p7 p8 hu)
    let p10 := fun hu => cl228 hu p9
    let p11 := of_not_ne (fun hu => cl18 p4 hu p10)
    let p12 := fun hu => cl233 p11 hu
    let p13 := fun hu => cl220 p3 hu
    let p14 := of_not_ne (fun hu => cl130 p13 a4 hu)
    let p15 := fun hu => cl405 hu p14
    cl122 a1 p12 p15
  have cl487 : col 10 = 0 → col 20 ≠ 0 → col 13 ≠ 2 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := fun hu => cl323 hu a4
    let p2 := of_not_ne (fun hu => cl66 p0 p1 hu)
    let p3 := fun hu => cl186 hu p2
    let p4 := fun hu => cl277 a0 hu
    let p5 := of_not_ne (fun hu => cl54 p4 hu a2)
    let p6 := fun hu => cl191 hu p5
    let p7 := fun hu => cl239 hu a4
    cl468 a3 p3 p4 p6 a1 p7
  have cl488 : col 2 = 0 → col 34 ≠ 2 → col 18 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl211 a0 hu
    let p1 := of_not_ne (fun hu => cl138 p0 hu a1)
    let p2 := fun hu => cl338 hu p1
    let p3 := fun hu => cl208 a0 hu
    let p4 := of_not_ne (fun hu => cl86 p3 a3 hu)
    let p5 := fun hu => cl336 hu p4
    cl74 a2 p2 p5
  have cl489 : col 30 ≠ 0 → col 13 ≠ 2 → col 2 ≠ 2 → col 18 ≠ 0 → col 21 ≠ 1 → col 32 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl480 hu a5 a6 a7
    let p1 := fun hu => cl359 a7 hu
    let p2 := fun hu => cl486 hu a0 a3 p0 a5 p1
    let p3 := fun hu => cl488 hu p2 a3 a4
    let p4 := of_not_ne (fun hu => cl10 p3 hu a2)
    let p5 := fun hu => cl212 p4 hu
    let p6 := of_not_ne (fun hu => cl138 hu p5 p2)
    let p7 := fun hu => cl385 hu p6
    let p8 := fun hu => cl356 a7 hu
    let p9 := fun hu => cl483 hu a0 p0 a5 a6
    let p10 := fun hu => cl487 hu p9 a1 a6 a7
    let p11 := fun hu => cl203 p4 hu
    let p12 := of_not_ne (fun hu => cl42 p10 p11 hu)
    let p13 := fun hu => cl285 p12 hu
    cl102 p7 p8 p13
  have cl490 : col 18 ≠ 0 → col 39 = 1 → col 32 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl353 hu a1
    let p1 := fun hu => cl480 hu a2 a3 a4
    let p2 := fun hu => cl482 hu a0 p0 p1
    let p3 := fun hu => cl481 hu a0 p0 p1 a2
    let p4 := fun hu => cl332 hu a1
    let p5 := fun hu => cl485 hu p2 p3 a0 p4 a2 a3 a4
    let p6 := fun hu => cl320 hu a1
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl306 hu p7
    let p9 := fun hu => cl207 hu p7
    let p10 := of_not_ne (fun hu => cl489 hu p8 p9 a0 p0 a2 a3 a4)
    let p11 := fun hu => cl343 hu p10
    let p12 := of_not_ne (fun hu => cl78 p11 hu a3)
    let p13 := fun hu => cl197 hu p12
    let p14 := fun hu => cl325 hu p10
    let p15 := of_not_ne (fun hu => cl70 p14 p4 hu)
    let p16 := fun hu => cl195 hu p15
    let p17 := of_not_ne (fun hu => cl6 hu p13 p16)
    let p18 := fun hu => cl199 p17 hu
    let p19 := fun hu => cl330 p15 hu
    let p20 := of_not_ne (fun hu => cl134 p2 hu p19)
    let p21 := fun hu => cl416 p20 hu
    cl150 p18 p21 p3
  have cl491 : col 30 = 0 → col 1 ≠ 2 → col 4 ≠ 1 → col 18 = 0 → col 21 ≠ 1 → col 15 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl343 hu a0
    let p1 := of_not_ne (fun hu => cl78 p0 hu a6)
    let p2 := fun hu => cl197 hu p1
    let p3 := of_not_ne (fun hu => cl6 hu p2 a1)
    let p4 := fun hu => cl190 p3 hu
    let p5 := fun hu => cl341 p1 hu
    let p6 := fun hu => cl232 hu a0
    let p7 := of_not_ne (fun hu => cl18 p6 a2 hu)
    let p8 := fun hu => cl231 p7 hu
    let p9 := of_not_ne (fun hu => cl82 hu p5 p8)
    let p10 := fun hu => cl239 hu a7
    let p11 := of_not_ne (fun hu => cl462 p9 hu a6 p10)
    let p12 := fun hu => cl184 p11 hu
    let p13 := fun hu => cl323 hu a7
    let p14 := of_not_ne (fun hu => cl66 p12 p13 hu)
    let p15 := fun hu => cl282 hu p14
    let p16 := fun hu => cl356 a7 hu
    let p17 := of_not_ne (fun hu => cl479 a3 p15 hu a4 p16)
    let p18 := fun hu => cl202 p17 hu
    let p19 := of_not_ne (fun hu => cl42 p18 hu p15)
    let p20 := fun hu => cl278 p19 hu
    let p21 := fun hu => cl205 p17 hu
    let p22 := of_not_ne (fun hu => cl62 p21 a5 hu)
    let p23 := fun hu => cl306 hu p22
    cl54 p4 p20 p23
  have cl492 : col 39 = 1 → col 32 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl490 hu a0 a1 a2 a3)
    let p1 := fun hu => cl320 hu a0
    let p2 := fun hu => cl217 hu p0
    let p3 := fun hu => cl480 hu a1 a2 a3
    let p4 := of_not_ne (fun hu => cl14 p2 hu p3)
    let p5 := fun hu => cl224 p4 hu
    let p6 := fun hu => cl334 p0 hu
    let p7 := fun hu => cl353 hu a0
    let p8 := of_not_ne (fun hu => cl86 p6 p7 hu)
    let p9 := fun hu => cl351 p8 hu
    let p10 := of_not_ne (fun hu => cl134 hu p5 p9)
    let p11 := fun hu => cl415 p10 hu
    let p12 := fun hu => cl328 hu p10
    let p13 := fun hu => cl332 hu a0
    let p14 := of_not_ne (fun hu => cl70 p12 p13 hu)
    let p15 := fun hu => cl195 hu p14
    let p16 := fun hu => cl215 p4 hu
    let p17 := fun hu => cl491 hu p15 p16 p0 p7 p1 a2 a3
    let p18 := of_not_ne (fun hu => cl477 p14 hu p17 a2)
    let p19 := fun hu => cl200 p18 hu
    let p20 := of_not_ne (fun hu => cl150 p11 p19 hu)
    let p21 := fun hu => cl318 hu p20
    let p22 := of_not_ne (fun hu => cl62 hu p1 p21)
    let p23 := fun hu => cl205 hu p22
    let p24 := fun hu => cl356 a3 hu
    let p25 := of_not_ne (fun hu => cl479 p0 hu p23 p7 p24)
    let p26 := fun hu => cl304 hu p22
    let p27 := fun hu => cl191 p18 hu
    let p28 := of_not_ne (fun hu => cl54 p26 p27 hu)
    cl279 p25 p28
  have cl493 : col 30 ≠ 0 → col 32 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl492 hu a1 a2 a3
    let p1 := fun hu => cl476 hu a3
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl319 hu p2
    let p4 := fun hu => cl331 hu p2
    let p5 := fun hu => cl412 hu p2
    let p6 := of_not_ne (fun hu => cl130 p5 a1 hu)
    let p7 := fun hu => cl405 hu p6
    let p8 := of_not_ne (fun hu => cl122 a0 hu p7)
    let p9 := fun hu => cl326 hu p8
    let p10 := of_not_ne (fun hu => cl70 p4 p9 hu)
    let p11 := of_not_ne (fun hu => cl477 p10 hu a0 a2)
    let p12 := fun hu => cl200 p11 hu
    let p13 := fun hu => cl411 p6 hu
    let p14 := of_not_ne (fun hu => cl150 hu p12 p13)
    let p15 := fun hu => cl415 hu p14
    let p16 := fun hu => cl330 p10 hu
    let p17 := of_not_ne (fun hu => cl134 p15 hu p16)
    let p18 := fun hu => cl224 hu p17
    let p19 := fun hu => cl480 hu a1 a2 a3
    let p20 := of_not_ne (fun hu => cl14 hu p18 p19)
    let p21 := fun hu => cl217 p20 hu
    let p22 := fun hu => cl359 a3 hu
    let p23 := fun hu => cl486 hu a0 p21 p19 a1 p22
    let p24 := fun hu => cl350 hu p17
    let p25 := fun hu => cl488 hu p23 p21 p24
    let p26 := fun hu => cl352 hu p2
    let p27 := of_not_ne (fun hu => cl86 p26 p24 hu)
    let p28 := fun hu => cl210 hu p27
    let p29 := of_not_ne (fun hu => cl10 p25 hu p28)
    let p30 := fun hu => cl206 p29 hu
    let p31 := of_not_ne (fun hu => cl489 a0 hu p28 p21 p24 a1 a2 a3)
    let p32 := fun hu => cl306 p31 hu
    cl62 p3 p30 p32
  have cl494 : col 33 = 1 → col 1 ≠ 1 → col 37 ≠ 2 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl416 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu p0 a2)
    let p2 := fun hu => cl199 hu p1
    let p3 := fun hu => cl329 hu a0
    let p4 := of_not_ne (fun hu => cl70 a3 p3 hu)
    let p5 := fun hu => cl195 hu p4
    cl6 p2 a1 p5
  have cl495 : col 17 = 2 → col 18 ≠ 0 → col 32 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl493 hu a2 a3 a4)
    let p1 := fun hu => cl343 hu p0
    let p2 := of_not_ne (fun hu => cl78 p1 hu a3)
    let p3 := fun hu => cl341 p2 hu
    let p4 := fun hu => cl232 hu p0
    let p5 := fun hu => cl197 hu p2
    let p6 := fun hu => cl403 p0 hu
    let p7 := of_not_ne (fun hu => cl130 p6 a2 hu)
    let p8 := fun hu => cl411 p7 hu
    let p9 := fun hu => cl72 hu a0
    let p10 := fun hu => cl494 hu p5 p8 p9
    let p11 := fun hu => cl330 a0 hu
    let p12 := of_not_ne (fun hu => cl134 hu p10 p11)
    let p13 := fun hu => cl223 hu p12
    let p14 := fun hu => cl480 hu a2 a3 a4
    let p15 := of_not_ne (fun hu => cl14 p13 hu p14)
    let p16 := fun hu => cl215 p15 hu
    let p17 := of_not_ne (fun hu => cl18 p4 p16 hu)
    let p18 := fun hu => cl231 p17 hu
    let p19 := of_not_ne (fun hu => cl82 hu p3 p18)
    let p20 := fun hu => cl239 hu a4
    let p21 := of_not_ne (fun hu => cl462 p19 hu a3 p20)
    let p22 := fun hu => cl184 p21 hu
    let p23 := fun hu => cl323 hu a4
    let p24 := of_not_ne (fun hu => cl482 p12 a1 hu p14)
    let p25 := fun hu => cl209 hu p24
    let p26 := fun hu => cl492 hu a2 a3 a4
    let p27 := fun hu => cl333 a0 hu
    let p28 := of_not_ne (fun hu => cl158 hu p26 p27)
    let p29 := fun hu => cl319 hu p28
    let p30 := fun hu => cl195 hu a0
    let p31 := of_not_ne (fun hu => cl6 hu p5 p30)
    let p32 := fun hu => cl199 p31 hu
    let p33 := of_not_ne (fun hu => cl150 p32 hu p8)
    let p34 := fun hu => cl317 hu p33
    let p35 := of_not_ne (fun hu => cl62 p29 p34 hu)
    let p36 := fun hu => cl207 hu p35
    let p37 := of_not_ne (fun hu => cl10 hu p25 p36)
    let p38 := fun hu => cl202 p37 hu
    let p39 := fun hu => cl190 p31 hu
    let p40 := fun hu => cl306 hu p35
    let p41 := of_not_ne (fun hu => cl54 p39 hu p40)
    let p42 := fun hu => cl278 hu p41
    let p43 := of_not_ne (fun hu => cl42 p38 p42 hu)
    let p44 := fun hu => cl282 p43 hu
    cl66 p22 p23 p44
  have cl496 : col 33 = 0 → col 18 ≠ 0 → col 32 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl480 hu a2 a3 a4
    let p1 := of_not_ne (fun hu => cl482 a0 a1 hu p0)
    let p2 := fun hu => cl209 hu p1
    let p3 := fun hu => cl492 hu a2 a3 a4
    let p4 := fun hu => cl476 hu a4
    let p5 := of_not_ne (fun hu => cl158 hu p3 p4)
    let p6 := fun hu => cl319 hu p5
    let p7 := fun hu => cl415 a0 hu
    let p8 := of_not_ne (fun hu => cl493 hu a2 a3 a4)
    let p9 := fun hu => cl403 p8 hu
    let p10 := of_not_ne (fun hu => cl130 p9 a2 hu)
    let p11 := fun hu => cl411 p10 hu
    let p12 := of_not_ne (fun hu => cl150 p7 hu p11)
    let p13 := fun hu => cl317 hu p12
    let p14 := of_not_ne (fun hu => cl62 p6 p13 hu)
    let p15 := fun hu => cl207 hu p14
    let p16 := of_not_ne (fun hu => cl10 hu p2 p15)
    let p17 := fun hu => cl202 p16 hu
    let p18 := fun hu => cl343 hu p8
    let p19 := of_not_ne (fun hu => cl78 p18 hu a3)
    let p20 := fun hu => cl341 p19 hu
    let p21 := fun hu => cl232 hu p8
    let p22 := fun hu => cl223 hu a0
    let p23 := of_not_ne (fun hu => cl14 p22 hu p0)
    let p24 := fun hu => cl215 p23 hu
    let p25 := of_not_ne (fun hu => cl18 p21 p24 hu)
    let p26 := fun hu => cl231 p25 hu
    let p27 := of_not_ne (fun hu => cl82 hu p20 p26)
    let p28 := fun hu => cl239 hu a4
    let p29 := of_not_ne (fun hu => cl462 p27 hu a3 p28)
    let p30 := fun hu => cl181 p29 hu
    let p31 := fun hu => cl306 hu p14
    let p32 := of_not_ne (fun hu => cl54 p30 hu p31)
    let p33 := fun hu => cl278 hu p32
    let p34 := fun hu => cl184 p29 hu
    let p35 := fun hu => cl323 hu a4
    let p36 := of_not_ne (fun hu => cl66 p34 p35 hu)
    let p37 := fun hu => cl282 hu p36
    cl42 p17 p33 p37
  have cl497 : col 0 = 0 → col 10 ≠ 0 → col 13 ≠ 2 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl181 a0 hu
    let p1 := of_not_ne (fun hu => cl54 p0 hu a2)
    let p2 := fun hu => cl278 hu p1
    let p3 := fun hu => cl184 a0 hu
    let p4 := of_not_ne (fun hu => cl66 p3 a3 hu)
    let p5 := fun hu => cl282 hu p4
    cl42 a1 p2 p5
  have cl498 : col 20 ≠ 0 → col 14 ≠ 2 → col 18 ≠ 0 → col 30 = 0 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl232 hu a3
    let p1 := fun hu => cl123 a3 hu
    let p2 := of_not_ne (fun hu => cl473 a0 a4 a2 p1 hu a1)
    let p3 := fun hu => cl215 p2 hu
    let p4 := of_not_ne (fun hu => cl18 p0 p3 hu)
    let p5 := fun hu => cl343 hu a3
    let p6 := of_not_ne (fun hu => cl78 p5 hu a4)
    let p7 := fun hu => cl341 p6 hu
    let p8 := of_not_ne (fun hu => cl82 a0 p7 hu)
    cl231 p4 p8
  have cl499 : col 15 = 2 → col 0 = 0 → col 2 ≠ 1 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl207 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a2 p0)
    let p2 := fun hu => cl306 hu a0
    let p3 := of_not_ne (fun hu => cl497 a1 hu p2 a3)
    cl202 p1 p3
  have cl500 : col 18 ≠ 0 → col 32 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl492 hu a1 a2 a3
    let p1 := fun hu => cl476 hu a3
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl319 hu p2
    let p4 := fun hu => cl352 hu p2
    let p5 := fun hu => cl496 hu a0 a1 a2 a3
    let p6 := of_not_ne (fun hu => cl493 hu a1 a2 a3)
    let p7 := fun hu => cl325 hu p6
    let p8 := fun hu => cl495 hu a0 a1 a2 a3
    let p9 := of_not_ne (fun hu => cl70 p7 hu p8)
    let p10 := fun hu => cl329 p9 hu
    let p11 := of_not_ne (fun hu => cl134 p5 p10 hu)
    let p12 := fun hu => cl351 hu p11
    let p13 := of_not_ne (fun hu => cl86 p4 hu p12)
    let p14 := fun hu => cl335 hu p13
    let p15 := of_not_ne (fun hu => cl74 a0 p14 hu)
    let p16 := fun hu => cl309 hu p15
    let p17 := of_not_ne (fun hu => cl498 hu p16 a0 p6 a2)
    let p18 := fun hu => cl239 hu a3
    let p19 := of_not_ne (fun hu => cl462 p17 hu a2 p18)
    let p20 := fun hu => cl209 hu p13
    let p21 := fun hu => cl323 hu a3
    let p22 := fun hu => cl499 hu p19 p20 p21
    let p23 := of_not_ne (fun hu => cl62 p3 hu p22)
    let p24 := fun hu => cl317 p23 hu
    let p25 := fun hu => cl403 p6 hu
    let p26 := of_not_ne (fun hu => cl130 p25 a1 hu)
    let p27 := fun hu => cl411 p26 hu
    let p28 := of_not_ne (fun hu => cl150 hu p24 p27)
    let p29 := fun hu => cl199 hu p28
    let p30 := fun hu => cl194 hu p9
    let p31 := fun hu => cl181 p19 hu
    let p32 := fun hu => cl305 hu p23
    let p33 := of_not_ne (fun hu => cl54 p31 p32 hu)
    let p34 := fun hu => cl192 hu p33
    cl6 p29 p30 p34
  have cl501 : col 15 = 1 → col 13 ≠ 0 → col 1 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl317 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu p0 a3)
    let p2 := fun hu => cl199 hu p1
    let p3 := fun hu => cl305 hu a0
    let p4 := of_not_ne (fun hu => cl54 a1 p3 hu)
    let p5 := fun hu => cl192 hu p4
    cl6 p2 a2 p5
  have cl502 : col 32 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl500 hu a0 a1 a2)
    let p1 := of_not_ne (fun hu => cl493 hu a0 a1 a2)
    let p2 := fun hu => cl343 hu p1
    let p3 := of_not_ne (fun hu => cl78 p2 hu a1)
    let p4 := fun hu => cl341 p3 hu
    let p5 := fun hu => cl232 hu p1
    let p6 := fun hu => cl217 hu p0
    let p7 := fun hu => cl480 hu a0 a1 a2
    let p8 := of_not_ne (fun hu => cl14 p6 hu p7)
    let p9 := fun hu => cl215 p8 hu
    let p10 := of_not_ne (fun hu => cl18 p5 p9 hu)
    let p11 := fun hu => cl231 p10 hu
    let p12 := of_not_ne (fun hu => cl82 hu p4 p11)
    let p13 := fun hu => cl239 hu a2
    let p14 := of_not_ne (fun hu => cl462 p12 hu a1 p13)
    let p15 := fun hu => cl184 p14 hu
    let p16 := fun hu => cl323 hu a2
    let p17 := of_not_ne (fun hu => cl66 p15 p16 hu)
    let p18 := fun hu => cl282 hu p17
    let p19 := fun hu => cl492 hu a0 a1 a2
    let p20 := fun hu => cl476 hu a2
    let p21 := of_not_ne (fun hu => cl158 hu p19 p20)
    let p22 := fun hu => cl319 hu p21
    let p23 := fun hu => cl181 p14 hu
    let p24 := fun hu => cl197 hu p3
    let p25 := fun hu => cl403 p1 hu
    let p26 := of_not_ne (fun hu => cl130 p25 a0 hu)
    let p27 := fun hu => cl411 p26 hu
    let p28 := fun hu => cl501 hu p23 p24 p27
    let p29 := of_not_ne (fun hu => cl62 p22 p28 hu)
    let p30 := of_not_ne (fun hu => cl499 p29 p14 hu p16)
    let p31 := fun hu => cl11 hu p30
    let p32 := fun hu => cl209 p30 hu
    let p33 := fun hu => cl356 a2 hu
    cl479 p0 p18 p31 p32 p33
  have cl503 : col 15 = 2 → col 1 ≠ 1 → col 0 = 0 → col 21 ≠ 0 → col 17 ≠ 0 → col 37 ≠ 1 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl499 a0 a2 hu a6)
    let p1 := fun hu => cl209 p0 hu
    let p2 := of_not_ne (fun hu => cl86 a3 p1 hu)
    let p3 := fun hu => cl318 a0 hu
    let p4 := of_not_ne (fun hu => cl150 hu a5 p3)
    let p5 := fun hu => cl415 hu p4
    let p6 := fun hu => cl494 hu a1 p3 a4
    let p7 := of_not_ne (fun hu => cl134 p5 p6 hu)
    cl351 p2 p7
  have cl504 : col 14 = 0 → col 2 = 0 → col 21 ≠ 1 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl307 a0 hu
    let p1 := of_not_ne (fun hu => cl488 a1 hu p0 a2)
    let p2 := fun hu => cl313 a0 hu
    let p3 := of_not_ne (fun hu => cl142 p2 a3 hu)
    cl420 p1 p3
  have cl505 : col 21 ≠ 1 → col 2 ≠ 1 → col 20 = 0 → col 21 ≠ 0 → col 3 ≠ 1 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl86 a3 a0 hu)
    let p1 := fun hu => cl210 hu p0
    let p2 := of_not_ne (fun hu => cl10 hu a1 p1)
    let p3 := fun hu => cl504 hu p2 a0 a5
    let p4 := fun hu => cl346 a2 hu
    let p5 := fun hu => cl442 hu
    let p6 := of_not_ne (fun hu => cl106 p4 p5 hu)
    let p7 := fun hu => cl312 hu p6
    let p8 := of_not_ne (fun hu => cl58 p3 hu p7)
    let p9 := fun hu => cl308 p8 hu
    let p10 := fun hu => cl336 hu p0
    let p11 := of_not_ne (fun hu => cl74 hu p9 p10)
    let p12 := fun hu => cl217 hu p11
    let p13 := of_not_ne (fun hu => cl457 a2 hu p3)
    let p14 := fun hu => cl216 hu p13
    cl14 p12 a4 p14
  have cl506 : col 0 = 0 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl4 a0 hu
    let p1 := fun hu => cl181 a0 hu
    let p2 := fun hu => cl187 a0 hu
    let p3 := of_not_ne (fun hu => cl78 p2 hu a1)
    let p4 := fun hu => cl197 hu p3
    let p5 := fun hu => cl239 hu a2
    let p6 := of_not_ne (fun hu => cl468 a1 p0 p1 p4 hu p5)
    let p7 := of_not_ne (fun hu => cl502 hu a1 a2)
    let p8 := fun hu => cl413 p7 hu
    let p9 := fun hu => cl476 hu a2
    let p10 := of_not_ne (fun hu => cl158 hu p8 p9)
    let p11 := fun hu => cl319 hu p10
    let p12 := fun hu => cl352 hu p10
    let p13 := fun hu => cl331 hu p10
    let p14 := fun hu => cl410 p7 hu
    let p15 := fun hu => cl323 hu a2
    let p16 := fun hu => cl503 hu p4 a0 p12 p13 p14 p15
    let p17 := of_not_ne (fun hu => cl62 p11 hu p16)
    let p18 := fun hu => cl206 hu p17
    let p19 := fun hu => cl221 hu p7
    let p20 := fun hu => cl359 a2 hu
    let p21 := of_not_ne (fun hu => cl505 hu p18 p6 p12 p19 p20)
    let p22 := fun hu => cl350 p21 hu
    let p23 := of_not_ne (fun hu => cl501 p17 p1 p4 hu)
    let p24 := fun hu => cl417 hu p23
    let p25 := of_not_ne (fun hu => cl134 hu p22 p24)
    let p26 := fun hu => cl223 hu p25
    let p27 := of_not_ne (fun hu => cl14 p26 p19 hu)
    let p28 := fun hu => cl216 p27 hu
    let p29 := of_not_ne (fun hu => cl457 p6 p28 hu)
    let p30 := fun hu => cl335 hu p21
    let p31 := fun hu => cl219 p27 hu
    let p32 := of_not_ne (fun hu => cl74 hu p30 p31)
    cl307 p29 p32
  have cl508 : col 1 = 1 → col 17 ≠ 0 → col 30 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl197 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu p0 a3)
    let p2 := fun hu => cl343 p1 hu
    let p3 := fun hu => cl194 a0 hu
    let p4 := of_not_ne (fun hu => cl70 a1 p3 hu)
    let p5 := fun hu => cl327 p4 hu
    cl122 p2 a2 p5
  have cl509 : col 37 = 2 → col 2 ≠ 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl502 hu a2 a3)
    let p1 := fun hu => cl413 p0 hu
    let p2 := fun hu => cl476 hu a3
    let p3 := of_not_ne (fun hu => cl158 hu p1 p2)
    let p4 := fun hu => cl331 hu p3
    let p5 := fun hu => cl404 hu p0
    let p6 := fun hu => cl508 hu p4 p5 a2
    let p7 := fun hu => cl201 hu a0
    let p8 := of_not_ne (fun hu => cl6 hu p6 p7)
    let p9 := fun hu => cl190 p8 hu
    let p10 := fun hu => cl318 hu a0
    let p11 := fun hu => cl323 hu a3
    let p12 := fun hu => cl448 hu p9 a1 p10 p11
    let p13 := fun hu => cl506 hu a2 a3
    let p14 := fun hu => cl239 hu a3
    let p15 := fun hu => cl462 hu p13 a2 p14
    cl468 a2 p12 p9 p6 p15 p14
  have cl510 : col 21 = 1 → col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl506 hu a1 a2
    let p1 := fun hu => cl239 hu a2
    let p2 := fun hu => cl462 hu p0 a1 p1
    let p3 := of_not_ne (fun hu => cl502 hu a1 a2)
    let p4 := fun hu => cl221 hu p3
    let p5 := fun hu => cl410 p3 hu
    let p6 := fun hu => cl209 hu a0
    let p7 := fun hu => cl509 hu p6 a1 a2
    let p8 := of_not_ne (fun hu => cl150 hu p5 p7)
    let p9 := fun hu => cl415 hu p8
    let p10 := fun hu => cl350 a0 hu
    let p11 := of_not_ne (fun hu => cl134 p9 p10 hu)
    let p12 := fun hu => cl225 hu p11
    let p13 := of_not_ne (fun hu => cl14 hu p4 p12)
    let p14 := fun hu => cl217 p13 hu
    let p15 := fun hu => cl404 hu p3
    let p16 := of_not_ne (fun hu => cl473 p2 a1 p14 p15 p4 hu)
    let p17 := fun hu => cl335 hu a0
    let p18 := of_not_ne (fun hu => cl74 p14 p17 hu)
    cl309 p16 p18
  have cl511 : col 37 ≠ 2 → col 33 ≠ 2 → col 1 ≠ 1 → col 17 ≠ 0 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl150 hu a4 a0)
    let p1 := fun hu => cl415 hu p0
    let p2 := fun hu => cl494 hu a2 a0 a3
    cl134 p1 p2 a1
  have cl512 : col 19 ≠ 2 → col 22 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl502 hu a0 a1)
    let p1 := fun hu => cl413 p0 hu
    let p2 := fun hu => cl476 hu a1
    let p3 := of_not_ne (fun hu => cl158 hu p1 p2)
    let p4 := fun hu => cl352 hu p3
    let p5 := fun hu => cl510 hu a0 a1
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl351 p6 hu
    let p8 := fun hu => cl331 hu p3
    let p9 := fun hu => cl404 hu p0
    let p10 := fun hu => cl508 hu p8 p9 a0
    let p11 := fun hu => cl410 p0 hu
    let p12 := of_not_ne (fun hu => cl511 hu p7 p10 p8 p11)
    let p13 := of_not_ne (fun hu => cl509 p12 hu a0 a1)
    let p14 := fun hu => cl319 hu p3
    let p15 := fun hu => cl318 hu p12
    let p16 := of_not_ne (fun hu => cl62 p14 hu p15)
    cl206 p13 p16
  have cl513 : col 21 = 2 → col 2 ≠ 1 → col 21 ≠ 0 → col 3 ≠ 1 → col 4 ≠ 0 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl89 hu a0
    let p1 := fun hu => cl359 a5 hu
    let p2 := fun hu => cl505 p0 a1 hu a2 a3 p1
    let p3 := of_not_ne (fun hu => cl512 hu a5)
    let p4 := fun hu => cl342 p3 hu
    let p5 := of_not_ne (fun hu => cl82 p2 hu p4)
    let p6 := fun hu => cl230 hu p5
    let p7 := of_not_ne (fun hu => cl18 a4 p6 hu)
    let p8 := fun hu => cl216 hu p7
    let p9 := of_not_ne (fun hu => cl14 hu a3 p8)
    let p10 := fun hu => cl217 p9 hu
    let p11 := fun hu => cl210 hu a0
    let p12 := of_not_ne (fun hu => cl10 hu a1 p11)
    let p13 := fun hu => cl504 hu p12 p0 p1
    let p14 := fun hu => cl228 p7 hu
    let p15 := of_not_ne (fun hu => cl58 p13 hu p14)
    let p16 := fun hu => cl308 p15 hu
    let p17 := fun hu => cl336 hu a0
    cl74 p10 p16 p17
  have cl514 : col 30 = 0 → col 37 = 2 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := fun hu => cl403 a0 hu
    let p2 := fun hu => cl411 hu a1
    let p3 := of_not_ne (fun hu => cl130 p1 hu p2)
    let p4 := fun hu => cl413 p3 hu
    let p5 := fun hu => cl476 hu a2
    let p6 := of_not_ne (fun hu => cl158 hu p4 p5)
    let p7 := fun hu => cl352 hu p6
    let p8 := fun hu => cl319 hu p6
    let p9 := fun hu => cl318 hu a1
    let p10 := of_not_ne (fun hu => cl62 p8 hu p9)
    let p11 := fun hu => cl206 hu p10
    let p12 := fun hu => cl221 hu p3
    let p13 := fun hu => cl513 hu p11 p7 p12 p0 a2
    let p14 := of_not_ne (fun hu => cl86 p7 hu p13)
    let p15 := fun hu => cl350 p14 hu
    let p16 := fun hu => cl417 hu a1
    let p17 := of_not_ne (fun hu => cl134 hu p15 p16)
    let p18 := fun hu => cl223 hu p17
    let p19 := of_not_ne (fun hu => cl14 p18 p12 hu)
    let p20 := fun hu => cl216 p19 hu
    let p21 := of_not_ne (fun hu => cl18 p0 hu p20)
    let p22 := fun hu => cl335 hu p14
    let p23 := of_not_ne (fun hu => cl449 a0 p18 p22 hu p2)
    let p24 := fun hu => cl60 hu p23
    let p25 := fun hu => cl457 hu p20 p24
    let p26 := of_not_ne (fun hu => cl512 hu a2)
    let p27 := fun hu => cl342 p26 hu
    let p28 := of_not_ne (fun hu => cl82 p25 hu p27)
    cl230 p21 p28
  have cl515 : col 34 = 2 → col 15 = 0 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl356 a2 hu
    let p1 := fun hu => cl387 hu a0
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl283 hu p2
    let p4 := fun hu => cl205 hu a1
    let p5 := fun hu => cl213 hu a0
    let p6 := of_not_ne (fun hu => cl10 p4 hu p5)
    let p7 := fun hu => cl203 p6 hu
    let p8 := of_not_ne (fun hu => cl42 p3 p7 hu)
    let p9 := fun hu => cl279 p8 hu
    let p10 := fun hu => cl323 hu a2
    let p11 := fun hu => cl497 hu p3 p9 p10
    let p12 := of_not_ne (fun hu => cl512 hu a2)
    let p13 := fun hu => cl189 hu p12
    let p14 := of_not_ne (fun hu => cl2 p11 hu p13)
    let p15 := fun hu => cl304 hu a1
    let p16 := of_not_ne (fun hu => cl54 p15 hu p9)
    cl182 p14 p16
  have cl516 : col 34 = 0 → col 21 ≠ 1 → col 32 ≠ 1 → col 4 ≠ 1 → col 37 = 2 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl418 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 a5 hu)
    let p2 := fun hu => cl315 hu p1
    let p3 := fun hu => cl337 hu a0
    let p4 := of_not_ne (fun hu => cl481 a4 p3 a1 hu a2)
    let p5 := fun hu => cl17 hu p4
    let p6 := fun hu => cl463 hu p2 p3 p5
    let p7 := fun hu => cl216 p4 hu
    cl18 p6 a3 p7
  have cl517 : col 37 = 2 → col 22 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl514 hu a0 a1
    let p1 := of_not_ne (fun hu => cl512 hu a1)
    let p2 := fun hu => cl345 p1 hu
    let p3 := of_not_ne (fun hu => cl122 p0 hu p2)
    let p4 := fun hu => cl404 p3 hu
    let p5 := fun hu => cl411 hu a0
    let p6 := of_not_ne (fun hu => cl130 hu p4 p5)
    let p7 := fun hu => cl412 p6 hu
    let p8 := fun hu => cl476 hu a1
    let p9 := of_not_ne (fun hu => cl158 p7 hu p8)
    let p10 := fun hu => cl320 hu p9
    let p11 := fun hu => cl318 hu a0
    let p12 := of_not_ne (fun hu => cl62 hu p10 p11)
    let p13 := fun hu => cl205 hu p12
    let p14 := fun hu => cl353 hu p9
    let p15 := fun hu => cl233 hu p3
    let p16 := fun hu => cl359 a1 hu
    let p17 := fun hu => cl516 hu p14 p4 p15 a0 p16
    let p18 := fun hu => cl515 hu p12 a1
    let p19 := of_not_ne (fun hu => cl138 p17 hu p18)
    let p20 := fun hu => cl212 hu p19
    let p21 := of_not_ne (fun hu => cl10 p13 p20 hu)
    let p22 := fun hu => cl204 p21 hu
    let p23 := fun hu => cl356 a1 hu
    let p24 := fun hu => cl479 hu p22 p13 p14 p23
    let p25 := of_not_ne (fun hu => cl481 a0 p24 p14 hu p4)
    let p26 := fun hu => cl338 hu p19
    let p27 := of_not_ne (fun hu => cl74 p24 p26 hu)
    cl219 p25 p27
  have cl518 : col 3 = 2 → col 21 ≠ 1 → col 32 ≠ 1 → col 34 = 1 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl212 hu a3
    let p1 := fun hu => cl338 hu a3
    let p2 := fun hu => cl219 a0 hu
    let p3 := of_not_ne (fun hu => cl74 hu p1 p2)
    let p4 := fun hu => cl334 p3 hu
    let p5 := of_not_ne (fun hu => cl86 p4 a1 hu)
    let p6 := fun hu => cl210 hu p5
    let p7 := of_not_ne (fun hu => cl10 hu p0 p6)
    let p8 := fun hu => cl202 p7 hu
    let p9 := fun hu => cl205 p7 hu
    let p10 := fun hu => cl222 a0 hu
    let p11 := of_not_ne (fun hu => cl130 hu a2 p10)
    let p12 := fun hu => cl409 p11 hu
    let p13 := fun hu => cl517 hu a4
    let p14 := of_not_ne (fun hu => cl150 p12 hu p13)
    let p15 := fun hu => cl317 hu p14
    let p16 := of_not_ne (fun hu => cl62 p9 p15 hu)
    let p17 := fun hu => cl306 hu p16
    let p18 := fun hu => cl323 hu a4
    let p19 := fun hu => cl497 hu p8 p17 p18
    let p20 := of_not_ne (fun hu => cl480 a0 a2 hu a4)
    let p21 := fun hu => cl189 hu p20
    let p22 := of_not_ne (fun hu => cl2 p19 hu p21)
    let p23 := fun hu => cl200 hu p14
    let p24 := fun hu => cl198 hu p20
    let p25 := of_not_ne (fun hu => cl6 hu p23 p24)
    let p26 := fun hu => cl190 p25 hu
    let p27 := of_not_ne (fun hu => cl54 p26 hu p17)
    cl182 p22 p27
  have cl519 : col 18 = 0 → col 3 ≠ 2 → col 21 ≠ 1 → col 2 ≠ 1 → col 22 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl334 a0 hu
    let p1 := of_not_ne (fun hu => cl86 p0 a2 hu)
    let p2 := fun hu => cl210 hu p1
    let p3 := of_not_ne (fun hu => cl10 hu a3 p2)
    let p4 := fun hu => cl202 p3 hu
    let p5 := fun hu => cl205 p3 hu
    let p6 := fun hu => cl217 hu a0
    let p7 := of_not_ne (fun hu => cl14 p6 hu a1)
    let p8 := fun hu => cl224 p7 hu
    let p9 := fun hu => cl351 p1 hu
    let p10 := of_not_ne (fun hu => cl134 hu p8 p9)
    let p11 := fun hu => cl415 p10 hu
    let p12 := fun hu => cl517 hu a4
    let p13 := of_not_ne (fun hu => cl150 p11 hu p12)
    let p14 := fun hu => cl317 hu p13
    let p15 := of_not_ne (fun hu => cl62 p5 p14 hu)
    let p16 := fun hu => cl306 hu p15
    let p17 := fun hu => cl323 hu a4
    let p18 := fun hu => cl497 hu p4 p16 p17
    let p19 := of_not_ne (fun hu => cl512 hu a4)
    let p20 := fun hu => cl189 hu p19
    let p21 := of_not_ne (fun hu => cl2 p18 hu p20)
    let p22 := fun hu => cl200 hu p13
    let p23 := fun hu => cl198 hu p19
    let p24 := of_not_ne (fun hu => cl6 hu p22 p23)
    let p25 := fun hu => cl190 p24 hu
    let p26 := of_not_ne (fun hu => cl54 p25 hu p16)
    cl182 p21 p26
  have cl521 : col 1 = 1 → col 17 ≠ 0 → col 33 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl200 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu p0 a3)
    let p2 := fun hu => cl415 hu p1
    let p3 := fun hu => cl194 a0 hu
    let p4 := of_not_ne (fun hu => cl70 a1 p3 hu)
    let p5 := fun hu => cl330 p4 hu
    cl134 p2 a2 p5
  have cl522 : col 21 = 1 → col 2 ≠ 1 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl353 a0 hu
    let p1 := fun hu => cl476 hu a2
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl319 hu p2
    let p4 := fun hu => cl331 hu p2
    let p5 := fun hu => cl350 a0 hu
    let p6 := fun hu => cl517 hu a2
    let p7 := fun hu => cl521 hu p4 p5 p6
    let p8 := of_not_ne (fun hu => cl512 hu a2)
    let p9 := fun hu => cl198 hu p8
    let p10 := of_not_ne (fun hu => cl6 hu p7 p9)
    let p11 := fun hu => cl190 p10 hu
    let p12 := fun hu => cl501 hu p11 p7 p6
    let p13 := of_not_ne (fun hu => cl62 p3 p12 hu)
    let p14 := fun hu => cl323 hu a2
    let p15 := fun hu => cl499 p13 hu a1 p14
    let p16 := fun hu => cl189 hu p8
    let p17 := of_not_ne (fun hu => cl2 p15 hu p16)
    let p18 := fun hu => cl306 hu p13
    let p19 := of_not_ne (fun hu => cl54 p11 hu p18)
    cl182 p17 p19
  have cl524 : col 39 = 0 → col 21 ≠ 1 → col 10 ≠ 2 → col 18 ≠ 0 → col 2 ≠ 0 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl352 hu a0
    let p1 := of_not_ne (fun hu => cl86 p0 a1 hu)
    let p2 := fun hu => cl210 hu p1
    let p3 := of_not_ne (fun hu => cl10 a4 hu p2)
    let p4 := fun hu => cl203 p3 hu
    let p5 := of_not_ne (fun hu => cl42 hu p4 a2)
    let p6 := fun hu => cl277 p5 hu
    let p7 := fun hu => cl319 hu a0
    let p8 := fun hu => cl206 p3 hu
    let p9 := of_not_ne (fun hu => cl62 p7 p8 hu)
    let p10 := fun hu => cl306 hu p9
    let p11 := of_not_ne (fun hu => cl54 p6 hu p10)
    let p12 := fun hu => cl191 hu p11
    let p13 := fun hu => cl331 hu a0
    let p14 := fun hu => cl494 hu p12 a5 p13
    let p15 := fun hu => cl351 p1 hu
    let p16 := of_not_ne (fun hu => cl134 hu p14 p15)
    let p17 := of_not_ne (fun hu => cl482 p16 a3 a1 hu)
    let p18 := fun hu => cl412 hu a0
    let p19 := of_not_ne (fun hu => cl511 a5 p15 p12 p13 hu)
    let p20 := fun hu => cl410 hu p19
    let p21 := of_not_ne (fun hu => cl130 p18 p20 hu)
    cl222 p17 p21
  have cl525 : col 3 = 2 → col 4 ≠ 0 → col 32 ≠ 1 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl222 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu a2 p0)
    let p2 := fun hu => cl403 hu p1
    let p3 := fun hu => cl216 a0 hu
    let p4 := of_not_ne (fun hu => cl18 a1 hu p3)
    let p5 := fun hu => cl233 p4 hu
    cl122 p2 p5 a3
  have cl526 : col 37 = 0 → col 13 ≠ 0 → col 15 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl199 hu a0
    let p1 := of_not_ne (fun hu => cl6 p0 hu a3)
    let p2 := fun hu => cl191 p1 hu
    let p3 := fun hu => cl316 hu a0
    let p4 := of_not_ne (fun hu => cl62 p3 a2 hu)
    let p5 := fun hu => cl306 hu p4
    cl54 a1 p2 p5
  have cl527 : col 3 = 2 → col 32 ≠ 1 → col 14 ≠ 2 → col 18 ≠ 0 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl17 hu a0
    let p1 := fun hu => cl463 hu a2 a3 p0
    cl525 a0 p1 a1 a4
  have cl528 : col 1 ≠ 1 → col 33 ≠ 0 → col 17 ≠ 1 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl512 hu a3)
    let p1 := fun hu => cl198 hu p0
    let p2 := of_not_ne (fun hu => cl6 hu a0 p1)
    let p3 := fun hu => cl193 p2 hu
    let p4 := of_not_ne (fun hu => cl70 p3 a2 hu)
    let p5 := fun hu => cl517 hu a3
    let p6 := fun hu => cl494 hu a0 p5 p3
    let p7 := of_not_ne (fun hu => cl134 a1 p6 hu)
    cl330 p4 p7
  have cl529 : col 21 ≠ 1 → col 34 = 0 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl211 hu a1
    let p1 := fun hu => cl337 hu a1
    let p2 := fun hu => cl385 hu a1
    let p3 := fun hu => cl356 a2 hu
    let p4 := of_not_ne (fun hu => cl102 p2 p3 hu)
    let p5 := fun hu => cl285 hu p4
    let p6 := fun hu => cl517 hu a2
    let p7 := fun hu => cl524 hu a0 p5 p1 p0 p6
    let p8 := fun hu => cl476 hu a2
    let p9 := of_not_ne (fun hu => cl158 p7 hu p8)
    let p10 := fun hu => cl413 hu p9
    let p11 := fun hu => cl418 a1 hu
    let p12 := fun hu => cl359 a2 hu
    let p13 := of_not_ne (fun hu => cl142 p11 p12 hu)
    let p14 := fun hu => cl315 hu p13
    let p15 := of_not_ne (fun hu => cl512 hu a2)
    let p16 := fun hu => cl345 p15 hu
    let p17 := fun hu => cl527 hu p10 p14 p1 p16
    let p18 := fun hu => cl482 hu p1 a0 p17
    let p19 := fun hu => cl332 hu p9
    let p20 := of_not_ne (fun hu => cl528 hu p18 p19 a2)
    let p21 := fun hu => cl200 p20 hu
    let p22 := of_not_ne (fun hu => cl150 hu p21 p6)
    let p23 := fun hu => cl316 hu p22
    let p24 := fun hu => cl320 hu p9
    let p25 := of_not_ne (fun hu => cl62 p23 p24 hu)
    let p26 := fun hu => cl207 hu p25
    let p27 := of_not_ne (fun hu => cl10 p0 hu p26)
    let p28 := fun hu => cl198 hu p15
    let p29 := of_not_ne (fun hu => cl526 p22 hu p24 p28)
    let p30 := fun hu => cl277 hu p29
    let p31 := of_not_ne (fun hu => cl42 p30 hu p5)
    cl203 p27 p31
  have cl530 : col 21 = 1 → col 22 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl209 hu a0
    cl522 a0 p0 a1
  have cl531 : col 3 ≠ 1 → col 39 = 0 → col 2 ≠ 1 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl412 hu a1
    let p1 := fun hu => cl352 hu a1
    let p2 := fun hu => cl530 hu a3
    let p3 := of_not_ne (fun hu => cl86 p1 p2 hu)
    let p4 := of_not_ne (fun hu => cl513 p3 a2 p1 a0 hu a3)
    let p5 := fun hu => cl232 p4 hu
    let p6 := of_not_ne (fun hu => cl512 hu a3)
    let p7 := fun hu => cl345 p6 hu
    let p8 := of_not_ne (fun hu => cl122 p5 hu p7)
    let p9 := fun hu => cl404 p8 hu
    let p10 := fun hu => cl214 hu p4
    let p11 := of_not_ne (fun hu => cl14 p10 a0 hu)
    let p12 := fun hu => cl222 p11 hu
    cl130 p0 p9 p12
  have cl532 : col 39 = 0 → col 2 ≠ 1 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl531 hu a0 a1 a2)
    let p1 := fun hu => cl17 p0 hu
    let p2 := fun hu => cl530 hu a2
    let p3 := fun hu => cl519 hu p1 p2 a1 a2
    let p4 := fun hu => cl218 p0 hu
    let p5 := fun hu => cl352 hu a0
    let p6 := of_not_ne (fun hu => cl86 p5 p2 hu)
    let p7 := fun hu => cl336 hu p6
    cl74 p3 p4 p7
  have cl533 : col 3 ≠ 2 → col 2 ≠ 1 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl530 hu a2
    let p1 := fun hu => cl519 hu a0 p0 a1 a2
    let p2 := fun hu => cl482 hu p1 p0 a0
    let p3 := fun hu => cl532 hu a1 a2
    let p4 := fun hu => cl476 hu a2
    let p5 := of_not_ne (fun hu => cl158 p3 hu p4)
    let p6 := fun hu => cl332 hu p5
    let p7 := of_not_ne (fun hu => cl528 hu p2 p6 a2)
    let p8 := fun hu => cl200 p7 hu
    let p9 := fun hu => cl517 hu a2
    let p10 := of_not_ne (fun hu => cl150 hu p8 p9)
    let p11 := fun hu => cl316 hu p10
    let p12 := fun hu => cl320 hu p5
    let p13 := of_not_ne (fun hu => cl62 p11 p12 hu)
    let p14 := fun hu => cl207 hu p13
    let p15 := of_not_ne (fun hu => cl10 hu a1 p14)
    let p16 := fun hu => cl208 p15 hu
    let p17 := of_not_ne (fun hu => cl86 p16 p0 hu)
    let p18 := fun hu => cl336 hu p17
    let p19 := of_not_ne (fun hu => cl74 p1 hu p18)
    let p20 := fun hu => cl218 hu p19
    let p21 := of_not_ne (fun hu => cl488 p15 hu p1 p0)
    let p22 := fun hu => cl413 hu p5
    let p23 := fun hu => cl359 a2 hu
    let p24 := of_not_ne (fun hu => cl486 p21 hu p1 a0 p22 p23)
    let p25 := fun hu => cl232 hu p24
    cl513 p17 a1 p16 p20 p25 a2
  have cl534 : col 2 ≠ 1 → col 22 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl532 hu a0 a1
    let p1 := fun hu => cl476 hu a1
    let p2 := of_not_ne (fun hu => cl158 p0 hu p1)
    let p3 := fun hu => cl413 hu p2
    let p4 := of_not_ne (fun hu => cl533 hu a0 a1)
    let p5 := fun hu => cl222 p4 hu
    let p6 := of_not_ne (fun hu => cl130 hu p3 p5)
    let p7 := fun hu => cl409 p6 hu
    let p8 := fun hu => cl517 hu a1
    let p9 := of_not_ne (fun hu => cl150 p7 hu p8)
    let p10 := fun hu => cl200 hu p9
    let p11 := of_not_ne (fun hu => cl512 hu a1)
    let p12 := fun hu => cl198 hu p11
    let p13 := of_not_ne (fun hu => cl6 hu p10 p12)
    let p14 := fun hu => cl190 p13 hu
    let p15 := fun hu => cl530 hu a1
    let p16 := fun hu => cl529 p15 hu a1
    let p17 := fun hu => cl518 p4 p15 p3 hu a1
    let p18 := of_not_ne (fun hu => cl138 p16 p17 hu)
    let p19 := fun hu => cl213 hu p18
    let p20 := of_not_ne (fun hu => cl10 hu a0 p19)
    let p21 := fun hu => cl202 p20 hu
    let p22 := fun hu => cl515 p18 hu a1
    let p23 := fun hu => cl320 hu p2
    let p24 := of_not_ne (fun hu => cl62 p22 p23 hu)
    let p25 := fun hu => cl306 hu p24
    let p26 := fun hu => cl323 hu a1
    let p27 := fun hu => cl497 hu p21 p25 p26
    let p28 := fun hu => cl189 hu p11
    let p29 := of_not_ne (fun hu => cl2 p27 hu p28)
    let p30 := fun hu => cl182 p29 hu
    cl54 p14 p30 p25
  have cl535 : col 3 = 2 → col 22 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl216 a0 hu
    let p1 := fun hu => cl359 a1 hu
    let p2 := fun hu => cl530 hu a1
    let p3 := fun hu => cl529 p2 hu a1
    let p4 := of_not_ne (fun hu => cl534 hu a1)
    let p5 := fun hu => cl212 p4 hu
    let p6 := of_not_ne (fun hu => cl138 p3 p5 hu)
    let p7 := fun hu => cl420 p6 hu
    let p8 := of_not_ne (fun hu => cl142 hu p1 p7)
    let p9 := fun hu => cl313 hu p8
    let p10 := fun hu => cl457 hu p0 p9
    let p11 := of_not_ne (fun hu => cl512 hu a1)
    let p12 := fun hu => cl342 p11 hu
    let p13 := of_not_ne (fun hu => cl82 p10 hu p12)
    let p14 := fun hu => cl230 hu p13
    let p15 := of_not_ne (fun hu => cl18 hu p14 p0)
    let p16 := fun hu => cl232 p15 hu
    let p17 := fun hu => cl345 p11 hu
    let p18 := of_not_ne (fun hu => cl122 p16 hu p17)
    let p19 := fun hu => cl404 p18 hu
    let p20 := fun hu => cl222 a0 hu
    let p21 := of_not_ne (fun hu => cl130 hu p19 p20)
    let p22 := fun hu => cl356 a1 hu
    let p23 := fun hu => cl387 hu p6
    let p24 := of_not_ne (fun hu => cl102 hu p22 p23)
    let p25 := fun hu => cl283 hu p24
    let p26 := fun hu => cl515 p6 hu a1
    let p27 := fun hu => cl206 p4 hu
    let p28 := of_not_ne (fun hu => cl62 p26 p27 hu)
    let p29 := fun hu => cl306 hu p28
    let p30 := fun hu => cl323 hu a1
    let p31 := fun hu => cl497 hu p25 p29 p30
    let p32 := fun hu => cl189 hu p11
    let p33 := of_not_ne (fun hu => cl2 p31 hu p32)
    let p34 := fun hu => cl182 p33 hu
    let p35 := of_not_ne (fun hu => cl54 hu p34 p29)
    let p36 := fun hu => cl190 hu p35
    let p37 := fun hu => cl198 hu p11
    let p38 := of_not_ne (fun hu => cl6 p36 hu p37)
    let p39 := fun hu => cl200 p38 hu
    let p40 := fun hu => cl517 hu a1
    let p41 := of_not_ne (fun hu => cl150 hu p39 p40)
    cl409 p21 p41
  have cl536 : col 3 = 0 → col 22 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl214 a0 hu
    let p1 := fun hu => cl359 a1 hu
    let p2 := fun hu => cl530 hu a1
    let p3 := fun hu => cl529 p2 hu a1
    let p4 := of_not_ne (fun hu => cl534 hu a1)
    let p5 := fun hu => cl212 p4 hu
    let p6 := of_not_ne (fun hu => cl138 p3 p5 hu)
    let p7 := fun hu => cl420 p6 hu
    let p8 := of_not_ne (fun hu => cl142 hu p1 p7)
    let p9 := fun hu => cl313 hu p8
    let p10 := fun hu => cl217 a0 hu
    let p11 := fun hu => cl339 hu p6
    let p12 := of_not_ne (fun hu => cl74 p10 hu p11)
    let p13 := fun hu => cl308 hu p12
    let p14 := of_not_ne (fun hu => cl58 p9 p13 hu)
    let p15 := fun hu => cl228 hu p14
    let p16 := of_not_ne (fun hu => cl18 p0 hu p15)
    let p17 := fun hu => cl457 hu p15 p9
    let p18 := of_not_ne (fun hu => cl512 hu a1)
    let p19 := fun hu => cl342 p18 hu
    let p20 := of_not_ne (fun hu => cl82 p17 hu p19)
    cl230 p16 p20
  have cl537 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl356 a0 hu
    let p1 := fun hu => cl530 hu a0
    let p2 := fun hu => cl529 p1 hu a0
    let p3 := of_not_ne (fun hu => cl534 hu a0)
    let p4 := fun hu => cl212 p3 hu
    let p5 := of_not_ne (fun hu => cl138 p2 p4 hu)
    let p6 := fun hu => cl387 hu p5
    let p7 := of_not_ne (fun hu => cl102 hu p0 p6)
    let p8 := fun hu => cl283 hu p7
    let p9 := fun hu => cl515 p5 hu a0
    let p10 := fun hu => cl206 p3 hu
    let p11 := of_not_ne (fun hu => cl62 p9 p10 hu)
    let p12 := fun hu => cl306 hu p11
    let p13 := fun hu => cl323 hu a0
    let p14 := fun hu => cl497 hu p8 p12 p13
    let p15 := of_not_ne (fun hu => cl512 hu a0)
    let p16 := fun hu => cl189 hu p15
    let p17 := of_not_ne (fun hu => cl2 p14 hu p16)
    let p18 := fun hu => cl182 p17 hu
    let p19 := of_not_ne (fun hu => cl54 hu p18 p12)
    let p20 := fun hu => cl190 hu p19
    let p21 := fun hu => cl536 hu a0
    let p22 := fun hu => cl535 hu a0
    let p23 := of_not_ne (fun hu => cl14 p21 hu p22)
    let p24 := fun hu => cl224 p23 hu
    let p25 := fun hu => cl218 p23 hu
    let p26 := fun hu => cl339 hu p5
    let p27 := of_not_ne (fun hu => cl74 hu p25 p26)
    let p28 := fun hu => cl334 p27 hu
    let p29 := of_not_ne (fun hu => cl86 p28 p1 hu)
    let p30 := fun hu => cl351 p29 hu
    let p31 := of_not_ne (fun hu => cl134 hu p24 p30)
    let p32 := fun hu => cl328 hu p31
    let p33 := fun hu => cl517 hu a0
    let p34 := fun hu => cl521 hu p32 p24 p33
    let p35 := fun hu => cl198 hu p15
    cl6 p20 p34 p35
  have cl556 : col 28 = 0 → col 6 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl250 hu a0
    let p2 := of_not_ne (fun hu => cl26 p1 hu a1)
    let p3 := fun hu => cl245 p2 hu
    let p4 := fun hu => cl388 hu a0
    let p5 := fun hu => cl443 hu
    let p6 := of_not_ne (fun hu => cl110 p4 p5 hu)
    let p7 := fun hu => cl288 hu p6
    cl46 p0 p3 p7
  have cl557 : col 38 = 0 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl402 hu a1
    let p2 := of_not_ne (fun hu => cl118 hu p0 p1)
    let p3 := fun hu => cl397 p2 hu
    let p4 := fun hu => cl271 hu a0
    let p5 := fun hu => cl440 hu
    let p6 := of_not_ne (fun hu => cl38 p4 p5 hu)
    let p7 := fun hu => cl276 p6 hu
    let p8 := of_not_ne (fun hu => cl170 p3 hu p7)
    let p9 := fun hu => cl299 hu p8
    let p10 := fun hu => cl303 hu a1
    let p11 := of_not_ne (fun hu => cl50 hu p9 p10)
    let p12 := fun hu => cl295 p11 hu
    let p13 := fun hu => cl445 hu
    let p14 := fun hu => cl421 hu a0
    let p15 := fun hu => cl428 hu p8
    let p16 := of_not_ne (fun hu => cl146 p14 p15 hu)
    let p17 := fun hu => cl408 hu p16
    cl126 p12 p13 p17
  have cl558 : col 43 = 2 → col 22 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl446 hu
    let p2 := fun hu => cl249 hu a1
    let p3 := fun hu => cl556 hu p2
    let p4 := fun hu => cl557 hu a0
    let p5 := fun hu => cl363 a1 hu
    let p6 := of_not_ne (fun hu => cl154 p4 hu p5)
    let p7 := fun hu => cl392 hu p6
    let p8 := of_not_ne (fun hu => cl114 p3 p7 hu)
    let p9 := fun hu => cl396 p8 hu
    let p10 := of_not_ne (fun hu => cl166 hu p1 p9)
    let p11 := fun hu => cl424 hu p10
    let p12 := fun hu => cl422 hu p6
    let p13 := of_not_ne (fun hu => cl146 p11 p12 hu)
    let p14 := fun hu => cl408 hu p13
    let p15 := of_not_ne (fun hu => cl126 hu p0 p14)
    let p16 := fun hu => cl295 hu p15
    let p17 := fun hu => cl444 hu
    let p18 := fun hu => cl402 hu a0
    let p19 := of_not_ne (fun hu => cl118 hu p17 p18)
    let p20 := fun hu => cl397 p19 hu
    let p21 := fun hu => cl429 p13 hu
    let p22 := of_not_ne (fun hu => cl170 p20 hu p21)
    let p23 := fun hu => cl299 hu p22
    let p24 := fun hu => cl303 hu a0
    cl50 p16 p23 p24
  have cl559 : col 36 = 2 → col 28 ≠ 1 → col 43 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl441 hu
    let p2 := fun hu => cl445 hu
    let p3 := fun hu => cl408 hu a0
    let p4 := of_not_ne (fun hu => cl126 hu p2 p3)
    let p5 := fun hu => cl295 hu p4
    let p6 := fun hu => cl302 hu a2
    let p7 := of_not_ne (fun hu => cl50 p5 p6 hu)
    let p8 := fun hu => cl294 p7 hu
    let p9 := of_not_ne (fun hu => cl94 hu p1 p8)
    let p10 := fun hu => cl367 p9 hu
    let p11 := fun hu => cl431 hu a2
    let p12 := of_not_ne (fun hu => cl162 p10 p11 hu)
    let p13 := fun hu => cl267 hu p12
    let p14 := of_not_ne (fun hu => cl34 hu p0 p13)
    let p15 := fun hu => cl241 hu p14
    let p16 := fun hu => cl437 hu
    let p17 := fun hu => cl291 hu p12
    let p18 := of_not_ne (fun hu => cl46 p16 hu p17)
    let p19 := fun hu => cl245 hu p18
    let p20 := fun hu => cl446 hu
    let p21 := fun hu => cl426 a0 hu
    let p22 := of_not_ne (fun hu => cl166 hu p20 p21)
    let p23 := fun hu => cl394 hu p22
    let p24 := of_not_ne (fun hu => cl114 p23 a1 hu)
    let p25 := fun hu => cl252 hu p24
    cl26 p15 p19 p25
  have cl560 : col 28 ≠ 1 → col 36 ≠ 1 → col 43 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl559 hu a0 a2
    let p2 := of_not_ne (fun hu => cl146 hu a1 p1)
    let p3 := fun hu => cl424 p2 hu
    let p4 := fun hu => cl446 hu
    let p5 := of_not_ne (fun hu => cl166 p3 p4 hu)
    let p6 := fun hu => cl396 hu p5
    let p7 := of_not_ne (fun hu => cl114 hu a0 p6)
    let p8 := of_not_ne (fun hu => cl556 p7 hu)
    let p9 := fun hu => cl243 p8 hu
    let p10 := of_not_ne (fun hu => cl34 hu p0 p9)
    let p11 := fun hu => cl431 hu a2
    let p12 := fun hu => cl302 hu a2
    let p13 := fun hu => cl406 hu p2
    let p14 := fun hu => cl445 hu
    let p15 := of_not_ne (fun hu => cl126 p13 p14 hu)
    let p16 := fun hu => cl297 hu p15
    let p17 := of_not_ne (fun hu => cl50 hu p12 p16)
    let p18 := fun hu => cl292 p17 hu
    let p19 := fun hu => cl441 hu
    let p20 := of_not_ne (fun hu => cl94 p18 p19 hu)
    let p21 := fun hu => cl369 p20 hu
    let p22 := of_not_ne (fun hu => cl162 hu p11 p21)
    cl265 p10 p22
  have cl561 : col 38 = 0 → col 36 ≠ 1 → col 43 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl445 hu
    let p2 := fun hu => cl421 hu a0
    let p3 := of_not_ne (fun hu => cl146 p2 a1 hu)
    let p4 := fun hu => cl408 hu p3
    let p5 := of_not_ne (fun hu => cl126 hu p1 p4)
    let p6 := fun hu => cl295 hu p5
    let p7 := fun hu => cl302 hu a2
    let p8 := of_not_ne (fun hu => cl50 p6 p7 hu)
    let p9 := fun hu => cl294 p8 hu
    let p10 := of_not_ne (fun hu => cl94 hu p0 p9)
    let p11 := fun hu => cl431 hu a2
    let p12 := of_not_ne (fun hu => cl560 hu a1 a2)
    let p13 := fun hu => cl251 hu p12
    let p14 := fun hu => cl361 hu a0
    let p15 := fun hu => cl537 hu
    let p16 := of_not_ne (fun hu => cl90 p14 p15 hu)
    let p17 := fun hu => cl249 hu p16
    let p18 := of_not_ne (fun hu => cl26 hu p13 p17)
    let p19 := fun hu => cl241 p18 hu
    let p20 := fun hu => cl439 hu
    let p21 := of_not_ne (fun hu => cl34 p19 p20 hu)
    let p22 := fun hu => cl267 p21 hu
    let p23 := of_not_ne (fun hu => cl162 hu p11 p22)
    cl367 p10 p23
  have cl562 : col 36 ≠ 1 → col 43 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl302 hu a1
    let p1 := fun hu => cl561 hu a0 a1
    let p2 := of_not_ne (fun hu => cl560 hu a0 a1)
    let p3 := fun hu => cl392 p2 hu
    let p4 := of_not_ne (fun hu => cl154 p1 p3 hu)
    let p5 := fun hu => cl423 hu p4
    let p6 := of_not_ne (fun hu => cl146 hu a0 p5)
    let p7 := fun hu => cl406 hu p6
    let p8 := fun hu => cl445 hu
    let p9 := of_not_ne (fun hu => cl126 p7 p8 hu)
    let p10 := fun hu => cl297 hu p9
    let p11 := of_not_ne (fun hu => cl50 hu p0 p10)
    let p12 := fun hu => cl292 p11 hu
    let p13 := fun hu => cl441 hu
    let p14 := of_not_ne (fun hu => cl94 p12 p13 hu)
    let p15 := fun hu => cl439 hu
    let p16 := fun hu => cl537 hu
    let p17 := fun hu => cl363 hu p4
    let p18 := of_not_ne (fun hu => cl90 hu p16 p17)
    let p19 := fun hu => cl247 hu p18
    let p20 := fun hu => cl251 hu p2
    let p21 := of_not_ne (fun hu => cl26 p19 p20 hu)
    let p22 := fun hu => cl243 p21 hu
    let p23 := of_not_ne (fun hu => cl34 hu p15 p22)
    let p24 := fun hu => cl265 p23 hu
    let p25 := fun hu => cl431 hu a1
    let p26 := of_not_ne (fun hu => cl162 p24 p25 hu)
    cl369 p14 p26
  have cl563 : col 42 = 0 → col 43 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl441 hu
    let p2 := fun hu => cl298 hu a0
    let p3 := fun hu => cl302 hu a1
    let p4 := of_not_ne (fun hu => cl50 p2 p3 hu)
    let p5 := fun hu => cl294 p4 hu
    let p6 := of_not_ne (fun hu => cl94 hu p1 p5)
    let p7 := fun hu => cl367 p6 hu
    let p8 := fun hu => cl431 hu a1
    let p9 := of_not_ne (fun hu => cl162 p7 p8 hu)
    let p10 := fun hu => cl267 hu p9
    let p11 := of_not_ne (fun hu => cl34 hu p0 p10)
    let p12 := fun hu => cl241 hu p11
    let p13 := fun hu => cl437 hu
    let p14 := fun hu => cl291 hu p9
    let p15 := of_not_ne (fun hu => cl46 p13 hu p14)
    let p16 := fun hu => cl245 hu p15
    let p17 := of_not_ne (fun hu => cl562 hu a1)
    let p18 := fun hu => cl422 p17 hu
    let p19 := fun hu => cl274 hu a0
    let p20 := fun hu => cl440 hu
    let p21 := of_not_ne (fun hu => cl38 p19 p20 hu)
    let p22 := fun hu => cl273 p21 hu
    let p23 := of_not_ne (fun hu => cl154 hu p18 p22)
    let p24 := fun hu => cl361 hu p23
    let p25 := fun hu => cl537 hu
    let p26 := of_not_ne (fun hu => cl90 p24 p25 hu)
    let p27 := fun hu => cl249 hu p26
    cl26 p12 p16 p27
  have cl564 : col 43 = 1 → False := fun a0 =>
    let p0 := fun hu => cl537 hu
    let p1 := fun hu => cl440 hu
    let p2 := fun hu => cl563 hu a0
    let p3 := of_not_ne (fun hu => cl562 hu a0)
    let p4 := fun hu => cl428 p3 hu
    let p5 := of_not_ne (fun hu => cl170 p2 p4 hu)
    let p6 := fun hu => cl276 hu p5
    let p7 := of_not_ne (fun hu => cl38 hu p1 p6)
    let p8 := fun hu => cl271 p7 hu
    let p9 := fun hu => cl422 p3 hu
    let p10 := of_not_ne (fun hu => cl154 p8 p9 hu)
    let p11 := fun hu => cl363 hu p10
    let p12 := of_not_ne (fun hu => cl90 hu p0 p11)
    let p13 := fun hu => cl247 hu p12
    let p14 := fun hu => cl431 hu a0
    let p15 := fun hu => cl302 hu a0
    let p16 := fun hu => cl300 hu p5
    let p17 := of_not_ne (fun hu => cl50 hu p15 p16)
    let p18 := fun hu => cl292 p17 hu
    let p19 := fun hu => cl441 hu
    let p20 := of_not_ne (fun hu => cl94 p18 p19 hu)
    let p21 := fun hu => cl369 p20 hu
    let p22 := of_not_ne (fun hu => cl162 hu p14 p21)
    let p23 := fun hu => cl265 hu p22
    let p24 := fun hu => cl439 hu
    let p25 := of_not_ne (fun hu => cl34 p23 p24 hu)
    let p26 := fun hu => cl243 hu p25
    let p27 := of_not_ne (fun hu => cl26 p13 hu p26)
    let p28 := fun hu => cl556 hu p26
    let p29 := fun hu => cl393 hu p10
    let p30 := of_not_ne (fun hu => cl114 p28 hu p29)
    cl251 p27 p30
  have cl565 : col 43 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl564 hu
    cl174 p0 p1 a0
  have cl566 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl303 a0 hu
    cl565 p0
  have cl567 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl402 a0 hu
    cl565 p0
  have cl568 : col 40 = 2 → False := fun a0 =>
    let p0 := fun hu => cl432 a0 hu
    cl565 p0
  have cl569 : col 38 = 0 → False := fun a0 =>
    let p0 := fun hu => cl557 a0 hu
    cl565 p0
  have cl570 : col 22 = 2 → False := fun a0 =>
    let p0 := fun hu => cl558 hu a0
    cl565 p0
  have cl571 : col 29 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl567 hu
    cl118 a0 p0 p1
  have cl572 : col 22 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl537 hu
    let p1 := fun hu => cl570 hu
    cl90 a0 p0 p1
  have cl573 : col 42 = 0 → False := fun a0 =>
    let p0 := fun hu => cl397 hu a0
    cl571 p0
  have cl575 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl247 a0 hu
    cl572 p0
  have cl579 : col 6 ≠ 2 → col 28 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl575 hu
    let p1 := of_not_ne (fun hu => cl26 p0 hu a0)
    let p2 := fun hu => cl556 hu a0
    let p3 := of_not_ne (fun hu => cl114 p2 hu a1)
    cl251 p1 p3
  have cl580 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl243 a0 hu
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl265 p2 hu
    let p4 := fun hu => cl437 hu
    let p5 := fun hu => cl246 a0 hu
    let p6 := of_not_ne (fun hu => cl46 p4 hu p5)
    let p7 := fun hu => cl290 p6 hu
    let p8 := fun hu => cl568 hu
    cl162 p3 p7 p8
  have cl587 : col 38 = 2 → False := fun a0 =>
    let p0 := fun hu => cl393 hu a0
    let p1 := of_not_ne (fun hu => cl579 hu p0)
    cl580 p1
  have cl588 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl396 hu a0
    let p1 := of_not_ne (fun hu => cl579 hu p0)
    cl580 p1
  have cl591 : col 38 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl569 hu
    let p1 := fun hu => cl587 hu
    cl154 p0 a0 p1
  have cl592 : col 41 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl446 hu
    let p1 := fun hu => cl588 hu
    cl166 a0 p0 p1
  have cl593 : col 36 = 1 → False := fun a0 =>
    let p0 := fun hu => cl422 a0 hu
    cl591 p0
  have cl594 : col 36 = 0 → False := fun a0 =>
    let p0 := fun hu => cl424 a0 hu
    cl592 p0
  have cl595 : col 36 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl594 hu
    let p1 := fun hu => cl593 hu
    cl146 p0 p1 a0
  have cl596 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl408 a0 hu
    cl595 p0
  have cl597 : col 42 = 2 → False := fun a0 =>
    let p0 := fun hu => cl429 hu a0
    cl595 p0
  have cl598 : col 31 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl596 hu
    cl126 a0 p0 p1
  have cl599 : col 42 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl573 hu
    let p1 := fun hu => cl597 hu
    cl170 p0 a0 p1
  have cl600 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl295 a0 hu
    cl598 p0
  have cl601 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl299 a0 hu
    cl599 p0
  have cl602 : False := 
    let p0 := fun hu => cl600 hu
    let p1 := fun hu => cl601 hu
    let p2 := fun hu => cl566 hu
    cl50 p0 p1 p2
  exact cl602
