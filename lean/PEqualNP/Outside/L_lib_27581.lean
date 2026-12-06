import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27581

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

end PEqualNP.Outside.L_lib_27581

open PEqualNP.Outside.L_lib_27581 in
theorem PEqualNP.Outside.L_lib_27581 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 8), (0, 13), (0, 16), (0, 37), (1, 11), (1, 19), (1, 41), (2, 9), (2, 33), (2, 44), (3, 11), (3, 41), (3, 46), (4, 6), (4, 21), (4, 28), (4, 31), (5, 23), (5, 27), (5, 30), (5, 38), (6, 7), (6, 29), (6, 44), (7, 14), (7, 15), (7, 28), (8, 18), (8, 25), (8, 42), (9, 10), (9, 13), (9, 17), (9, 22), (9, 24), (9, 26), (9, 34), (9, 36), (9, 37), (9, 40), (9, 45), (9, 47), (10, 29), (10, 44), (11, 39), (11, 42), (12, 19), (12, 33), (12, 39), (12, 41), (13, 30), (14, 23), (14, 29), (14, 38), (15, 22), (15, 38), (15, 40), (16, 18), (16, 27), (16, 30), (17, 21), (17, 25), (18, 32), (18, 43), (19, 33), (19, 41), (19, 46), (20, 21), (20, 25), (20, 31), (20, 42), (21, 47), (22, 35), (23, 36), (23, 45), (24, 35), (24, 43), (25, 37), (26, 32), (26, 43), (27, 35), (27, 43), (28, 40), (28, 47), (29, 45), (30, 36), (31, 33), (31, 44), (32, 34), (32, 42), (33, 34), (35, 38), (39, 46)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h_uv : col0 12 ≠ col0 19 := h0 (12, 19) (by decide)
  let col : ℕ → Fin 3 := fun n => perm (col0 12) (col0 19) (col0 n)
  have h : ∀ e ∈ ([(0, 8), (0, 13), (0, 16), (0, 37), (1, 11), (1, 19), (1, 41), (2, 9), (2, 33), (2, 44), (3, 11), (3, 41), (3, 46), (4, 6), (4, 21), (4, 28), (4, 31), (5, 23), (5, 27), (5, 30), (5, 38), (6, 7), (6, 29), (6, 44), (7, 14), (7, 15), (7, 28), (8, 18), (8, 25), (8, 42), (9, 10), (9, 13), (9, 17), (9, 22), (9, 24), (9, 26), (9, 34), (9, 36), (9, 37), (9, 40), (9, 45), (9, 47), (10, 29), (10, 44), (11, 39), (11, 42), (12, 19), (12, 33), (12, 39), (12, 41), (13, 30), (14, 23), (14, 29), (14, 38), (15, 22), (15, 38), (15, 40), (16, 18), (16, 27), (16, 30), (17, 21), (17, 25), (18, 32), (18, 43), (19, 33), (19, 41), (19, 46), (20, 21), (20, 25), (20, 31), (20, 42), (21, 47), (22, 35), (23, 36), (23, 45), (24, 35), (24, 43), (25, 37), (26, 32), (26, 43), (27, 35), (27, 43), (28, 40), (28, 47), (29, 45), (30, 36), (31, 33), (31, 44), (32, 34), (32, 42), (33, 34), (35, 38), (39, 46)] : List (ℕ × ℕ)), col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 12) (col0 19) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 12 = 0 := perm_left (col0 12) (col0 19)
  have cv0 : col 19 = 1 := perm_right (col0 12) (col0 19) h_uv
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
  have ⟨e88, h⟩ := peel h
  have ⟨e89, h⟩ := peel h
  have ⟨e90, h⟩ := peel h
  have ⟨e91, h⟩ := peel h
  have e92 := (peel h).1
  have cl0 : col 12 ≠ 0 → False := fun h => h cu0
  have cl1 : col 19 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl3 : col 0 = 0 → col 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl4 : col 0 = 0 → col 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl5 : col 0 = 1 → col 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl7 : col 1 = 0 → col 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl8 : col 1 = 0 → col 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl9 : col 1 = 1 → col 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl11 : col 2 = 0 → col 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl12 : col 2 = 0 → col 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl13 : col 2 = 1 → col 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl15 : col 3 = 0 → col 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl19 : col 4 = 0 → col 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl20 : col 4 = 0 → col 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl21 : col 4 = 1 → col 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl23 : col 5 = 0 → col 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl24 : col 5 = 0 → col 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl25 : col 5 = 1 → col 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl27 : col 6 = 0 → col 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl28 : col 6 = 0 → col 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl29 : col 6 = 1 → col 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl31 : col 7 = 0 → col 7 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl32 : col 7 = 0 → col 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl33 : col 7 = 1 → col 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl35 : col 8 = 0 → col 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl36 : col 8 = 0 → col 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl37 : col 8 = 1 → col 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl39 : col 9 = 0 → col 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl40 : col 9 = 0 → col 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl41 : col 9 = 1 → col 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl43 : col 10 = 0 → col 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl44 : col 10 = 0 → col 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl45 : col 10 = 1 → col 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl47 : col 11 = 0 → col 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl48 : col 11 = 0 → col 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl49 : col 11 = 1 → col 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl51 : col 12 = 0 → col 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl52 : col 12 = 0 → col 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl53 : col 12 = 1 → col 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl55 : col 13 = 0 → col 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl56 : col 13 = 0 → col 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl57 : col 13 = 1 → col 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl59 : col 14 = 0 → col 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl60 : col 14 = 0 → col 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl61 : col 14 = 1 → col 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl63 : col 15 = 0 → col 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl64 : col 15 = 0 → col 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl65 : col 15 = 1 → col 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl67 : col 16 = 0 → col 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl68 : col 16 = 0 → col 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl69 : col 16 = 1 → col 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl72 : col 17 = 0 → col 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl73 : col 17 = 1 → col 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl75 : col 18 = 0 → col 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl76 : col 18 = 0 → col 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl77 : col 18 = 1 → col 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl79 : col 19 = 0 → col 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl80 : col 19 = 0 → col 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl81 : col 19 = 1 → col 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl83 : col 20 = 0 → col 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl84 : col 20 = 0 → col 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl85 : col 20 = 1 → col 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl87 : col 21 = 0 → col 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl88 : col 21 = 0 → col 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl89 : col 21 = 1 → col 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl91 : col 22 = 0 → col 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl92 : col 22 = 0 → col 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl93 : col 22 = 1 → col 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl95 : col 23 = 0 → col 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl96 : col 23 = 0 → col 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl97 : col 23 = 1 → col 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl99 : col 24 = 0 → col 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl100 : col 24 = 0 → col 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl101 : col 24 = 1 → col 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl103 : col 25 = 0 → col 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl104 : col 25 = 0 → col 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl105 : col 25 = 1 → col 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl107 : col 26 = 0 → col 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl108 : col 26 = 0 → col 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl109 : col 26 = 1 → col 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl111 : col 27 = 0 → col 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl112 : col 27 = 0 → col 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl113 : col 27 = 1 → col 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl115 : col 28 = 0 → col 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl116 : col 28 = 0 → col 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl117 : col 28 = 1 → col 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl119 : col 29 = 0 → col 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl120 : col 29 = 0 → col 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl121 : col 29 = 1 → col 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl123 : col 30 = 0 → col 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl125 : col 30 = 1 → col 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl127 : col 31 = 0 → col 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl129 : col 31 = 1 → col 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl131 : col 32 = 0 → col 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl132 : col 32 = 0 → col 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl133 : col 32 = 1 → col 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl135 : col 33 = 0 → col 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl136 : col 33 = 0 → col 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl137 : col 33 = 1 → col 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl139 : col 34 = 0 → col 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl140 : col 34 = 0 → col 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl141 : col 34 = 1 → col 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl143 : col 35 = 0 → col 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl144 : col 35 = 0 → col 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl145 : col 35 = 1 → col 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl147 : col 36 = 0 → col 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl148 : col 36 = 0 → col 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl149 : col 36 = 1 → col 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl151 : col 37 = 0 → col 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl152 : col 37 = 0 → col 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl153 : col 37 = 1 → col 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl155 : col 38 = 0 → col 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl156 : col 38 = 0 → col 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl157 : col 38 = 1 → col 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl159 : col 39 = 0 → col 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl160 : col 39 = 0 → col 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl161 : col 39 = 1 → col 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl163 : col 40 = 0 → col 40 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl164 : col 40 = 0 → col 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl165 : col 40 = 1 → col 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl167 : col 41 = 0 → col 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl168 : col 41 = 0 → col 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl169 : col 41 = 1 → col 41 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl171 : col 42 = 0 → col 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl172 : col 42 = 0 → col 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl173 : col 42 = 1 → col 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl174 : col 43 ≠ 0 → col 43 ≠ 1 → col 43 ≠ 2 → False := fun h0 h1 h2 => fc (col 43) h0 h1 h2
  have cl175 : col 43 = 0 → col 43 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl176 : col 43 = 0 → col 43 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl177 : col 43 = 1 → col 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl178 : col 44 ≠ 0 → col 44 ≠ 1 → col 44 ≠ 2 → False := fun h0 h1 h2 => fc (col 44) h0 h1 h2
  have cl179 : col 44 = 0 → col 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl180 : col 44 = 0 → col 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl181 : col 44 = 1 → col 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl182 : col 45 ≠ 0 → col 45 ≠ 1 → col 45 ≠ 2 → False := fun h0 h1 h2 => fc (col 45) h0 h1 h2
  have cl183 : col 45 = 0 → col 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl184 : col 45 = 0 → col 45 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl185 : col 45 = 1 → col 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl186 : col 46 ≠ 0 → col 46 ≠ 1 → col 46 ≠ 2 → False := fun h0 h1 h2 => fc (col 46) h0 h1 h2
  have cl187 : col 46 = 0 → col 46 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl188 : col 46 = 0 → col 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl189 : col 46 = 1 → col 46 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl190 : col 47 ≠ 0 → col 47 ≠ 1 → col 47 ≠ 2 → False := fun h0 h1 h2 => fc (col 47) h0 h1 h2
  have cl191 : col 47 = 0 → col 47 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl192 : col 47 = 0 → col 47 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl193 : col 47 = 1 → col 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl194 : col 0 = 0 → col 8 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl195 : col 0 = 1 → col 8 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl196 : col 0 = 2 → col 8 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl197 : col 0 = 0 → col 13 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl198 : col 0 = 1 → col 13 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl199 : col 0 = 2 → col 13 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl200 : col 0 = 0 → col 16 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl201 : col 0 = 1 → col 16 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl202 : col 0 = 2 → col 16 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl203 : col 0 = 0 → col 37 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl204 : col 0 = 1 → col 37 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl205 : col 0 = 2 → col 37 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl206 : col 1 = 0 → col 11 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl207 : col 1 = 1 → col 11 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl208 : col 1 = 2 → col 11 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl209 : col 1 = 0 → col 19 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl210 : col 1 = 1 → col 19 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl211 : col 1 = 2 → col 19 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl212 : col 1 = 0 → col 41 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl213 : col 1 = 1 → col 41 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl214 : col 1 = 2 → col 41 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl215 : col 2 = 0 → col 9 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl216 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl217 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl218 : col 2 = 0 → col 33 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl219 : col 2 = 1 → col 33 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl220 : col 2 = 2 → col 33 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl221 : col 2 = 0 → col 44 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl222 : col 2 = 1 → col 44 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl223 : col 2 = 2 → col 44 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl224 : col 3 = 0 → col 11 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl225 : col 3 = 1 → col 11 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl226 : col 3 = 2 → col 11 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl227 : col 3 = 0 → col 41 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl228 : col 3 = 1 → col 41 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl229 : col 3 = 2 → col 41 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl230 : col 3 = 0 → col 46 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl231 : col 3 = 1 → col 46 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl232 : col 3 = 2 → col 46 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl233 : col 4 = 0 → col 6 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl234 : col 4 = 1 → col 6 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl235 : col 4 = 2 → col 6 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl236 : col 4 = 0 → col 21 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl237 : col 4 = 1 → col 21 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl238 : col 4 = 2 → col 21 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl239 : col 4 = 0 → col 28 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl240 : col 4 = 1 → col 28 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl241 : col 4 = 2 → col 28 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl242 : col 4 = 0 → col 31 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl243 : col 4 = 1 → col 31 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl244 : col 4 = 2 → col 31 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl245 : col 5 = 0 → col 23 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl246 : col 5 = 1 → col 23 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl247 : col 5 = 2 → col 23 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl248 : col 5 = 0 → col 27 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl249 : col 5 = 1 → col 27 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl250 : col 5 = 2 → col 27 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl251 : col 5 = 0 → col 30 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl252 : col 5 = 1 → col 30 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl253 : col 5 = 2 → col 30 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl254 : col 5 = 0 → col 38 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl255 : col 5 = 1 → col 38 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl256 : col 5 = 2 → col 38 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl257 : col 6 = 0 → col 7 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl258 : col 6 = 1 → col 7 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl259 : col 6 = 2 → col 7 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl260 : col 6 = 0 → col 29 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl261 : col 6 = 1 → col 29 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl262 : col 6 = 2 → col 29 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl263 : col 6 = 0 → col 44 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl264 : col 6 = 1 → col 44 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl265 : col 6 = 2 → col 44 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl266 : col 7 = 0 → col 14 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl267 : col 7 = 1 → col 14 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl268 : col 7 = 2 → col 14 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl269 : col 7 = 0 → col 15 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl270 : col 7 = 1 → col 15 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl271 : col 7 = 2 → col 15 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl272 : col 7 = 0 → col 28 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl273 : col 7 = 1 → col 28 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl274 : col 7 = 2 → col 28 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl275 : col 8 = 0 → col 18 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl276 : col 8 = 1 → col 18 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl277 : col 8 = 2 → col 18 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl278 : col 8 = 0 → col 25 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl279 : col 8 = 1 → col 25 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl280 : col 8 = 2 → col 25 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl281 : col 8 = 0 → col 42 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl282 : col 8 = 1 → col 42 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl283 : col 8 = 2 → col 42 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl284 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl285 : col 9 = 1 → col 10 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl286 : col 9 = 2 → col 10 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl287 : col 9 = 0 → col 13 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl288 : col 9 = 1 → col 13 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl289 : col 9 = 2 → col 13 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl290 : col 9 = 0 → col 17 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl291 : col 9 = 1 → col 17 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl292 : col 9 = 2 → col 17 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl293 : col 9 = 0 → col 22 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl294 : col 9 = 1 → col 22 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl295 : col 9 = 2 → col 22 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl296 : col 9 = 0 → col 24 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl297 : col 9 = 1 → col 24 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl298 : col 9 = 2 → col 24 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl299 : col 9 = 0 → col 26 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl300 : col 9 = 1 → col 26 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl301 : col 9 = 2 → col 26 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl302 : col 9 = 0 → col 34 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl303 : col 9 = 1 → col 34 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl304 : col 9 = 2 → col 34 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl305 : col 9 = 0 → col 36 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl306 : col 9 = 1 → col 36 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl307 : col 9 = 2 → col 36 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl308 : col 9 = 0 → col 37 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl309 : col 9 = 1 → col 37 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl310 : col 9 = 2 → col 37 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl311 : col 9 = 0 → col 40 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl312 : col 9 = 1 → col 40 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl313 : col 9 = 2 → col 40 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl314 : col 9 = 0 → col 45 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl315 : col 9 = 1 → col 45 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl316 : col 9 = 2 → col 45 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl317 : col 9 = 0 → col 47 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl318 : col 9 = 1 → col 47 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl319 : col 9 = 2 → col 47 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl320 : col 10 = 0 → col 29 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl321 : col 10 = 1 → col 29 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl322 : col 10 = 2 → col 29 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl323 : col 10 = 0 → col 44 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl324 : col 10 = 1 → col 44 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl325 : col 10 = 2 → col 44 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl326 : col 11 = 0 → col 39 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl327 : col 11 = 1 → col 39 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl328 : col 11 = 2 → col 39 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl329 : col 11 = 0 → col 42 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl330 : col 11 = 1 → col 42 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl331 : col 11 = 2 → col 42 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl332 : col 12 = 0 → col 19 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl333 : col 12 = 1 → col 19 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl334 : col 12 = 2 → col 19 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl335 : col 12 = 0 → col 33 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl336 : col 12 = 1 → col 33 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl337 : col 12 = 2 → col 33 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl338 : col 12 = 0 → col 39 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl339 : col 12 = 1 → col 39 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl340 : col 12 = 2 → col 39 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl341 : col 12 = 0 → col 41 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl342 : col 12 = 1 → col 41 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl343 : col 12 = 2 → col 41 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl344 : col 13 = 0 → col 30 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl345 : col 13 = 1 → col 30 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl346 : col 13 = 2 → col 30 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl347 : col 14 = 0 → col 23 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl348 : col 14 = 1 → col 23 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl349 : col 14 = 2 → col 23 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl350 : col 14 = 0 → col 29 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl351 : col 14 = 1 → col 29 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl352 : col 14 = 2 → col 29 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl353 : col 14 = 0 → col 38 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl354 : col 14 = 1 → col 38 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl355 : col 14 = 2 → col 38 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl356 : col 15 = 0 → col 22 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl357 : col 15 = 1 → col 22 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl358 : col 15 = 2 → col 22 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl359 : col 15 = 0 → col 38 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl360 : col 15 = 1 → col 38 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl361 : col 15 = 2 → col 38 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl362 : col 15 = 0 → col 40 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl363 : col 15 = 1 → col 40 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl364 : col 15 = 2 → col 40 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl365 : col 16 = 0 → col 18 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl366 : col 16 = 1 → col 18 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl367 : col 16 = 2 → col 18 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl368 : col 16 = 0 → col 27 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl369 : col 16 = 1 → col 27 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl370 : col 16 = 2 → col 27 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl371 : col 16 = 0 → col 30 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl372 : col 16 = 1 → col 30 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl373 : col 16 = 2 → col 30 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl374 : col 17 = 0 → col 21 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl375 : col 17 = 1 → col 21 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl376 : col 17 = 2 → col 21 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl377 : col 17 = 0 → col 25 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl378 : col 17 = 1 → col 25 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl379 : col 17 = 2 → col 25 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl380 : col 18 = 0 → col 32 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl381 : col 18 = 1 → col 32 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl382 : col 18 = 2 → col 32 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl383 : col 18 = 0 → col 43 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl384 : col 18 = 1 → col 43 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl385 : col 18 = 2 → col 43 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl386 : col 19 = 0 → col 33 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl387 : col 19 = 1 → col 33 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl388 : col 19 = 2 → col 33 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl389 : col 19 = 0 → col 41 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl390 : col 19 = 1 → col 41 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl391 : col 19 = 2 → col 41 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl392 : col 19 = 0 → col 46 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl393 : col 19 = 1 → col 46 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl394 : col 19 = 2 → col 46 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl395 : col 20 = 0 → col 21 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl396 : col 20 = 1 → col 21 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl397 : col 20 = 2 → col 21 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl398 : col 20 = 0 → col 25 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl399 : col 20 = 1 → col 25 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl400 : col 20 = 2 → col 25 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl401 : col 20 = 0 → col 31 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl402 : col 20 = 1 → col 31 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl403 : col 20 = 2 → col 31 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl404 : col 20 = 0 → col 42 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl405 : col 20 = 1 → col 42 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl406 : col 20 = 2 → col 42 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl407 : col 21 = 0 → col 47 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl408 : col 21 = 1 → col 47 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl409 : col 21 = 2 → col 47 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl410 : col 22 = 0 → col 35 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl411 : col 22 = 1 → col 35 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl412 : col 22 = 2 → col 35 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl413 : col 23 = 0 → col 36 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl414 : col 23 = 1 → col 36 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl415 : col 23 = 2 → col 36 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl416 : col 23 = 0 → col 45 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl417 : col 23 = 1 → col 45 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl418 : col 23 = 2 → col 45 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl419 : col 24 = 0 → col 35 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl420 : col 24 = 1 → col 35 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl421 : col 24 = 2 → col 35 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl422 : col 24 = 0 → col 43 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl423 : col 24 = 1 → col 43 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl424 : col 24 = 2 → col 43 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl425 : col 25 = 0 → col 37 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl426 : col 25 = 1 → col 37 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl427 : col 25 = 2 → col 37 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl428 : col 26 = 0 → col 32 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl429 : col 26 = 1 → col 32 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl430 : col 26 = 2 → col 32 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl431 : col 26 = 0 → col 43 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl432 : col 26 = 1 → col 43 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl433 : col 26 = 2 → col 43 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl434 : col 27 = 0 → col 35 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl435 : col 27 = 1 → col 35 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl436 : col 27 = 2 → col 35 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl437 : col 27 = 0 → col 43 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl438 : col 27 = 1 → col 43 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl439 : col 27 = 2 → col 43 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl440 : col 28 = 0 → col 40 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl441 : col 28 = 1 → col 40 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl442 : col 28 = 2 → col 40 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl443 : col 28 = 0 → col 47 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl444 : col 28 = 1 → col 47 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl445 : col 28 = 2 → col 47 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl446 : col 29 = 0 → col 45 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl447 : col 29 = 1 → col 45 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl448 : col 29 = 2 → col 45 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl449 : col 30 = 0 → col 36 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl450 : col 30 = 1 → col 36 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl451 : col 30 = 2 → col 36 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl452 : col 31 = 0 → col 33 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl453 : col 31 = 1 → col 33 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl454 : col 31 = 2 → col 33 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl455 : col 31 = 0 → col 44 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have cl456 : col 31 = 1 → col 44 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have cl457 : col 31 = 2 → col 44 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have cl458 : col 32 = 0 → col 34 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have cl459 : col 32 = 1 → col 34 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have cl460 : col 32 = 2 → col 34 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have cl461 : col 32 = 0 → col 42 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have cl462 : col 32 = 1 → col 42 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have cl463 : col 32 = 2 → col 42 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have cl464 : col 33 = 0 → col 34 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have cl465 : col 33 = 1 → col 34 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have cl466 : col 33 = 2 → col 34 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have cl467 : col 35 = 0 → col 38 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have cl468 : col 35 = 1 → col 38 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have cl469 : col 35 = 2 → col 38 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have cl470 : col 39 = 0 → col 46 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have cl471 : col 39 = 1 → col 46 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have cl472 : col 39 = 2 → col 46 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have cl473 : col 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl51 p0 a0
  have cl474 : col 12 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl52 p0 a0
  have cl475 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl79 a0 p0
  have cl476 : col 19 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl81 p0 a0
  have cl477 : col 1 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl210 a0 p0
  have cl478 : col 33 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl335 p0 a0
  have cl479 : col 39 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl338 p0 a0
  have cl480 : col 41 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl341 p0 a0
  have cl481 : col 33 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl387 p0 a0
  have cl482 : col 33 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl481 hu
    let p1 := fun hu => cl478 hu
    cl134 p1 p0 a0
  have cl483 : col 2 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl482 hu)
    cl220 a0 p0
  have cl484 : col 41 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl390 p0 a0
  have cl485 : col 41 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl484 hu
    let p1 := fun hu => cl480 hu
    cl166 p1 p0 a0
  have cl486 : col 1 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl485 hu)
    cl214 a0 p0
  have cl487 : col 3 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl485 hu)
    cl229 a0 p0
  have cl488 : col 1 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl486 hu
    let p1 := fun hu => cl477 hu
    cl6 a0 p1 p0
  have cl489 : col 11 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl488 hu)
    cl206 p0 a0
  have cl490 : col 46 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl393 p0 a0
  have cl491 : col 31 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl482 hu)
    cl454 a0 p0
  have cl492 : col 34 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl482 hu)
    cl466 p0 a0
  have cl493 : col 35 = 1 → col 38 = 2 → col 43 = 2 → col 10 ≠ 2 → col 45 = 2 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl355 hu a1
    let p1 := fun hu => cl256 hu a1
    let p2 := fun hu => cl439 hu a2
    let p3 := fun hu => cl424 hu a2
    let p4 := fun hu => cl448 hu a4
    let p5 := fun hu => cl418 hu a4
    let p6 := fun hu => cl420 hu a0
    let p7 := fun hu => cl435 hu a0
    let p8 := of_not_ne (fun hu => cl98 hu p6 p3)
    let p9 := of_not_ne (fun hu => cl110 hu p7 p2)
    let p10 := fun hu => cl296 hu p8
    let p11 := fun hu => cl248 hu p9
    let p12 := of_not_ne (fun hu => cl38 p10 hu a5)
    let p13 := of_not_ne (fun hu => cl22 p11 hu p1)
    let p14 := fun hu => cl285 p12 hu
    let p15 := fun hu => cl246 p13 hu
    let p16 := of_not_ne (fun hu => cl42 hu p14 a3)
    let p17 := of_not_ne (fun hu => cl94 hu p15 p5)
    let p18 := fun hu => cl320 p16 hu
    let p19 := fun hu => cl347 hu p17
    let p20 := of_not_ne (fun hu => cl118 p18 hu p4)
    let p21 := of_not_ne (fun hu => cl58 p19 hu p0)
    cl351 p21 p20
  have cl494 : col 38 = 2 → col 43 = 2 → col 10 ≠ 2 → col 45 = 2 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl439 hu a1
    let p1 := fun hu => cl424 hu a1
    let p2 := fun hu => cl448 hu a3
    let p3 := fun hu => cl418 hu a3
    let p4 := fun hu => cl256 hu a0
    let p5 := fun hu => cl355 hu a0
    let p6 := fun hu => cl469 hu a0
    let p7 := fun hu => cl493 hu a0 a1 a2 a3 a4
    let p8 := of_not_ne (fun hu => cl142 hu p7 p6)
    let p9 := fun hu => cl419 hu p8
    let p10 := fun hu => cl434 hu p8
    let p11 := of_not_ne (fun hu => cl98 p9 hu p1)
    let p12 := of_not_ne (fun hu => cl110 p10 hu p0)
    let p13 := fun hu => cl297 hu p11
    let p14 := fun hu => cl249 hu p12
    let p15 := of_not_ne (fun hu => cl38 hu p13 a4)
    let p16 := of_not_ne (fun hu => cl22 hu p14 p4)
    let p17 := fun hu => cl284 p15 hu
    let p18 := fun hu => cl245 p16 hu
    let p19 := of_not_ne (fun hu => cl42 p17 hu a2)
    let p20 := of_not_ne (fun hu => cl94 p18 hu p3)
    let p21 := fun hu => cl321 p19 hu
    let p22 := fun hu => cl348 hu p20
    let p23 := of_not_ne (fun hu => cl118 hu p21 p2)
    let p24 := of_not_ne (fun hu => cl58 hu p22 p5)
    cl350 p24 p23
  have cl495 : col 15 = 1 → col 22 ≠ 0 → col 35 ≠ 1 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl357 a0 hu
    let p1 := fun hu => cl360 a0 hu
    let p2 := of_not_ne (fun hu => cl90 a1 p0 hu)
    let p3 := of_not_ne (fun hu => cl154 hu p1 a3)
    let p4 := fun hu => cl412 p2 hu
    let p5 := fun hu => cl467 hu p3
    cl142 p5 a2 p4
  have cl496 : col 29 = 0 → col 35 ≠ 1 → col 15 ≠ 2 → col 38 ≠ 2 → col 44 = 2 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl325 hu a4
    let p1 := fun hu => cl265 hu a4
    let p2 := fun hu => cl260 hu a0
    let p3 := fun hu => cl320 hu a0
    let p4 := fun hu => cl350 hu a0
    let p5 := of_not_ne (fun hu => cl26 p2 hu p1)
    let p6 := of_not_ne (fun hu => cl42 p3 hu p0)
    let p7 := fun hu => cl258 p5 hu
    let p8 := fun hu => cl285 hu p6
    let p9 := of_not_ne (fun hu => cl38 hu p8 a5)
    let p10 := fun hu => cl293 p9 hu
    let p11 := fun hu => cl495 hu p10 a1 a3
    let p12 := of_not_ne (fun hu => cl62 hu p11 a2)
    let p13 := fun hu => cl269 hu p12
    let p14 := fun hu => cl359 p12 hu
    let p15 := of_not_ne (fun hu => cl30 p13 p7 hu)
    let p16 := of_not_ne (fun hu => cl154 p14 hu a3)
    let p17 := fun hu => cl268 p15 hu
    let p18 := fun hu => cl354 hu p16
    cl58 p4 p18 p17
  have cl497 : col 35 ≠ 1 → col 15 ≠ 2 → col 38 ≠ 2 → col 24 ≠ 2 → col 44 = 2 → col 29 ≠ 2 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl325 hu a4
    let p1 := fun hu => cl265 hu a4
    let p2 := fun hu => cl496 hu a0 a1 a2 a4 a6
    let p3 := of_not_ne (fun hu => cl118 p2 hu a5)
    let p4 := fun hu => cl261 hu p3
    let p5 := fun hu => cl321 hu p3
    let p6 := fun hu => cl351 hu p3
    let p7 := of_not_ne (fun hu => cl26 hu p4 p1)
    let p8 := of_not_ne (fun hu => cl42 hu p5 p0)
    let p9 := fun hu => cl257 p7 hu
    let p10 := fun hu => cl284 hu p8
    let p11 := of_not_ne (fun hu => cl38 p10 hu a6)
    let p12 := fun hu => cl294 p11 hu
    let p13 := fun hu => cl297 p11 hu
    let p14 := of_not_ne (fun hu => cl98 hu p13 a3)
    let p15 := fun hu => cl419 p14 hu
    let p16 := of_not_ne (fun hu => cl142 p15 a0 hu)
    let p17 := fun hu => cl412 hu p16
    let p18 := of_not_ne (fun hu => cl90 hu p12 p17)
    let p19 := fun hu => cl356 hu p18
    let p20 := of_not_ne (fun hu => cl62 p19 hu a1)
    let p21 := fun hu => cl270 hu p20
    let p22 := fun hu => cl360 p20 hu
    let p23 := of_not_ne (fun hu => cl30 p9 p21 hu)
    let p24 := of_not_ne (fun hu => cl154 hu p22 a2)
    let p25 := fun hu => cl268 p23 hu
    let p26 := fun hu => cl353 hu p24
    cl58 p26 p6 p25
  have cl498 : col 15 ≠ 2 → col 38 ≠ 2 → col 24 ≠ 2 → col 44 = 2 → col 29 ≠ 2 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl325 hu a3
    let p1 := fun hu => cl265 hu a3
    let p2 := of_not_ne (fun hu => cl497 hu a0 a1 a2 a3 a4 a5)
    let p3 := fun hu => cl420 hu p2
    let p4 := fun hu => cl468 p2 hu
    let p5 := of_not_ne (fun hu => cl98 hu p3 a2)
    let p6 := of_not_ne (fun hu => cl154 hu p4 a1)
    let p7 := fun hu => cl296 hu p5
    let p8 := fun hu => cl353 hu p6
    let p9 := fun hu => cl359 hu p6
    let p10 := of_not_ne (fun hu => cl38 p7 hu a5)
    let p11 := of_not_ne (fun hu => cl62 p9 hu a0)
    let p12 := fun hu => cl285 p10 hu
    let p13 := fun hu => cl270 hu p11
    let p14 := of_not_ne (fun hu => cl42 hu p12 p0)
    let p15 := fun hu => cl320 p14 hu
    let p16 := of_not_ne (fun hu => cl118 p15 hu a4)
    let p17 := fun hu => cl261 hu p16
    let p18 := fun hu => cl351 hu p16
    let p19 := of_not_ne (fun hu => cl26 hu p17 p1)
    let p20 := of_not_ne (fun hu => cl58 p8 p18 hu)
    let p21 := fun hu => cl257 p19 hu
    let p22 := fun hu => cl268 hu p20
    cl30 p21 p13 p22
  have cl499 : col 9 = 1 → col 15 = 2 → col 44 = 2 → col 29 ≠ 2 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl364 a1 hu
    let p1 := fun hu => cl271 hu a1
    let p2 := fun hu => cl325 hu a2
    let p3 := fun hu => cl265 hu a2
    let p4 := fun hu => cl285 a0 hu
    let p5 := fun hu => cl312 a0 hu
    let p6 := of_not_ne (fun hu => cl42 hu p4 p2)
    let p7 := of_not_ne (fun hu => cl162 hu p5 p0)
    let p8 := fun hu => cl320 p6 hu
    let p9 := fun hu => cl440 hu p7
    let p10 := of_not_ne (fun hu => cl118 p8 hu a3)
    let p11 := of_not_ne (fun hu => cl114 p9 hu a4)
    let p12 := fun hu => cl261 hu p10
    let p13 := fun hu => cl273 hu p11
    let p14 := of_not_ne (fun hu => cl26 hu p12 p3)
    let p15 := of_not_ne (fun hu => cl30 hu p13 p1)
    cl257 p14 p15
  have cl500 : col 15 = 2 → col 44 = 2 → col 29 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl325 hu a1
    let p1 := fun hu => cl265 hu a1
    let p2 := fun hu => cl445 hu a3
    let p3 := fun hu => cl319 hu a3
    let p4 := fun hu => cl271 hu a0
    let p5 := fun hu => cl364 a0 hu
    let p6 := fun hu => cl499 hu a0 a1 a2 p2
    let p7 := of_not_ne (fun hu => cl38 hu p6 p3)
    let p8 := fun hu => cl284 p7 hu
    let p9 := fun hu => cl311 p7 hu
    let p10 := of_not_ne (fun hu => cl42 p8 hu p0)
    let p11 := of_not_ne (fun hu => cl162 p9 hu p5)
    let p12 := fun hu => cl321 p10 hu
    let p13 := fun hu => cl441 hu p11
    let p14 := of_not_ne (fun hu => cl118 hu p12 a2)
    let p15 := of_not_ne (fun hu => cl114 hu p13 p2)
    let p16 := fun hu => cl260 hu p14
    let p17 := fun hu => cl272 hu p15
    let p18 := of_not_ne (fun hu => cl26 p16 hu p1)
    let p19 := of_not_ne (fun hu => cl30 p17 hu p4)
    cl258 p18 p19
  have cl501 : col 27 = 0 → col 9 = 0 → col 43 ≠ 2 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl302 a1 hu
    let p2 := of_not_ne (fun hu => cl138 p1 hu p0)
    let p3 := fun hu => cl459 hu p2
    let p4 := fun hu => cl308 a1 hu
    let p5 := fun hu => cl299 a1 hu
    let p6 := fun hu => cl290 a1 hu
    let p7 := fun hu => cl368 hu a0
    let p8 := fun hu => cl437 a0 hu
    let p9 := of_not_ne (fun hu => cl174 p8 hu a2)
    let p10 := fun hu => cl384 hu p9
    let p11 := fun hu => cl432 hu p9
    let p12 := of_not_ne (fun hu => cl106 p5 p11 hu)
    let p13 := fun hu => cl430 p12 hu
    let p14 := of_not_ne (fun hu => cl130 hu p3 p13)
    let p15 := fun hu => cl380 hu p14
    let p16 := fun hu => cl461 p14 hu
    let p17 := of_not_ne (fun hu => cl74 p15 p10 hu)
    let p18 := of_not_ne (fun hu => cl170 p16 hu a3)
    let p19 := fun hu => cl277 hu p17
    let p20 := fun hu => cl367 hu p17
    let p21 := fun hu => cl282 hu p18
    let p22 := fun hu => cl405 hu p18
    let p23 := of_not_ne (fun hu => cl34 hu p21 p19)
    let p24 := of_not_ne (fun hu => cl66 p7 hu p20)
    let p25 := fun hu => cl194 hu p23
    let p26 := fun hu => cl278 p23 hu
    let p27 := fun hu => cl201 hu p24
    let p28 := of_not_ne (fun hu => cl2 p25 p27 hu)
    let p29 := fun hu => cl205 p28 hu
    let p30 := of_not_ne (fun hu => cl150 p4 hu p29)
    let p31 := fun hu => cl426 hu p30
    let p32 := of_not_ne (fun hu => cl102 p26 p31 hu)
    let p33 := fun hu => cl379 hu p32
    let p34 := fun hu => cl400 hu p32
    let p35 := of_not_ne (fun hu => cl70 p6 hu p33)
    let p36 := of_not_ne (fun hu => cl82 hu p22 p34)
    let p37 := fun hu => cl375 p35 hu
    let p38 := fun hu => cl395 p36 hu
    cl86 p38 p37 a4
  have cl502 : col 25 = 2 → col 20 ≠ 1 → col 17 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl379 hu a0
    let p1 := fun hu => cl400 hu a0
    let p2 := of_not_ne (fun hu => cl70 a2 hu p0)
    let p3 := of_not_ne (fun hu => cl82 hu a1 p1)
    let p4 := fun hu => cl375 p2 hu
    let p5 := fun hu => cl395 p3 hu
    cl86 p5 p4 a3
  have cl503 : col 0 = 1 → col 30 ≠ 1 → col 16 ≠ 2 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl198 a0 hu
    let p1 := fun hu => cl201 a0 hu
    let p2 := of_not_ne (fun hu => cl54 a3 p0 hu)
    let p3 := of_not_ne (fun hu => cl66 hu p1 a2)
    let p4 := fun hu => cl346 p2 hu
    let p5 := fun hu => cl371 p3 hu
    cl122 p5 a1 p4
  have cl504 : col 42 = 1 → col 25 ≠ 1 → col 8 ≠ 2 → col 17 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl282 hu a0
    let p1 := fun hu => cl405 hu a0
    let p2 := of_not_ne (fun hu => cl34 hu p0 a2)
    let p3 := fun hu => cl502 hu p1 a3 a4
    let p4 := fun hu => cl278 p2 hu
    cl102 p4 a1 p3
  have cl505 : col 16 = 0 → col 0 ≠ 1 → col 32 ≠ 1 → col 37 ≠ 0 → col 17 ≠ 0 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl200 hu a0
    let p1 := fun hu => cl365 a0 hu
    let p2 := of_not_ne (fun hu => cl2 p0 a1 hu)
    let p3 := fun hu => cl196 p2 hu
    let p4 := fun hu => cl205 p2 hu
    let p5 := of_not_ne (fun hu => cl150 a3 hu p4)
    let p6 := fun hu => cl426 hu p5
    let p7 := fun hu => cl504 hu p6 p3 a4 a6
    let p8 := of_not_ne (fun hu => cl170 hu p7 a5)
    let p9 := fun hu => cl281 hu p8
    let p10 := fun hu => cl461 hu p8
    let p11 := of_not_ne (fun hu => cl34 p9 hu p3)
    let p12 := of_not_ne (fun hu => cl130 p10 a2 hu)
    let p13 := fun hu => cl276 p11 hu
    let p14 := fun hu => cl382 hu p12
    cl74 p1 p13 p14
  have cl506 : col 32 = 2 → col 18 ≠ 1 → col 26 ≠ 0 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl382 hu a0
    let p1 := fun hu => cl430 hu a0
    let p2 := of_not_ne (fun hu => cl74 hu a1 p0)
    let p3 := of_not_ne (fun hu => cl106 a2 hu p1)
    let p4 := fun hu => cl383 p2 hu
    let p5 := fun hu => cl432 p3 hu
    cl174 p4 p5 a3
  have cl507 : col 9 = 0 → col 38 ≠ 2 → col 44 = 2 → col 29 ≠ 2 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl500 hu a2 a3 a5
    let p2 := fun hu => cl319 hu a5
    let p3 := of_not_ne (fun hu => cl498 p1 a1 hu a2 a3 p2)
    let p4 := fun hu => cl424 p3 hu
    let p5 := fun hu => cl325 hu a2
    let p6 := fun hu => cl409 hu a5
    let p7 := fun hu => cl284 a0 hu
    let p8 := fun hu => cl287 a0 hu
    let p9 := fun hu => cl290 a0 hu
    let p10 := fun hu => cl299 a0 hu
    let p11 := fun hu => cl302 a0 hu
    let p12 := fun hu => cl308 a0 hu
    let p13 := of_not_ne (fun hu => cl42 p7 hu p5)
    let p14 := of_not_ne (fun hu => cl138 p11 hu p0)
    let p15 := fun hu => cl321 p13 hu
    let p16 := fun hu => cl459 hu p14
    let p17 := of_not_ne (fun hu => cl118 hu p15 a3)
    let p18 := of_not_ne (fun hu => cl496 p17 hu p1 a1 a2 p2)
    let p19 := fun hu => cl435 hu p18
    let p20 := fun hu => cl468 p18 hu
    let p21 := of_not_ne (fun hu => cl154 hu p20 a1)
    let p22 := fun hu => cl254 hu p21
    let p23 := fun hu => cl501 hu a0 p4 a4 p6
    let p24 := of_not_ne (fun hu => cl110 p23 p19 hu)
    let p25 := fun hu => cl250 hu p24
    let p26 := fun hu => cl370 hu p24
    let p27 := of_not_ne (fun hu => cl22 p22 hu p25)
    let p28 := fun hu => cl252 p27 hu
    let p29 := fun hu => cl503 hu p28 p26 p8
    let p30 := fun hu => cl505 hu p29 p16 p12 p9 a4 p6
    let p31 := of_not_ne (fun hu => cl66 p30 hu p26)
    let p32 := fun hu => cl366 p31 hu
    let p33 := fun hu => cl506 hu p32 p10 p4
    let p34 := of_not_ne (fun hu => cl130 hu p16 p33)
    let p35 := fun hu => cl380 hu p34
    let p36 := fun hu => cl461 p34 hu
    let p37 := of_not_ne (fun hu => cl74 p35 p32 hu)
    let p38 := of_not_ne (fun hu => cl170 p36 hu a4)
    let p39 := fun hu => cl277 hu p37
    let p40 := fun hu => cl282 hu p38
    let p41 := of_not_ne (fun hu => cl504 p38 hu p39 p9 p6)
    let p42 := of_not_ne (fun hu => cl34 hu p40 p39)
    let p43 := fun hu => cl426 p41 hu
    let p44 := fun hu => cl194 hu p42
    let p45 := of_not_ne (fun hu => cl150 p12 p43 hu)
    let p46 := of_not_ne (fun hu => cl2 p44 p29 hu)
    cl205 p46 p45
  have cl508 : col 25 = 2 → col 20 ≠ 0 → col 17 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl379 hu a0
    let p1 := fun hu => cl400 hu a0
    let p2 := of_not_ne (fun hu => cl70 hu a2 p0)
    let p3 := of_not_ne (fun hu => cl82 a1 hu p1)
    let p4 := fun hu => cl374 p2 hu
    let p5 := fun hu => cl396 p3 hu
    cl86 p4 p5 a3
  have cl509 : col 5 = 1 → col 7 ≠ 0 → col 14 ≠ 1 → col 38 ≠ 2 → col 15 ≠ 2 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl246 a0 hu
    let p1 := fun hu => cl255 a0 hu
    let p2 := of_not_ne (fun hu => cl94 hu p0 a5)
    let p3 := of_not_ne (fun hu => cl154 hu p1 a3)
    let p4 := fun hu => cl347 hu p2
    let p5 := fun hu => cl359 hu p3
    let p6 := of_not_ne (fun hu => cl58 p4 a2 hu)
    let p7 := of_not_ne (fun hu => cl62 p5 hu a4)
    let p8 := fun hu => cl268 hu p6
    let p9 := fun hu => cl270 hu p7
    cl30 a1 p9 p8
  have cl510 : col 38 = 0 → col 7 ≠ 0 → col 14 ≠ 1 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := fun hu => cl359 hu a0
    let p2 := of_not_ne (fun hu => cl58 p0 a2 hu)
    let p3 := of_not_ne (fun hu => cl62 p1 hu a3)
    let p4 := fun hu => cl268 hu p2
    let p5 := fun hu => cl270 hu p3
    cl30 a1 p5 p4
  have cl511 : col 42 = 0 → col 25 ≠ 0 → col 8 ≠ 2 → col 17 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl281 hu a0
    let p1 := fun hu => cl404 hu a0
    let p2 := fun hu => cl508 hu p1 a3 a4
    let p3 := of_not_ne (fun hu => cl34 p0 hu a2)
    let p4 := fun hu => cl279 p3 hu
    cl102 a1 p4 p2
  have cl512 : col 16 = 1 → col 27 ≠ 0 → col 5 ≠ 1 → col 32 ≠ 0 → col 37 ≠ 1 → col 17 ≠ 1 → col 13 ≠ 1 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl201 hu a0
    let p1 := fun hu => cl366 a0 hu
    let p2 := fun hu => cl369 a0 hu
    let p3 := fun hu => cl372 a0 hu
    let p4 := of_not_ne (fun hu => cl110 a1 p2 hu)
    let p5 := fun hu => cl250 hu p4
    let p6 := of_not_ne (fun hu => cl22 hu a2 p5)
    let p7 := fun hu => cl251 p6 hu
    let p8 := of_not_ne (fun hu => cl122 p7 p3 hu)
    let p9 := fun hu => cl346 hu p8
    let p10 := of_not_ne (fun hu => cl54 hu a6 p9)
    let p11 := fun hu => cl197 hu p10
    let p12 := of_not_ne (fun hu => cl2 p11 p0 hu)
    let p13 := fun hu => cl196 p12 hu
    let p14 := fun hu => cl205 p12 hu
    let p15 := of_not_ne (fun hu => cl150 hu a4 p14)
    let p16 := fun hu => cl425 hu p15
    let p17 := fun hu => cl511 hu p16 p13 a5 a8
    let p18 := of_not_ne (fun hu => cl170 p17 hu a7)
    let p19 := fun hu => cl282 hu p18
    let p20 := fun hu => cl462 hu p18
    let p21 := of_not_ne (fun hu => cl34 hu p19 p13)
    let p22 := of_not_ne (fun hu => cl130 a3 p20 hu)
    let p23 := fun hu => cl275 p21 hu
    let p24 := fun hu => cl382 hu p22
    cl74 p23 p1 p24
  have cl513 : col 32 = 2 → col 16 ≠ 1 → col 27 ≠ 0 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl382 hu a0
    let p1 := fun hu => cl430 hu a0
    let p2 := of_not_ne (fun hu => cl106 hu a3 p1)
    let p3 := fun hu => cl431 p2 hu
    let p4 := of_not_ne (fun hu => cl174 p3 hu a4)
    let p5 := fun hu => cl384 hu p4
    let p6 := fun hu => cl438 hu p4
    let p7 := of_not_ne (fun hu => cl74 hu p5 p0)
    let p8 := of_not_ne (fun hu => cl110 a2 p6 hu)
    let p9 := fun hu => cl365 hu p7
    let p10 := fun hu => cl370 hu p8
    cl66 p9 a1 p10
  have cl514 : col 18 = 0 → col 16 ≠ 1 → col 27 ≠ 0 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl365 hu a0
    let p1 := fun hu => cl383 a0 hu
    let p2 := of_not_ne (fun hu => cl66 p0 a1 hu)
    let p3 := of_not_ne (fun hu => cl174 p1 hu a3)
    let p4 := fun hu => cl370 p2 hu
    let p5 := fun hu => cl438 hu p3
    cl110 a2 p5 p4
  have cl515 : col 38 ≠ 2 → col 44 = 2 → col 45 = 2 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl448 hu a2
    let p2 := fun hu => cl500 hu a1 p1 a4
    let p3 := fun hu => cl325 hu a1
    let p4 := fun hu => cl265 hu a1
    let p5 := fun hu => cl418 hu a2
    let p6 := fun hu => cl409 hu a4
    let p7 := fun hu => cl319 hu a4
    let p8 := of_not_ne (fun hu => cl498 p2 a0 hu a1 p1 p7)
    let p9 := fun hu => cl421 p8 hu
    let p10 := fun hu => cl424 p8 hu
    let p11 := fun hu => cl507 hu a0 a1 p1 a3 a4
    let p12 := of_not_ne (fun hu => cl38 p11 hu p7)
    let p13 := fun hu => cl285 p12 hu
    let p14 := fun hu => cl288 p12 hu
    let p15 := fun hu => cl291 p12 hu
    let p16 := fun hu => cl300 p12 hu
    let p17 := fun hu => cl303 p12 hu
    let p18 := fun hu => cl309 p12 hu
    let p19 := of_not_ne (fun hu => cl42 hu p13 p3)
    let p20 := of_not_ne (fun hu => cl138 hu p17 p0)
    let p21 := fun hu => cl320 p19 hu
    let p22 := fun hu => cl458 hu p20
    let p23 := of_not_ne (fun hu => cl118 p21 hu p1)
    let p24 := fun hu => cl261 hu p23
    let p25 := fun hu => cl351 hu p23
    let p26 := of_not_ne (fun hu => cl26 hu p24 p4)
    let p27 := fun hu => cl257 p26 hu
    let p28 := fun hu => cl509 hu p27 p25 a0 p2 p5
    let p29 := fun hu => cl510 hu p27 p25 p2
    let p30 := of_not_ne (fun hu => cl154 p29 hu a0)
    let p31 := fun hu => cl468 hu p30
    let p32 := of_not_ne (fun hu => cl142 hu p31 p9)
    let p33 := fun hu => cl434 hu p32
    let p34 := fun hu => cl512 hu p33 p28 p22 p18 p15 p14 a3 p6
    let p35 := fun hu => cl513 hu p34 p33 p16 p10
    let p36 := of_not_ne (fun hu => cl130 p22 hu p35)
    let p37 := fun hu => cl381 hu p36
    let p38 := fun hu => cl462 p36 hu
    let p39 := of_not_ne (fun hu => cl170 hu p38 a3)
    let p40 := fun hu => cl281 hu p39
    let p41 := fun hu => cl514 hu p34 p33 p10
    let p42 := of_not_ne (fun hu => cl74 p41 p37 hu)
    let p43 := fun hu => cl277 hu p42
    let p44 := fun hu => cl367 hu p42
    let p45 := of_not_ne (fun hu => cl34 p40 hu p43)
    let p46 := of_not_ne (fun hu => cl511 p39 hu p43 p15 p6)
    let p47 := of_not_ne (fun hu => cl66 hu p34 p44)
    let p48 := fun hu => cl195 hu p45
    let p49 := fun hu => cl425 p46 hu
    let p50 := fun hu => cl200 hu p47
    let p51 := of_not_ne (fun hu => cl150 p49 p18 hu)
    let p52 := of_not_ne (fun hu => cl2 p50 p48 hu)
    cl205 p52 p51
  have cl516 : col 5 ≠ 1 → col 17 ≠ 1 → col 44 = 2 → col 45 = 2 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl492 hu
    let p1 := of_not_ne (fun hu => cl515 hu a2 a3 a4 a5)
    let p2 := fun hu => cl325 hu a2
    let p3 := fun hu => cl319 hu a5
    let p4 := fun hu => cl494 p1 hu p2 a3 p3
    let p5 := fun hu => cl355 hu p1
    let p6 := fun hu => cl256 hu p1
    let p7 := fun hu => cl448 hu a3
    let p8 := fun hu => cl418 hu a3
    let p9 := fun hu => cl409 hu a5
    let p10 := of_not_ne (fun hu => cl22 hu a0 p6)
    let p11 := fun hu => cl245 p10 hu
    let p12 := fun hu => cl248 p10 hu
    let p13 := of_not_ne (fun hu => cl94 p11 hu p8)
    let p14 := fun hu => cl348 hu p13
    let p15 := of_not_ne (fun hu => cl58 hu p14 p5)
    let p16 := fun hu => cl350 p15 hu
    let p17 := of_not_ne (fun hu => cl118 p16 hu p7)
    let p18 := fun hu => cl321 hu p17
    let p19 := of_not_ne (fun hu => cl42 hu p18 p2)
    let p20 := fun hu => cl284 hu p19
    let p21 := of_not_ne (fun hu => cl38 p20 hu p3)
    let p22 := fun hu => cl288 p21 hu
    let p23 := fun hu => cl300 p21 hu
    let p24 := fun hu => cl303 p21 hu
    let p25 := fun hu => cl309 p21 hu
    let p26 := of_not_ne (fun hu => cl138 hu p24 p0)
    let p27 := fun hu => cl458 hu p26
    let p28 := fun hu => cl512 hu p12 a0 p27 p25 a1 p22 a4 p9
    let p29 := fun hu => cl513 hu p28 p12 p23 p4
    let p30 := fun hu => cl514 hu p28 p12 p4
    let p31 := of_not_ne (fun hu => cl130 p27 hu p29)
    let p32 := fun hu => cl381 hu p31
    let p33 := fun hu => cl462 p31 hu
    let p34 := of_not_ne (fun hu => cl74 p30 p32 hu)
    let p35 := of_not_ne (fun hu => cl170 hu p33 a4)
    let p36 := fun hu => cl277 hu p34
    let p37 := fun hu => cl367 hu p34
    let p38 := fun hu => cl281 hu p35
    let p39 := of_not_ne (fun hu => cl34 p38 hu p36)
    let p40 := of_not_ne (fun hu => cl511 p35 hu p36 a1 p9)
    let p41 := of_not_ne (fun hu => cl66 hu p28 p37)
    let p42 := fun hu => cl195 hu p39
    let p43 := fun hu => cl425 p40 hu
    let p44 := fun hu => cl200 hu p41
    let p45 := of_not_ne (fun hu => cl150 p43 p25 hu)
    let p46 := of_not_ne (fun hu => cl2 p44 p42 hu)
    cl205 p46 p45
  have cl517 : col 5 = 1 → col 44 = 2 → col 45 = 2 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl492 hu
    let p1 := of_not_ne (fun hu => cl515 hu a1 a2 a3 a4)
    let p2 := fun hu => cl325 hu a1
    let p3 := fun hu => cl319 hu a4
    let p4 := fun hu => cl494 p1 hu p2 a2 p3
    let p5 := fun hu => cl355 hu p1
    let p6 := fun hu => cl448 hu a2
    let p7 := fun hu => cl418 hu a2
    let p8 := fun hu => cl409 hu a4
    let p9 := fun hu => cl246 a0 hu
    let p10 := fun hu => cl249 a0 hu
    let p11 := fun hu => cl252 a0 hu
    let p12 := of_not_ne (fun hu => cl94 hu p9 p7)
    let p13 := fun hu => cl347 hu p12
    let p14 := of_not_ne (fun hu => cl58 p13 hu p5)
    let p15 := fun hu => cl351 p14 hu
    let p16 := of_not_ne (fun hu => cl118 hu p15 p6)
    let p17 := fun hu => cl320 hu p16
    let p18 := of_not_ne (fun hu => cl42 p17 hu p2)
    let p19 := fun hu => cl285 hu p18
    let p20 := of_not_ne (fun hu => cl38 hu p19 p3)
    let p21 := fun hu => cl287 p20 hu
    let p22 := fun hu => cl290 p20 hu
    let p23 := fun hu => cl299 p20 hu
    let p24 := fun hu => cl302 p20 hu
    let p25 := fun hu => cl308 p20 hu
    let p26 := fun hu => cl501 hu p20 p4 a3 p8
    let p27 := of_not_ne (fun hu => cl138 p24 hu p0)
    let p28 := of_not_ne (fun hu => cl110 p26 p10 hu)
    let p29 := fun hu => cl459 hu p27
    let p30 := fun hu => cl370 hu p28
    let p31 := fun hu => cl503 hu p11 p30 p21
    let p32 := fun hu => cl505 hu p31 p29 p25 p22 a3 p8
    let p33 := of_not_ne (fun hu => cl66 p32 hu p30)
    let p34 := fun hu => cl366 p33 hu
    let p35 := fun hu => cl506 hu p34 p23 p4
    let p36 := of_not_ne (fun hu => cl130 hu p29 p35)
    let p37 := fun hu => cl380 hu p36
    let p38 := fun hu => cl461 p36 hu
    let p39 := of_not_ne (fun hu => cl74 p37 p34 hu)
    let p40 := of_not_ne (fun hu => cl170 p38 hu a3)
    let p41 := fun hu => cl277 hu p39
    let p42 := fun hu => cl282 hu p40
    let p43 := of_not_ne (fun hu => cl504 p40 hu p41 p22 p8)
    let p44 := of_not_ne (fun hu => cl34 hu p42 p41)
    let p45 := fun hu => cl426 p43 hu
    let p46 := fun hu => cl194 hu p44
    let p47 := of_not_ne (fun hu => cl150 p25 p45 hu)
    let p48 := of_not_ne (fun hu => cl2 p46 p31 hu)
    cl205 p48 p47
  have cl518 : col 44 = 2 → col 45 = 2 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl448 hu a1
    let p1 := fun hu => cl418 hu a1
    let p2 := fun hu => cl319 hu a3
    let p3 := fun hu => cl325 hu a0
    let p4 := of_not_ne (fun hu => cl515 hu a0 a1 a2 a3)
    let p5 := fun hu => cl256 hu p4
    let p6 := fun hu => cl355 hu p4
    let p7 := fun hu => cl517 hu a0 a1 a2 a3
    let p8 := of_not_ne (fun hu => cl22 hu p7 p5)
    let p9 := of_not_ne (fun hu => cl516 p7 hu a0 a1 a2 a3)
    let p10 := fun hu => cl245 p8 hu
    let p11 := fun hu => cl291 hu p9
    let p12 := of_not_ne (fun hu => cl94 p10 hu p1)
    let p13 := of_not_ne (fun hu => cl38 hu p11 p2)
    let p14 := fun hu => cl348 hu p12
    let p15 := fun hu => cl284 p13 hu
    let p16 := of_not_ne (fun hu => cl58 hu p14 p6)
    let p17 := of_not_ne (fun hu => cl42 p15 hu p3)
    let p18 := fun hu => cl350 p16 hu
    let p19 := fun hu => cl321 p17 hu
    cl118 p18 p19 p0
  have cl519 : col 14 = 2 → col 5 ≠ 1 → col 7 ≠ 1 → col 9 = 0 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl311 a3 hu
    let p1 := fun hu => cl296 a3 hu
    let p2 := fun hu => cl293 a3 hu
    let p3 := fun hu => cl445 hu a5
    let p4 := fun hu => cl409 hu a5
    let p5 := fun hu => cl268 hu a0
    let p6 := fun hu => cl355 a0 hu
    let p7 := of_not_ne (fun hu => cl30 hu a2 p5)
    let p8 := fun hu => cl269 p7 hu
    let p9 := fun hu => cl272 p7 hu
    let p10 := of_not_ne (fun hu => cl114 p9 hu p3)
    let p11 := fun hu => cl441 p10 hu
    let p12 := of_not_ne (fun hu => cl162 p0 p11 hu)
    let p13 := fun hu => cl364 hu p12
    let p14 := of_not_ne (fun hu => cl62 p8 hu p13)
    let p15 := fun hu => cl360 p14 hu
    let p16 := of_not_ne (fun hu => cl495 p14 p2 hu p6)
    let p17 := of_not_ne (fun hu => cl154 hu p15 p6)
    let p18 := fun hu => cl420 hu p16
    let p19 := fun hu => cl435 hu p16
    let p20 := fun hu => cl254 hu p17
    let p21 := of_not_ne (fun hu => cl98 p1 p18 hu)
    let p22 := of_not_ne (fun hu => cl22 p20 a1 hu)
    let p23 := fun hu => cl424 p21 hu
    let p24 := fun hu => cl250 p22 hu
    let p25 := fun hu => cl501 hu a3 p23 a4 p4
    cl110 p25 p19 p24
  have cl520 : col 15 = 2 → col 7 ≠ 1 → col 40 ≠ 0 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl271 hu a0
    let p1 := fun hu => cl364 a0 hu
    let p2 := of_not_ne (fun hu => cl30 hu a1 p0)
    let p3 := of_not_ne (fun hu => cl162 a2 hu p1)
    let p4 := fun hu => cl272 p2 hu
    let p5 := fun hu => cl441 hu p3
    cl114 p4 p5 a3
  have cl521 : col 5 ≠ 1 → col 14 ≠ 0 → col 7 ≠ 1 → col 9 = 0 → col 23 ≠ 2 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl311 a3 hu
    let p1 := fun hu => cl445 hu a6
    let p2 := fun hu => cl520 hu a2 p0 p1
    let p3 := fun hu => cl296 a3 hu
    let p4 := fun hu => cl293 a3 hu
    let p5 := fun hu => cl409 hu a6
    let p6 := fun hu => cl519 hu a0 a2 a3 a5 a6
    let p7 := of_not_ne (fun hu => cl58 a1 hu p6)
    let p8 := fun hu => cl348 p7 hu
    let p9 := fun hu => cl354 p7 hu
    let p10 := of_not_ne (fun hu => cl94 hu p8 a4)
    let p11 := fun hu => cl245 hu p10
    let p12 := of_not_ne (fun hu => cl22 p11 a0 hu)
    let p13 := fun hu => cl250 p12 hu
    let p14 := fun hu => cl256 p12 hu
    let p15 := of_not_ne (fun hu => cl154 hu p9 p14)
    let p16 := fun hu => cl359 hu p15
    let p17 := of_not_ne (fun hu => cl62 p16 hu p2)
    let p18 := of_not_ne (fun hu => cl495 p17 p4 hu p14)
    let p19 := fun hu => cl420 hu p18
    let p20 := fun hu => cl435 hu p18
    let p21 := of_not_ne (fun hu => cl98 p3 p19 hu)
    let p22 := of_not_ne (fun hu => cl110 hu p20 p13)
    let p23 := fun hu => cl424 p21 hu
    cl501 p22 a3 p23 a5 p5
  have cl522 : col 43 ≠ 2 → col 30 ≠ 1 → col 27 ≠ 1 → col 9 = 0 → col 25 ≠ 1 → col 17 ≠ 0 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl302 a3 hu
    let p2 := of_not_ne (fun hu => cl138 p1 hu p0)
    let p3 := fun hu => cl459 hu p2
    let p4 := fun hu => cl308 a3 hu
    let p5 := fun hu => cl299 a3 hu
    let p6 := fun hu => cl287 a3 hu
    let p7 := fun hu => cl501 hu a3 a0 a6 a7
    let p8 := of_not_ne (fun hu => cl110 p7 a2 hu)
    let p9 := fun hu => cl370 hu p8
    let p10 := fun hu => cl503 hu a1 p9 p6
    let p11 := fun hu => cl505 hu p10 p3 p4 a5 a6 a7
    let p12 := of_not_ne (fun hu => cl66 p11 hu p9)
    let p13 := fun hu => cl366 p12 hu
    let p14 := fun hu => cl506 hu p13 p5 a0
    let p15 := of_not_ne (fun hu => cl130 hu p3 p14)
    let p16 := fun hu => cl380 hu p15
    let p17 := fun hu => cl461 p15 hu
    let p18 := of_not_ne (fun hu => cl74 p16 p13 hu)
    let p19 := of_not_ne (fun hu => cl170 p17 hu a6)
    let p20 := fun hu => cl277 hu p18
    cl504 p19 a4 p20 a5 a7
  have cl523 : col 17 = 1 → col 45 = 2 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl491 hu
    let p2 := fun hu => cl518 hu a1 a2 a3
    let p3 := fun hu => cl448 hu a1
    let p4 := fun hu => cl418 hu a1
    let p5 := fun hu => cl445 hu a3
    let p6 := fun hu => cl409 hu a3
    let p7 := fun hu => cl319 hu a3
    let p8 := fun hu => cl71 hu a0
    let p9 := fun hu => cl291 hu a0
    let p10 := fun hu => cl375 a0 hu
    let p11 := fun hu => cl378 a0 hu
    let p12 := of_not_ne (fun hu => cl38 hu p9 p7)
    let p13 := of_not_ne (fun hu => cl86 hu p10 p6)
    let p14 := fun hu => cl215 hu p12
    let p15 := fun hu => cl293 p12 hu
    let p16 := fun hu => cl296 p12 hu
    let p17 := fun hu => cl311 p12 hu
    let p18 := fun hu => cl236 hu p13
    let p19 := of_not_ne (fun hu => cl10 p14 hu p0)
    let p20 := fun hu => cl222 p19 hu
    let p21 := of_not_ne (fun hu => cl178 hu p20 p2)
    let p22 := fun hu => cl263 hu p21
    let p23 := fun hu => cl455 hu p21
    let p24 := of_not_ne (fun hu => cl126 p23 hu p1)
    let p25 := fun hu => cl243 hu p24
    let p26 := of_not_ne (fun hu => cl18 p18 p25 hu)
    let p27 := fun hu => cl235 p26 hu
    let p28 := of_not_ne (fun hu => cl26 p22 hu p27)
    let p29 := fun hu => cl258 p28 hu
    let p30 := fun hu => cl261 p28 hu
    let p31 := of_not_ne (fun hu => cl118 hu p30 p3)
    let p32 := fun hu => cl350 hu p31
    let p33 := fun hu => cl520 hu p29 p17 p5
    let p34 := of_not_ne (fun hu => cl521 hu p32 p29 p12 p4 a2 a3)
    let p35 := fun hu => cl249 p34 hu
    let p36 := fun hu => cl252 p34 hu
    let p37 := fun hu => cl255 p34 hu
    let p38 := of_not_ne (fun hu => cl522 hu p36 p35 p12 p11 p8 a2 p6)
    let p39 := fun hu => cl424 hu p38
    let p40 := fun hu => cl439 hu p38
    let p41 := of_not_ne (fun hu => cl98 p16 hu p39)
    let p42 := of_not_ne (fun hu => cl110 hu p35 p40)
    let p43 := fun hu => cl420 p41 hu
    let p44 := fun hu => cl434 p42 hu
    let p45 := of_not_ne (fun hu => cl142 p44 p43 hu)
    let p46 := fun hu => cl469 p45 hu
    let p47 := of_not_ne (fun hu => cl154 hu p37 p46)
    let p48 := fun hu => cl495 hu p15 p43 p46
    let p49 := fun hu => cl359 hu p47
    cl62 p49 p48 p33
  have cl524 : col 7 = 1 → col 44 = 0 → col 28 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl455 hu a1
    let p2 := of_not_ne (fun hu => cl126 p1 hu p0)
    let p3 := fun hu => cl243 hu p2
    let p4 := fun hu => cl263 hu a1
    let p5 := fun hu => cl258 hu a0
    let p6 := fun hu => cl273 a0 hu
    let p7 := of_not_ne (fun hu => cl26 p4 p5 hu)
    let p8 := of_not_ne (fun hu => cl114 hu p6 a2)
    let p9 := fun hu => cl235 hu p7
    let p10 := fun hu => cl239 hu p8
    cl18 p10 p3 p9
  have cl525 : col 27 = 0 → col 35 ≠ 2 → col 9 = 0 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl296 a2 hu
    let p1 := fun hu => cl434 a0 hu
    let p2 := of_not_ne (fun hu => cl501 a0 a2 hu a3 a4)
    let p3 := of_not_ne (fun hu => cl142 p1 hu a1)
    let p4 := fun hu => cl424 hu p2
    let p5 := fun hu => cl420 hu p3
    cl98 p0 p5 p4
  have cl526 : col 27 = 2 → col 5 = 1 → col 9 = 0 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl252 a1 hu
    let p2 := fun hu => cl249 a1 hu
    let p3 := fun hu => cl302 a2 hu
    let p4 := of_not_ne (fun hu => cl138 p3 hu p0)
    let p5 := fun hu => cl459 hu p4
    let p6 := fun hu => cl308 a2 hu
    let p7 := fun hu => cl299 a2 hu
    let p8 := fun hu => cl290 a2 hu
    let p9 := fun hu => cl287 a2 hu
    let p10 := fun hu => cl370 hu a0
    let p11 := fun hu => cl439 a0 hu
    let p12 := fun hu => cl503 hu p1 p10 p9
    let p13 := of_not_ne (fun hu => cl522 p11 p1 p2 a2 hu p8 a3 a4)
    let p14 := fun hu => cl505 hu p12 p5 p6 p8 a3 a4
    let p15 := fun hu => cl279 hu p13
    let p16 := fun hu => cl426 p13 hu
    let p17 := of_not_ne (fun hu => cl66 p14 hu p10)
    let p18 := of_not_ne (fun hu => cl150 p6 p16 hu)
    let p19 := fun hu => cl366 p17 hu
    let p20 := fun hu => cl205 hu p18
    let p21 := fun hu => cl506 hu p19 p7 p11
    let p22 := of_not_ne (fun hu => cl2 hu p12 p20)
    let p23 := of_not_ne (fun hu => cl130 hu p5 p21)
    let p24 := fun hu => cl194 p22 hu
    let p25 := fun hu => cl380 hu p23
    let p26 := of_not_ne (fun hu => cl34 p24 p15 hu)
    let p27 := of_not_ne (fun hu => cl74 p25 p19 hu)
    cl277 p26 p27
  have cl527 : col 5 = 1 → col 15 ≠ 2 → col 9 = 0 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl293 a2 hu
    let p1 := fun hu => cl249 a0 hu
    let p2 := fun hu => cl255 a0 hu
    let p3 := fun hu => cl526 hu a0 a2 a3 a4
    let p4 := of_not_ne (fun hu => cl110 hu p1 p3)
    let p5 := of_not_ne (fun hu => cl525 p4 hu a2 a3 a4)
    let p6 := fun hu => cl145 hu p5
    let p7 := fun hu => cl469 p5 hu
    let p8 := of_not_ne (fun hu => cl154 hu p2 p7)
    let p9 := fun hu => cl495 hu p0 p6 p7
    let p10 := fun hu => cl359 hu p8
    cl62 p10 p9 a1
  have cl528 : col 9 = 0 → col 45 = 2 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl518 hu a1 a2 a3
    let p2 := fun hu => cl448 hu a1
    let p3 := fun hu => cl418 hu a1
    let p4 := fun hu => cl445 hu a3
    let p5 := fun hu => cl409 hu a3
    let p6 := fun hu => cl215 hu a0
    let p7 := fun hu => cl311 a0 hu
    let p8 := of_not_ne (fun hu => cl10 p6 hu p0)
    let p9 := fun hu => cl222 p8 hu
    let p10 := of_not_ne (fun hu => cl178 hu p9 p1)
    let p11 := fun hu => cl263 hu p10
    let p12 := fun hu => cl524 hu p10 p4
    let p13 := fun hu => cl520 hu p12 p7 p4
    let p14 := fun hu => cl527 hu p13 a0 a2 p5
    let p15 := of_not_ne (fun hu => cl521 p14 hu p12 a0 p3 a2 a3)
    let p16 := fun hu => cl266 hu p15
    let p17 := fun hu => cl350 p15 hu
    let p18 := of_not_ne (fun hu => cl30 p16 p12 hu)
    let p19 := of_not_ne (fun hu => cl118 p17 hu p2)
    let p20 := fun hu => cl259 hu p18
    let p21 := fun hu => cl261 hu p19
    cl26 p11 p21 p20
  have cl529 : col 6 = 2 → col 7 ≠ 1 → col 4 ≠ 0 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl235 hu a0
    let p1 := fun hu => cl259 a0 hu
    let p2 := of_not_ne (fun hu => cl18 a2 hu p0)
    let p3 := of_not_ne (fun hu => cl30 hu a1 p1)
    let p4 := fun hu => cl240 p2 hu
    let p5 := fun hu => cl272 p3 hu
    cl114 p5 p4 a3
  have cl530 : col 27 = 0 → col 38 ≠ 0 → col 15 ≠ 2 → col 5 ≠ 1 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl248 hu a0
    let p1 := fun hu => cl434 a0 hu
    let p2 := of_not_ne (fun hu => cl22 p0 a3 hu)
    let p3 := fun hu => cl256 p2 hu
    let p4 := of_not_ne (fun hu => cl154 a1 hu p3)
    let p5 := fun hu => cl360 hu p4
    let p6 := fun hu => cl468 hu p4
    let p7 := of_not_ne (fun hu => cl62 hu p5 a2)
    let p8 := of_not_ne (fun hu => cl142 p1 p6 hu)
    let p9 := fun hu => cl356 p7 hu
    let p10 := fun hu => cl412 hu p8
    cl90 p9 a4 p10
  have cl531 : col 35 = 2 → col 38 ≠ 0 → col 15 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl412 hu a0
    let p1 := fun hu => cl469 a0 hu
    let p2 := of_not_ne (fun hu => cl90 hu a3 p0)
    let p3 := of_not_ne (fun hu => cl154 a1 hu p1)
    let p4 := fun hu => cl356 hu p2
    let p5 := fun hu => cl360 hu p3
    cl62 p4 p5 a2
  have cl532 : col 43 ≠ 2 → col 16 ≠ 1 → col 27 ≠ 0 → col 32 ≠ 0 → col 37 ≠ 1 → col 26 ≠ 1 → col 17 ≠ 1 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl514 hu a1 a2 a0
    let p1 := fun hu => cl513 hu a1 a2 a5 a0
    let p2 := of_not_ne (fun hu => cl130 a3 hu p1)
    let p3 := fun hu => cl381 hu p2
    let p4 := fun hu => cl462 p2 hu
    let p5 := of_not_ne (fun hu => cl74 p0 p3 hu)
    let p6 := of_not_ne (fun hu => cl170 hu p4 a7)
    let p7 := fun hu => cl277 hu p5
    let p8 := fun hu => cl367 hu p5
    let p9 := fun hu => cl281 hu p6
    let p10 := of_not_ne (fun hu => cl511 p6 hu p7 a6 a8)
    let p11 := of_not_ne (fun hu => cl66 hu a1 p8)
    let p12 := of_not_ne (fun hu => cl34 p9 hu p7)
    let p13 := fun hu => cl425 p10 hu
    let p14 := fun hu => cl200 hu p11
    let p15 := fun hu => cl195 hu p12
    let p16 := of_not_ne (fun hu => cl150 p13 a4 hu)
    let p17 := of_not_ne (fun hu => cl2 p14 p15 hu)
    cl205 p17 p16
  have cl533 : col 38 ≠ 0 → col 15 ≠ 2 → col 5 ≠ 1 → col 32 ≠ 0 → col 37 ≠ 1 → col 26 ≠ 1 → col 24 ≠ 1 → col 22 ≠ 1 → col 13 ≠ 1 → col 17 ≠ 1 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl530 hu a0 a1 a2 a7
    let p1 := fun hu => cl512 hu p0 a2 a3 a4 a9 a8 a10 a11
    let p2 := fun hu => cl531 hu a0 a1 a7
    let p3 := of_not_ne (fun hu => cl532 hu p1 p0 a3 a4 a5 a9 a10 a11)
    let p4 := fun hu => cl424 hu p3
    let p5 := fun hu => cl439 hu p3
    let p6 := of_not_ne (fun hu => cl98 hu a6 p4)
    let p7 := of_not_ne (fun hu => cl110 p0 hu p5)
    let p8 := fun hu => cl419 p6 hu
    let p9 := fun hu => cl435 p7 hu
    cl142 p8 p9 p2
  have cl534 : col 15 ≠ 2 → col 5 ≠ 1 → col 45 = 2 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl491 hu
    let p2 := fun hu => cl483 hu
    let p3 := fun hu => cl528 hu a2 a3 a4
    let p4 := fun hu => cl319 hu a4
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl216 hu p5
    let p7 := of_not_ne (fun hu => cl10 hu p6 p2)
    let p8 := fun hu => cl221 p7 hu
    let p9 := fun hu => cl518 hu a2 a3 a4
    let p10 := of_not_ne (fun hu => cl178 p8 hu p9)
    let p11 := fun hu => cl456 hu p10
    let p12 := of_not_ne (fun hu => cl126 hu p11 p1)
    let p13 := fun hu => cl242 hu p12
    let p14 := fun hu => cl264 hu p10
    let p15 := fun hu => cl303 p5 hu
    let p16 := of_not_ne (fun hu => cl138 hu p15 p0)
    let p17 := fun hu => cl458 hu p16
    let p18 := fun hu => cl309 p5 hu
    let p19 := fun hu => cl300 p5 hu
    let p20 := fun hu => cl297 p5 hu
    let p21 := fun hu => cl294 p5 hu
    let p22 := fun hu => cl288 p5 hu
    let p23 := fun hu => cl523 hu a2 a3 a4
    let p24 := fun hu => cl448 hu a2
    let p25 := fun hu => cl445 hu a4
    let p26 := fun hu => cl409 hu a4
    let p27 := of_not_ne (fun hu => cl533 hu a0 a1 p17 p18 p19 p20 p21 p22 p23 a3 p26)
    let p28 := fun hu => cl359 hu p27
    let p29 := of_not_ne (fun hu => cl62 p28 hu a0)
    let p30 := fun hu => cl270 hu p29
    let p31 := fun hu => cl529 hu p30 p13 p25
    let p32 := of_not_ne (fun hu => cl26 hu p14 p31)
    let p33 := fun hu => cl257 p32 hu
    let p34 := fun hu => cl260 p32 hu
    let p35 := of_not_ne (fun hu => cl510 p27 p33 hu a0)
    let p36 := of_not_ne (fun hu => cl118 p34 hu p24)
    cl351 p35 p36
  have cl535 : col 15 = 2 → col 4 ≠ 0 → col 6 ≠ 1 → col 40 ≠ 1 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl271 hu a0
    let p1 := fun hu => cl364 a0 hu
    let p2 := of_not_ne (fun hu => cl162 hu a3 p1)
    let p3 := fun hu => cl440 hu p2
    let p4 := of_not_ne (fun hu => cl114 p3 hu a4)
    let p5 := fun hu => cl273 hu p4
    let p6 := fun hu => cl529 hu p5 a1 a4
    let p7 := of_not_ne (fun hu => cl30 hu p5 p0)
    let p8 := of_not_ne (fun hu => cl26 hu a2 p6)
    cl257 p8 p7
  have cl536 : col 7 = 0 → col 44 = 1 → col 28 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl456 hu a1
    let p2 := of_not_ne (fun hu => cl126 hu p1 p0)
    let p3 := fun hu => cl242 hu p2
    let p4 := fun hu => cl264 hu a1
    let p5 := fun hu => cl31 a0 hu
    let p6 := fun hu => cl257 hu a0
    let p7 := fun hu => cl529 hu p5 p3 a2
    cl26 p6 p4 p7
  have cl537 : col 7 ≠ 1 → col 7 ≠ 0 → col 14 ≠ 0 → col 4 ≠ 0 → col 6 ≠ 1 → col 29 ≠ 2 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl529 hu a0 a3 a6
    let p1 := of_not_ne (fun hu => cl30 a1 a0 hu)
    let p2 := of_not_ne (fun hu => cl26 hu a4 p0)
    let p3 := fun hu => cl268 p1 hu
    let p4 := fun hu => cl260 p2 hu
    let p5 := of_not_ne (fun hu => cl58 a2 hu p3)
    let p6 := of_not_ne (fun hu => cl118 p4 hu a5)
    cl351 p5 p6
  have cl538 : col 45 = 2 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl491 hu
    let p2 := fun hu => cl445 hu a2
    let p3 := fun hu => cl319 hu a2
    let p4 := fun hu => cl418 hu a0
    let p5 := fun hu => cl448 hu a0
    let p6 := fun hu => cl518 hu a0 a1 a2
    let p7 := fun hu => cl528 hu a0 a1 a2
    let p8 := of_not_ne (fun hu => cl38 p7 hu p3)
    let p9 := fun hu => cl216 hu p8
    let p10 := fun hu => cl312 p8 hu
    let p11 := of_not_ne (fun hu => cl10 hu p9 p0)
    let p12 := fun hu => cl221 p11 hu
    let p13 := of_not_ne (fun hu => cl178 p12 hu p6)
    let p14 := fun hu => cl264 hu p13
    let p15 := fun hu => cl456 hu p13
    let p16 := of_not_ne (fun hu => cl126 hu p15 p1)
    let p17 := fun hu => cl242 hu p16
    let p18 := fun hu => cl535 hu p17 p14 p10 p2
    let p19 := of_not_ne (fun hu => cl534 p18 hu a0 a1 a2)
    let p20 := fun hu => cl246 p19 hu
    let p21 := of_not_ne (fun hu => cl94 hu p20 p4)
    let p22 := fun hu => cl347 hu p21
    let p23 := fun hu => cl536 hu p13 p2
    let p24 := of_not_ne (fun hu => cl537 hu p23 p22 p17 p14 p5 p2)
    let p25 := fun hu => cl267 p24 hu
    let p26 := of_not_ne (fun hu => cl58 p22 p25 hu)
    let p27 := of_not_ne (fun hu => cl509 p19 p23 p25 hu p18 p4)
    cl355 p26 p27
  have cl539 : col 16 = 1 → col 0 ≠ 0 → col 32 ≠ 0 → col 25 ≠ 2 → col 37 ≠ 1 → col 17 ≠ 1 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl201 hu a0
    let p1 := fun hu => cl366 a0 hu
    let p2 := of_not_ne (fun hu => cl2 a1 p0 hu)
    let p3 := fun hu => cl196 p2 hu
    let p4 := fun hu => cl205 p2 hu
    let p5 := of_not_ne (fun hu => cl150 hu a4 p4)
    let p6 := fun hu => cl425 hu p5
    let p7 := of_not_ne (fun hu => cl102 p6 hu a3)
    let p8 := fun hu => cl511 hu p6 p3 a5 a7
    let p9 := fun hu => cl279 hu p7
    let p10 := of_not_ne (fun hu => cl170 p8 hu a6)
    let p11 := of_not_ne (fun hu => cl34 hu p9 p3)
    let p12 := fun hu => cl462 hu p10
    let p13 := fun hu => cl275 p11 hu
    let p14 := of_not_ne (fun hu => cl130 a2 p12 hu)
    let p15 := of_not_ne (fun hu => cl74 p13 p1 hu)
    cl382 p15 p14
  have cl540 : col 44 = 1 → col 7 = 1 → col 7 ≠ 0 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl491 hu
    let p2 := fun hu => cl492 hu
    let p3 := fun hu => cl273 a1 hu
    let p4 := fun hu => cl445 hu a4
    let p5 := of_not_ne (fun hu => cl114 hu p3 p4)
    let p6 := fun hu => cl239 hu p5
    let p7 := fun hu => cl267 a1 hu
    let p8 := fun hu => cl258 hu a1
    let p9 := fun hu => cl538 hu a3 a4
    let p10 := fun hu => cl409 hu a4
    let p11 := fun hu => cl319 hu a4
    let p12 := fun hu => cl222 hu a0
    let p13 := fun hu => cl456 hu a0
    let p14 := of_not_ne (fun hu => cl10 hu p12 p0)
    let p15 := of_not_ne (fun hu => cl126 hu p13 p1)
    let p16 := fun hu => cl215 p14 hu
    let p17 := fun hu => cl401 hu p15
    let p18 := of_not_ne (fun hu => cl38 p16 hu p11)
    let p19 := fun hu => cl288 p18 hu
    let p20 := fun hu => cl291 p18 hu
    let p21 := fun hu => cl294 p18 hu
    let p22 := fun hu => cl297 p18 hu
    let p23 := fun hu => cl300 p18 hu
    let p24 := fun hu => cl303 p18 hu
    let p25 := fun hu => cl306 p18 hu
    let p26 := fun hu => cl309 p18 hu
    let p27 := fun hu => cl312 p18 hu
    let p28 := fun hu => cl315 p18 hu
    let p29 := fun hu => cl508 hu p17 p20 p10
    let p30 := of_not_ne (fun hu => cl138 hu p24 p2)
    let p31 := fun hu => cl535 hu p6 p8 p27 p4
    let p32 := of_not_ne (fun hu => cl182 hu p28 p9)
    let p33 := fun hu => cl458 hu p30
    let p34 := fun hu => cl510 hu a2 p7 p31
    let p35 := fun hu => cl416 hu p32
    let p36 := of_not_ne (fun hu => cl533 p34 p31 hu p33 p26 p23 p22 p21 p19 p20 a3 p10)
    let p37 := fun hu => cl246 p36 hu
    let p38 := fun hu => cl249 p36 hu
    let p39 := fun hu => cl252 p36 hu
    let p40 := of_not_ne (fun hu => cl94 p35 p37 hu)
    let p41 := fun hu => cl415 p40 hu
    let p42 := of_not_ne (fun hu => cl146 hu p25 p41)
    let p43 := fun hu => cl449 hu p42
    let p44 := of_not_ne (fun hu => cl122 p43 p39 hu)
    let p45 := fun hu => cl346 hu p44
    let p46 := fun hu => cl373 hu p44
    let p47 := of_not_ne (fun hu => cl54 hu p19 p45)
    let p48 := fun hu => cl197 hu p47
    let p49 := fun hu => cl539 hu p48 p33 p29 p26 p20 a3 p10
    let p50 := of_not_ne (fun hu => cl66 hu p49 p46)
    let p51 := fun hu => cl368 p50 hu
    let p52 := of_not_ne (fun hu => cl110 p51 p38 hu)
    let p53 := of_not_ne (fun hu => cl532 hu p49 p51 p33 p26 p23 p20 a3 p10)
    cl439 p52 p53
  have cl541 : col 16 = 1 → col 0 ≠ 0 → col 32 ≠ 0 → col 37 ≠ 1 → col 17 ≠ 1 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl366 a0 hu
    let p1 := of_not_ne (fun hu => cl539 a0 a1 a2 hu a3 a4 a5 a6)
    let p2 := fun hu => cl104 hu p1
    let p3 := fun hu => cl280 hu p1
    let p4 := fun hu => cl511 hu p2 p3 a4 a6
    let p5 := of_not_ne (fun hu => cl170 p4 hu a5)
    let p6 := fun hu => cl282 hu p5
    let p7 := fun hu => cl462 hu p5
    let p8 := of_not_ne (fun hu => cl34 hu p6 p3)
    let p9 := of_not_ne (fun hu => cl130 a2 p7 hu)
    let p10 := fun hu => cl275 p8 hu
    let p11 := fun hu => cl382 hu p9
    cl74 p10 p0 p11
  have cl542 : col 9 = 1 → col 7 = 1 → col 7 ≠ 0 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl273 a1 hu
    let p2 := fun hu => cl445 hu a4
    let p3 := of_not_ne (fun hu => cl114 hu p1 p2)
    let p4 := fun hu => cl239 hu p3
    let p5 := fun hu => cl267 a1 hu
    let p6 := fun hu => cl258 hu a1
    let p7 := fun hu => cl538 hu a3 a4
    let p8 := fun hu => cl409 hu a4
    let p9 := fun hu => cl288 a0 hu
    let p10 := fun hu => cl291 a0 hu
    let p11 := fun hu => cl294 a0 hu
    let p12 := fun hu => cl297 a0 hu
    let p13 := fun hu => cl300 a0 hu
    let p14 := fun hu => cl303 a0 hu
    let p15 := fun hu => cl306 a0 hu
    let p16 := fun hu => cl309 a0 hu
    let p17 := fun hu => cl312 a0 hu
    let p18 := fun hu => cl315 a0 hu
    let p19 := of_not_ne (fun hu => cl138 hu p14 p0)
    let p20 := fun hu => cl535 hu p4 p6 p17 p2
    let p21 := of_not_ne (fun hu => cl182 hu p18 p7)
    let p22 := fun hu => cl458 hu p19
    let p23 := fun hu => cl510 hu a2 p5 p20
    let p24 := fun hu => cl416 hu p21
    let p25 := of_not_ne (fun hu => cl533 p23 p20 hu p22 p16 p13 p12 p11 p9 p10 a3 p8)
    let p26 := fun hu => cl246 p25 hu
    let p27 := fun hu => cl249 p25 hu
    let p28 := fun hu => cl252 p25 hu
    let p29 := of_not_ne (fun hu => cl94 p24 p26 hu)
    let p30 := fun hu => cl415 p29 hu
    let p31 := of_not_ne (fun hu => cl146 hu p15 p30)
    let p32 := fun hu => cl449 hu p31
    let p33 := of_not_ne (fun hu => cl122 p32 p28 hu)
    let p34 := fun hu => cl346 hu p33
    let p35 := fun hu => cl373 hu p33
    let p36 := of_not_ne (fun hu => cl54 hu p9 p34)
    let p37 := fun hu => cl197 hu p36
    let p38 := fun hu => cl541 hu p37 p22 p16 p10 a3 p8
    let p39 := of_not_ne (fun hu => cl66 hu p38 p35)
    let p40 := fun hu => cl368 p39 hu
    let p41 := of_not_ne (fun hu => cl110 p40 p27 hu)
    let p42 := of_not_ne (fun hu => cl532 hu p38 p40 p22 p16 p13 p10 a3 p8)
    cl439 p41 p42
  have cl543 : col 27 = 1 → col 30 ≠ 1 → col 5 ≠ 2 → col 32 ≠ 1 → col 37 ≠ 0 → col 17 ≠ 0 → col 13 ≠ 0 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl249 hu a0
    let p1 := fun hu => cl369 hu a0
    let p2 := of_not_ne (fun hu => cl22 hu p0 a2)
    let p3 := fun hu => cl251 p2 hu
    let p4 := of_not_ne (fun hu => cl122 p3 a1 hu)
    let p5 := fun hu => cl373 hu p4
    let p6 := fun hu => cl503 hu a1 p5 a6
    let p7 := of_not_ne (fun hu => cl66 hu p1 p5)
    cl505 p7 p6 a3 a4 a5 a7 a8
  have cl544 : col 27 = 2 → col 32 = 2 → col 30 ≠ 1 → col 32 ≠ 1 → col 37 ≠ 0 → col 26 ≠ 0 → col 17 ≠ 0 → col 13 ≠ 0 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl370 hu a0
    let p1 := fun hu => cl439 a0 hu
    let p2 := fun hu => cl503 hu a2 p0 a7
    let p3 := of_not_ne (fun hu => cl506 a1 hu a5 p1)
    let p4 := fun hu => cl505 hu p2 a3 a4 a6 a8 a9
    let p5 := fun hu => cl366 hu p3
    cl66 p4 p5 p0
  have cl545 : col 27 = 0 → col 5 ≠ 2 → col 38 ≠ 0 → col 9 = 0 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl248 hu a0
    let p1 := of_not_ne (fun hu => cl525 a0 hu a3 a4 a5)
    let p2 := of_not_ne (fun hu => cl22 p0 hu a1)
    let p3 := fun hu => cl469 p1 hu
    let p4 := fun hu => cl255 p2 hu
    cl154 a2 p4 p3
  have cl546 : col 7 = 1 → col 7 ≠ 0 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl538 hu a2 a3
    let p2 := fun hu => cl445 hu a3
    let p3 := fun hu => cl409 hu a3
    let p4 := fun hu => cl319 hu a3
    let p5 := fun hu => cl258 hu a0
    let p6 := fun hu => cl267 a0 hu
    let p7 := fun hu => cl524 a0 hu p2
    let p8 := fun hu => cl540 hu a0 a1 a2 a3
    let p9 := of_not_ne (fun hu => cl178 p7 p8 hu)
    let p10 := fun hu => cl265 hu p9
    let p11 := fun hu => cl325 hu p9
    let p12 := of_not_ne (fun hu => cl26 hu p5 p10)
    let p13 := fun hu => cl260 p12 hu
    let p14 := fun hu => cl542 hu a0 a1 a2 a3
    let p15 := of_not_ne (fun hu => cl38 hu p14 p4)
    let p16 := fun hu => cl284 p15 hu
    let p17 := fun hu => cl287 p15 hu
    let p18 := fun hu => cl290 p15 hu
    let p19 := fun hu => cl299 p15 hu
    let p20 := fun hu => cl302 p15 hu
    let p21 := fun hu => cl305 p15 hu
    let p22 := fun hu => cl308 p15 hu
    let p23 := fun hu => cl314 p15 hu
    let p24 := of_not_ne (fun hu => cl42 p16 hu p11)
    let p25 := of_not_ne (fun hu => cl138 p20 hu p0)
    let p26 := of_not_ne (fun hu => cl182 p23 hu p1)
    let p27 := fun hu => cl321 p24 hu
    let p28 := fun hu => cl459 hu p25
    let p29 := fun hu => cl417 hu p26
    let p30 := of_not_ne (fun hu => cl118 p13 p27 hu)
    let p31 := fun hu => cl352 hu p30
    let p32 := of_not_ne (fun hu => cl58 hu p6 p31)
    let p33 := fun hu => cl347 p32 hu
    let p34 := fun hu => cl353 p32 hu
    let p35 := of_not_ne (fun hu => cl94 p33 p29 hu)
    let p36 := fun hu => cl247 hu p35
    let p37 := fun hu => cl415 p35 hu
    let p38 := of_not_ne (fun hu => cl146 p21 hu p37)
    let p39 := fun hu => cl450 hu p38
    let p40 := fun hu => cl543 hu p39 p36 p28 p22 p18 p17 a2 p3
    let p41 := fun hu => cl545 hu p36 p34 p15 a2 p3
    let p42 := of_not_ne (fun hu => cl110 p41 p40 hu)
    let p43 := fun hu => cl370 hu p42
    let p44 := fun hu => cl439 p42 hu
    let p45 := fun hu => cl544 p42 hu p39 p28 p22 p19 p18 p17 a2 p3
    let p46 := fun hu => cl503 hu p39 p43 p17
    let p47 := of_not_ne (fun hu => cl522 p44 p39 p40 p15 hu p18 a2 p3)
    let p48 := of_not_ne (fun hu => cl130 hu p28 p45)
    let p49 := fun hu => cl505 hu p46 p28 p22 p18 a2 p3
    let p50 := fun hu => cl279 hu p47
    let p51 := fun hu => cl426 p47 hu
    let p52 := fun hu => cl380 hu p48
    let p53 := of_not_ne (fun hu => cl66 p49 hu p43)
    let p54 := of_not_ne (fun hu => cl150 p22 p51 hu)
    let p55 := fun hu => cl366 p53 hu
    let p56 := fun hu => cl205 hu p54
    let p57 := of_not_ne (fun hu => cl74 p52 p55 hu)
    let p58 := of_not_ne (fun hu => cl2 hu p46 p56)
    let p59 := fun hu => cl277 hu p57
    let p60 := fun hu => cl194 p58 hu
    cl34 p60 p50 p59
  have cl547 : col 9 = 0 → col 27 = 2 → col 15 ≠ 2 → col 45 ≠ 2 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl439 a1 hu
    let p2 := fun hu => cl370 hu a1
    let p3 := fun hu => cl250 hu a1
    let p4 := fun hu => cl113 hu a1
    let p5 := fun hu => cl287 a0 hu
    let p6 := fun hu => cl290 a0 hu
    let p7 := fun hu => cl299 a0 hu
    let p8 := fun hu => cl302 a0 hu
    let p9 := fun hu => cl305 a0 hu
    let p10 := fun hu => cl308 a0 hu
    let p11 := fun hu => cl314 a0 hu
    let p12 := fun hu => cl527 hu a2 a0 a4 a5
    let p13 := of_not_ne (fun hu => cl138 p8 hu p0)
    let p14 := of_not_ne (fun hu => cl182 p11 hu a3)
    let p15 := of_not_ne (fun hu => cl22 hu p12 p3)
    let p16 := fun hu => cl459 hu p13
    let p17 := fun hu => cl417 hu p14
    let p18 := fun hu => cl245 p15 hu
    let p19 := of_not_ne (fun hu => cl94 p18 p17 hu)
    let p20 := fun hu => cl415 p19 hu
    let p21 := of_not_ne (fun hu => cl146 p9 hu p20)
    let p22 := fun hu => cl450 hu p21
    let p23 := fun hu => cl544 a1 hu p22 p16 p10 p7 p6 p5 a4 a5
    let p24 := of_not_ne (fun hu => cl522 p1 p22 p4 a0 hu p6 a4 a5)
    let p25 := fun hu => cl503 hu p22 p2 p5
    let p26 := of_not_ne (fun hu => cl130 hu p16 p23)
    let p27 := fun hu => cl279 hu p24
    let p28 := fun hu => cl426 p24 hu
    let p29 := fun hu => cl505 hu p25 p16 p10 p6 a4 a5
    let p30 := fun hu => cl380 hu p26
    let p31 := of_not_ne (fun hu => cl150 p10 p28 hu)
    let p32 := of_not_ne (fun hu => cl66 p29 hu p2)
    let p33 := fun hu => cl205 hu p31
    let p34 := fun hu => cl366 p32 hu
    let p35 := of_not_ne (fun hu => cl2 hu p25 p33)
    let p36 := of_not_ne (fun hu => cl74 p30 p34 hu)
    let p37 := fun hu => cl194 p35 hu
    let p38 := fun hu => cl277 hu p36
    cl34 p37 p27 p38
  have cl548 : col 27 = 2 → col 27 ≠ 0 → col 15 ≠ 2 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl538 hu a3 a4
    let p2 := fun hu => cl409 hu a4
    let p3 := fun hu => cl319 hu a4
    let p4 := fun hu => cl439 a0 hu
    let p5 := fun hu => cl547 hu a0 a2 p1 a3 p2
    let p6 := of_not_ne (fun hu => cl38 p5 hu p3)
    let p7 := fun hu => cl288 p6 hu
    let p8 := fun hu => cl291 p6 hu
    let p9 := fun hu => cl300 p6 hu
    let p10 := fun hu => cl303 p6 hu
    let p11 := fun hu => cl306 p6 hu
    let p12 := fun hu => cl309 p6 hu
    let p13 := fun hu => cl315 p6 hu
    let p14 := of_not_ne (fun hu => cl138 hu p10 p0)
    let p15 := of_not_ne (fun hu => cl182 hu p13 p1)
    let p16 := fun hu => cl458 hu p14
    let p17 := fun hu => cl416 hu p15
    let p18 := of_not_ne (fun hu => cl532 p4 hu a1 p16 p12 p9 p8 a3 p2)
    let p19 := fun hu => cl372 p18 hu
    let p20 := of_not_ne (fun hu => cl512 p18 a1 hu p16 p12 p8 p7 a3 p2)
    let p21 := of_not_ne (fun hu => cl541 p18 hu p16 p12 p8 a3 p2)
    let p22 := fun hu => cl246 p20 hu
    let p23 := fun hu => cl197 p21 hu
    let p24 := of_not_ne (fun hu => cl94 p17 p22 hu)
    let p25 := of_not_ne (fun hu => cl54 p23 p7 hu)
    let p26 := fun hu => cl415 p24 hu
    let p27 := fun hu => cl346 p25 hu
    let p28 := of_not_ne (fun hu => cl146 hu p11 p26)
    let p29 := of_not_ne (fun hu => cl122 hu p19 p27)
    cl449 p29 p28
  have cl549 : col 9 = 1 → col 5 ≠ 1 → col 15 ≠ 2 → col 7 ≠ 0 → col 45 ≠ 2 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl288 a0 hu
    let p2 := fun hu => cl291 a0 hu
    let p3 := fun hu => cl294 a0 hu
    let p4 := fun hu => cl297 a0 hu
    let p5 := fun hu => cl300 a0 hu
    let p6 := fun hu => cl303 a0 hu
    let p7 := fun hu => cl309 a0 hu
    let p8 := fun hu => cl315 a0 hu
    let p9 := of_not_ne (fun hu => cl138 hu p6 p0)
    let p10 := of_not_ne (fun hu => cl182 hu p8 a4)
    let p11 := fun hu => cl458 hu p9
    let p12 := fun hu => cl416 hu p10
    let p13 := of_not_ne (fun hu => cl533 hu a2 a1 p11 p7 p5 p4 p3 p1 p2 a5 a6)
    let p14 := fun hu => cl254 hu p13
    let p15 := of_not_ne (fun hu => cl510 p13 a3 hu a2)
    let p16 := of_not_ne (fun hu => cl22 p14 a1 hu)
    let p17 := fun hu => cl348 p15 hu
    let p18 := fun hu => cl247 p16 hu
    cl94 p12 p17 p18
  have cl550 : col 23 ≠ 2 → col 9 = 0 → col 5 ≠ 1 → col 7 ≠ 1 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl314 a1 hu
    let p1 := fun hu => cl538 hu a4 a5
    let p2 := of_not_ne (fun hu => cl182 p0 hu p1)
    let p3 := fun hu => cl417 hu p2
    let p4 := of_not_ne (fun hu => cl94 hu p3 a0)
    let p5 := of_not_ne (fun hu => cl521 a2 hu a3 a1 a0 a4 a5)
    cl347 p5 p4
  have cl551 : col 27 = 1 → col 7 ≠ 0 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl546 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => cl30 a1 p1 hu)
    let p3 := fun hu => cl271 p2 hu
    let p4 := fun hu => cl538 hu a2 a3
    let p5 := fun hu => cl409 hu a3
    let p6 := fun hu => cl319 hu a3
    let p7 := fun hu => cl249 hu a0
    let p8 := fun hu => cl549 hu p7 p3 a1 p4 a2 p5
    let p9 := of_not_ne (fun hu => cl38 hu p8 p6)
    let p10 := fun hu => cl287 p9 hu
    let p11 := fun hu => cl290 p9 hu
    let p12 := fun hu => cl302 p9 hu
    let p13 := fun hu => cl305 p9 hu
    let p14 := fun hu => cl308 p9 hu
    let p15 := of_not_ne (fun hu => cl138 p12 hu p0)
    let p16 := fun hu => cl459 hu p15
    let p17 := of_not_ne (fun hu => cl550 hu p9 p7 p1 a2 a3)
    let p18 := fun hu => cl247 hu p17
    let p19 := fun hu => cl415 p17 hu
    let p20 := of_not_ne (fun hu => cl543 a0 hu p18 p16 p14 p11 p10 a2 p5)
    let p21 := of_not_ne (fun hu => cl146 p13 hu p19)
    cl450 p20 p21
  have cl552 : col 9 = 0 → col 7 ≠ 0 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl551 hu a1 a2 a3
    let p1 := fun hu => cl546 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => cl30 a1 p1 hu)
    let p3 := fun hu => cl271 p2 hu
    let p4 := fun hu => cl538 hu a2 a3
    let p5 := fun hu => cl409 hu a3
    let p6 := fun hu => cl527 hu p3 a0 a2 p5
    let p7 := fun hu => cl547 a0 hu p3 p4 a2 p5
    let p8 := of_not_ne (fun hu => cl550 hu a0 p6 p1 a2 a3)
    let p9 := of_not_ne (fun hu => cl110 hu p0 p7)
    let p10 := fun hu => cl247 hu p8
    let p11 := fun hu => cl248 hu p9
    cl22 p11 p6 p10
  have cl553 : col 7 ≠ 0 → col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl538 hu a1 a2
    let p2 := fun hu => cl409 hu a2
    let p3 := fun hu => cl319 hu a2
    let p4 := fun hu => cl546 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => cl30 a0 p4 hu)
    let p6 := fun hu => cl271 p5 hu
    let p7 := fun hu => cl551 hu a0 a1 a2
    let p8 := fun hu => cl552 hu a0 a1 a2
    let p9 := of_not_ne (fun hu => cl38 p8 hu p3)
    let p10 := fun hu => cl288 p9 hu
    let p11 := fun hu => cl291 p9 hu
    let p12 := fun hu => cl303 p9 hu
    let p13 := fun hu => cl306 p9 hu
    let p14 := fun hu => cl309 p9 hu
    let p15 := fun hu => cl315 p9 hu
    let p16 := of_not_ne (fun hu => cl549 p9 hu p6 a0 p1 a1 p2)
    let p17 := of_not_ne (fun hu => cl138 hu p12 p0)
    let p18 := of_not_ne (fun hu => cl182 hu p15 p1)
    let p19 := fun hu => cl246 p16 hu
    let p20 := fun hu => cl252 p16 hu
    let p21 := fun hu => cl458 hu p17
    let p22 := fun hu => cl416 hu p18
    let p23 := of_not_ne (fun hu => cl94 p22 p19 hu)
    let p24 := fun hu => cl415 p23 hu
    let p25 := of_not_ne (fun hu => cl146 hu p13 p24)
    let p26 := fun hu => cl449 hu p25
    let p27 := of_not_ne (fun hu => cl122 p26 p20 hu)
    let p28 := fun hu => cl346 hu p27
    let p29 := fun hu => cl373 hu p27
    let p30 := of_not_ne (fun hu => cl54 hu p10 p28)
    let p31 := fun hu => cl197 hu p30
    let p32 := fun hu => cl541 hu p31 p21 p14 p11 a1 p2
    let p33 := of_not_ne (fun hu => cl66 hu p32 p29)
    let p34 := fun hu => cl368 p33 hu
    let p35 := fun hu => cl548 hu p34 p6 a1 a2
    cl110 p34 p7 p35
  have cl554 : col 5 = 1 → col 30 ≠ 0 → col 32 ≠ 0 → col 37 ≠ 1 → col 26 ≠ 1 → col 17 ≠ 1 → col 13 ≠ 1 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl249 a0 hu
    let p1 := fun hu => cl252 a0 hu
    let p2 := of_not_ne (fun hu => cl122 a1 p1 hu)
    let p3 := fun hu => cl346 hu p2
    let p4 := fun hu => cl373 hu p2
    let p5 := of_not_ne (fun hu => cl54 hu a6 p3)
    let p6 := fun hu => cl197 hu p5
    let p7 := fun hu => cl541 hu p6 a2 a3 a5 a7 a8
    let p8 := of_not_ne (fun hu => cl66 hu p7 p4)
    let p9 := fun hu => cl368 p8 hu
    let p10 := of_not_ne (fun hu => cl110 p9 p0 hu)
    let p11 := of_not_ne (fun hu => cl532 hu p7 p9 a2 a3 a4 a5 a7 a8)
    cl439 p10 p11
  have cl555 : col 9 = 1 → col 44 ≠ 1 → col 14 ≠ 0 → col 6 ≠ 0 → col 45 ≠ 2 → col 42 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl492 hu
    let p2 := fun hu => cl216 hu a0
    let p3 := fun hu => cl288 a0 hu
    let p4 := fun hu => cl291 a0 hu
    let p5 := fun hu => cl294 a0 hu
    let p6 := fun hu => cl297 a0 hu
    let p7 := fun hu => cl300 a0 hu
    let p8 := fun hu => cl303 a0 hu
    let p9 := fun hu => cl306 a0 hu
    let p10 := fun hu => cl309 a0 hu
    let p11 := fun hu => cl315 a0 hu
    let p12 := of_not_ne (fun hu => cl10 hu p2 p0)
    let p13 := of_not_ne (fun hu => cl138 hu p8 p1)
    let p14 := of_not_ne (fun hu => cl182 hu p11 a4)
    let p15 := fun hu => cl221 p12 hu
    let p16 := fun hu => cl458 hu p13
    let p17 := fun hu => cl416 hu p14
    let p18 := fun hu => cl446 hu p14
    let p19 := of_not_ne (fun hu => cl178 p15 a1 hu)
    let p20 := fun hu => cl265 hu p19
    let p21 := of_not_ne (fun hu => cl26 a3 hu p20)
    let p22 := fun hu => cl261 p21 hu
    let p23 := of_not_ne (fun hu => cl118 p18 p22 hu)
    let p24 := fun hu => cl352 hu p23
    let p25 := of_not_ne (fun hu => cl58 a2 hu p24)
    let p26 := fun hu => cl348 p25 hu
    let p27 := fun hu => cl354 p25 hu
    let p28 := of_not_ne (fun hu => cl94 p17 p26 hu)
    let p29 := fun hu => cl247 hu p28
    let p30 := fun hu => cl415 p28 hu
    let p31 := of_not_ne (fun hu => cl146 hu p9 p30)
    let p32 := fun hu => cl449 hu p31
    let p33 := fun hu => cl554 hu p32 p16 p10 p7 p4 p3 a5 a6
    let p34 := of_not_ne (fun hu => cl22 hu p33 p29)
    let p35 := fun hu => cl254 p34 hu
    let p36 := of_not_ne (fun hu => cl533 p35 hu p33 p16 p10 p7 p6 p5 p3 p4 a5 a6)
    let p37 := of_not_ne (fun hu => cl154 p35 p27 hu)
    cl361 p36 p37
  have cl556 : col 42 ≠ 2 → col 47 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl445 hu a1
    let p2 := fun hu => cl409 hu a1
    let p3 := fun hu => cl319 hu a1
    let p4 := fun hu => cl538 hu a0 a1
    let p5 := of_not_ne (fun hu => cl553 hu a0 a1)
    let p6 := fun hu => cl31 p5 hu
    let p7 := fun hu => cl257 hu p5
    let p8 := fun hu => cl266 p5 hu
    let p9 := fun hu => cl269 p5 hu
    let p10 := fun hu => cl536 p5 hu p1
    let p11 := fun hu => cl555 hu p10 p8 p7 p4 a0 p2
    let p12 := of_not_ne (fun hu => cl38 hu p11 p3)
    let p13 := fun hu => cl287 p12 hu
    let p14 := fun hu => cl290 p12 hu
    let p15 := fun hu => cl293 p12 hu
    let p16 := fun hu => cl302 p12 hu
    let p17 := fun hu => cl305 p12 hu
    let p18 := fun hu => cl308 p12 hu
    let p19 := fun hu => cl311 p12 hu
    let p20 := of_not_ne (fun hu => cl138 p16 hu p0)
    let p21 := fun hu => cl520 hu p6 p19 p1
    let p22 := fun hu => cl459 hu p20
    let p23 := of_not_ne (fun hu => cl62 p9 hu p21)
    let p24 := fun hu => cl527 hu p21 p12 a0 p2
    let p25 := fun hu => cl547 p12 hu p21 p4 a0 p2
    let p26 := fun hu => cl357 p23 hu
    let p27 := of_not_ne (fun hu => cl550 hu p12 p24 p6 a0 a1)
    let p28 := of_not_ne (fun hu => cl90 p15 p26 hu)
    let p29 := fun hu => cl247 hu p27
    let p30 := fun hu => cl415 p27 hu
    let p31 := fun hu => cl412 p28 hu
    let p32 := of_not_ne (fun hu => cl146 p17 hu p30)
    let p33 := fun hu => cl525 hu p31 p12 a0 p2
    let p34 := fun hu => cl450 hu p32
    let p35 := of_not_ne (fun hu => cl110 p33 hu p25)
    cl543 p35 p34 p29 p22 p18 p14 p13 a0 p2
  have cl557 : col 11 = 1 → False := fun a0 =>
    let p0 := fun hu => cl487 hu
    let p1 := fun hu => cl479 hu
    let p2 := fun hu => cl490 hu
    let p3 := fun hu => cl225 hu a0
    let p4 := fun hu => cl327 a0 hu
    let p5 := of_not_ne (fun hu => cl14 hu p3 p0)
    let p6 := of_not_ne (fun hu => cl158 p1 p4 hu)
    let p7 := fun hu => cl230 p5 hu
    let p8 := fun hu => cl472 p6 hu
    cl186 p7 p2 p8
  have cl558 : col 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl557 hu
    let p1 := fun hu => cl489 hu
    cl46 p1 p0 a0
  have cl559 : col 39 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl558 hu)
    cl328 p0 a0
  have cl560 : col 42 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl558 hu)
    cl331 p0 a0
  have cl561 : col 39 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl559 hu
    let p1 := fun hu => cl479 hu
    cl158 p1 a0 p0
  have cl562 : col 47 = 2 → False := fun a0 =>
    let p0 := fun hu => cl560 hu
    cl556 p0 a0
  have cl563 : col 23 = 2 → col 9 = 0 → col 36 ≠ 0 → col 32 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl308 a1 hu
    let p2 := fun hu => cl299 a1 hu
    let p3 := fun hu => cl290 a1 hu
    let p4 := fun hu => cl287 a1 hu
    let p5 := fun hu => cl247 hu a0
    let p6 := fun hu => cl415 a0 hu
    let p7 := of_not_ne (fun hu => cl22 hu a5 p5)
    let p8 := of_not_ne (fun hu => cl146 a2 hu p6)
    let p9 := fun hu => cl248 p7 hu
    let p10 := fun hu => cl251 p7 hu
    let p11 := fun hu => cl450 hu p8
    let p12 := fun hu => cl543 hu p11 p5 a3 p1 p3 p4 p0 a4
    let p13 := of_not_ne (fun hu => cl122 p10 p11 hu)
    let p14 := of_not_ne (fun hu => cl110 p9 p12 hu)
    let p15 := fun hu => cl373 hu p13
    let p16 := fun hu => cl439 p14 hu
    let p17 := fun hu => cl544 p14 hu p11 a3 p1 p2 p3 p4 p0 a4
    let p18 := fun hu => cl503 hu p11 p15 p4
    let p19 := of_not_ne (fun hu => cl522 p16 p11 p12 a1 hu p3 p0 a4)
    let p20 := of_not_ne (fun hu => cl130 hu a3 p17)
    let p21 := fun hu => cl505 hu p18 a3 p1 p3 p0 a4
    let p22 := fun hu => cl279 hu p19
    let p23 := fun hu => cl426 p19 hu
    let p24 := fun hu => cl380 hu p20
    let p25 := of_not_ne (fun hu => cl66 p21 hu p15)
    let p26 := of_not_ne (fun hu => cl150 p1 p23 hu)
    let p27 := fun hu => cl366 p25 hu
    let p28 := fun hu => cl205 hu p26
    let p29 := of_not_ne (fun hu => cl74 p24 p27 hu)
    let p30 := of_not_ne (fun hu => cl2 hu p18 p28)
    let p31 := fun hu => cl277 hu p29
    let p32 := fun hu => cl194 p30 hu
    cl34 p32 p22 p31
  have cl564 : col 6 = 2 → col 4 ≠ 0 → col 44 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl235 hu a0
    let p2 := fun hu => cl265 a0 hu
    let p3 := of_not_ne (fun hu => cl18 a1 hu p1)
    let p4 := of_not_ne (fun hu => cl178 hu a2 p2)
    let p5 := fun hu => cl243 p3 hu
    let p6 := fun hu => cl455 hu p4
    cl126 p6 p5 p0
  have cl565 : col 7 = 2 → col 15 ≠ 1 → col 38 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl268 a0 hu
    let p1 := fun hu => cl271 a0 hu
    let p2 := of_not_ne (fun hu => cl58 a3 hu p0)
    let p3 := of_not_ne (fun hu => cl62 hu a1 p1)
    let p4 := fun hu => cl354 p2 hu
    let p5 := fun hu => cl359 p3 hu
    cl154 p5 p4 a2
  have cl566 : col 7 = 1 → col 14 ≠ 0 → col 6 ≠ 2 → col 44 ≠ 1 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl258 hu a0
    let p1 := fun hu => cl267 a0 hu
    let p2 := of_not_ne (fun hu => cl26 hu p0 a2)
    let p3 := of_not_ne (fun hu => cl58 a1 p1 hu)
    let p4 := fun hu => cl260 p2 hu
    let p5 := fun hu => cl263 p2 hu
    let p6 := fun hu => cl352 p3 hu
    let p7 := of_not_ne (fun hu => cl178 p5 a3 hu)
    let p8 := of_not_ne (fun hu => cl118 p4 hu p6)
    let p9 := fun hu => cl325 hu p7
    let p10 := fun hu => cl321 hu p8
    cl42 a4 p10 p9
  have cl567 : col 7 = 0 → col 6 ≠ 2 → col 4 ≠ 0 → col 28 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl257 hu a0
    let p1 := fun hu => cl272 a0 hu
    let p2 := of_not_ne (fun hu => cl26 p0 hu a1)
    let p3 := of_not_ne (fun hu => cl114 p1 a3 hu)
    let p4 := fun hu => cl234 hu p2
    let p5 := fun hu => cl241 hu p3
    cl18 a2 p4 p5
  have cl568 : col 23 = 0 → col 9 = 0 → col 21 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl562 hu
    let p2 := fun hu => cl560 hu
    let p3 := fun hu => cl317 a1 hu
    let p4 := of_not_ne (fun hu => cl190 p3 hu p1)
    let p5 := fun hu => cl408 hu p4
    let p6 := of_not_ne (fun hu => cl86 hu p5 a2)
    let p7 := fun hu => cl236 hu p6
    let p8 := fun hu => cl215 hu a1
    let p9 := of_not_ne (fun hu => cl10 p8 hu p0)
    let p10 := fun hu => cl222 p9 hu
    let p11 := fun hu => cl564 hu p7 p10
    let p12 := fun hu => cl444 hu p4
    let p13 := fun hu => cl567 hu p11 p7 p12
    let p14 := fun hu => cl293 a1 hu
    let p15 := fun hu => cl284 a1 hu
    let p16 := fun hu => cl245 hu a0
    let p17 := fun hu => cl347 hu a0
    let p18 := of_not_ne (fun hu => cl22 p16 a3 hu)
    let p19 := fun hu => cl250 p18 hu
    let p20 := fun hu => cl256 p18 hu
    let p21 := fun hu => cl566 hu p17 p11 p10 p15
    let p22 := of_not_ne (fun hu => cl30 p13 p21 hu)
    let p23 := of_not_ne (fun hu => cl565 p22 hu p20 p17)
    let p24 := of_not_ne (fun hu => cl495 p23 p14 hu p20)
    let p25 := fun hu => cl145 p24 hu
    let p26 := fun hu => cl435 hu p24
    let p27 := fun hu => cl525 hu p25 a1 p2 a2
    cl110 p27 p26 p19
  have cl569 : col 29 = 1 → col 6 ≠ 2 → col 44 ≠ 1 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl261 hu a0
    let p1 := fun hu => cl321 hu a0
    let p2 := of_not_ne (fun hu => cl26 hu p0 a1)
    let p3 := of_not_ne (fun hu => cl42 a3 p1 hu)
    let p4 := fun hu => cl263 p2 hu
    let p5 := fun hu => cl325 p3 hu
    cl178 p4 a2 p5
  have cl570 : col 9 = 0 → col 36 ≠ 0 → col 32 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl562 hu
    let p2 := fun hu => cl215 hu a0
    let p3 := fun hu => cl284 a0 hu
    let p4 := fun hu => cl314 a0 hu
    let p5 := fun hu => cl317 a0 hu
    let p6 := of_not_ne (fun hu => cl10 p2 hu p0)
    let p7 := of_not_ne (fun hu => cl190 p5 hu p1)
    let p8 := fun hu => cl222 p6 hu
    let p9 := fun hu => cl408 hu p7
    let p10 := fun hu => cl444 hu p7
    let p11 := of_not_ne (fun hu => cl86 hu p9 a3)
    let p12 := fun hu => cl236 hu p11
    let p13 := fun hu => cl563 hu a0 a1 a2 a3 a4
    let p14 := fun hu => cl564 hu p12 p8
    let p15 := fun hu => cl567 hu p14 p12 p10
    let p16 := fun hu => cl568 hu a0 a3 a4
    let p17 := of_not_ne (fun hu => cl94 p16 hu p13)
    let p18 := fun hu => cl348 hu p17
    let p19 := fun hu => cl417 p17 hu
    let p20 := of_not_ne (fun hu => cl182 p4 p19 hu)
    let p21 := fun hu => cl448 hu p20
    let p22 := fun hu => cl569 hu p14 p8 p3
    let p23 := of_not_ne (fun hu => cl118 hu p22 p21)
    let p24 := fun hu => cl350 hu p23
    let p25 := fun hu => cl566 hu p24 p14 p8 p3
    let p26 := of_not_ne (fun hu => cl58 p24 p18 hu)
    let p27 := of_not_ne (fun hu => cl30 p15 p25 hu)
    cl268 p27 p26
  have cl571 : col 16 = 1 → col 43 ≠ 1 → col 25 ≠ 1 → col 17 ≠ 0 → col 27 ≠ 0 → col 32 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl366 a0 hu
    let p2 := fun hu => cl369 a0 hu
    let p3 := of_not_ne (fun hu => cl110 a4 p2 hu)
    let p4 := fun hu => cl439 p3 hu
    let p5 := of_not_ne (fun hu => cl174 hu a1 p4)
    let p6 := fun hu => cl383 hu p5
    let p7 := fun hu => cl431 hu p5
    let p8 := of_not_ne (fun hu => cl74 p6 p1 hu)
    let p9 := fun hu => cl506 hu p1 p7 p4
    let p10 := fun hu => cl277 hu p8
    let p11 := of_not_ne (fun hu => cl130 hu a5 p9)
    let p12 := fun hu => cl504 hu a2 p10 a3 a6
    let p13 := fun hu => cl461 p11 hu
    cl170 p13 p12 p0
  have cl572 : col 42 = 1 → col 0 ≠ 0 → col 25 ≠ 1 → col 17 ≠ 0 → col 37 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl405 hu a0
    let p1 := of_not_ne (fun hu => cl504 a0 a2 hu a3 a5)
    let p2 := fun hu => cl502 hu p0 a3 a5
    let p3 := fun hu => cl196 hu p1
    let p4 := of_not_ne (fun hu => cl102 hu a2 p2)
    let p5 := of_not_ne (fun hu => cl2 a1 hu p3)
    let p6 := fun hu => cl425 p4 hu
    let p7 := fun hu => cl204 p5 hu
    cl150 p6 p7 a4
  have cl573 : col 8 = 2 → col 0 ≠ 0 → col 25 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl196 hu a0
    let p1 := fun hu => cl280 a0 hu
    let p2 := of_not_ne (fun hu => cl2 a1 hu p0)
    let p3 := of_not_ne (fun hu => cl102 hu a2 p1)
    let p4 := fun hu => cl204 p2 hu
    let p5 := fun hu => cl425 p3 hu
    cl150 p5 p4 a3
  have cl574 : col 21 = 0 → col 35 ≠ 2 → col 16 ≠ 2 → col 27 ≠ 0 → col 15 ≠ 2 → col 28 ≠ 2 → col 9 = 2 → col 32 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl560 hu
    let p2 := fun hu => cl313 a6 hu
    let p3 := fun hu => cl310 a6 hu
    let p4 := fun hu => cl298 a6 hu
    let p5 := fun hu => cl295 a6 hu
    let p6 := fun hu => cl292 a6 hu
    let p7 := fun hu => cl374 hu a0
    let p8 := fun hu => cl407 a0 hu
    let p9 := of_not_ne (fun hu => cl70 p7 hu p6)
    let p10 := of_not_ne (fun hu => cl190 p8 hu p0)
    let p11 := fun hu => cl378 p9 hu
    let p12 := fun hu => cl444 hu p10
    let p13 := of_not_ne (fun hu => cl114 hu p12 a5)
    let p14 := fun hu => cl440 p13 hu
    let p15 := of_not_ne (fun hu => cl162 p14 hu p2)
    let p16 := fun hu => cl363 hu p15
    let p17 := of_not_ne (fun hu => cl62 hu p16 a4)
    let p18 := fun hu => cl356 p17 hu
    let p19 := of_not_ne (fun hu => cl90 p18 hu p5)
    let p20 := fun hu => cl411 p19 hu
    let p21 := of_not_ne (fun hu => cl142 hu p20 a1)
    let p22 := fun hu => cl419 hu p21
    let p23 := of_not_ne (fun hu => cl98 p22 hu p4)
    let p24 := fun hu => cl423 p23 hu
    let p25 := fun hu => cl571 hu p24 p11 p7 a3 a7 a8
    let p26 := of_not_ne (fun hu => cl66 hu p25 a2)
    let p27 := fun hu => cl200 hu p26
    let p28 := fun hu => cl365 p26 hu
    let p29 := fun hu => cl572 hu p27 p11 p7 p3 a8
    let p30 := of_not_ne (fun hu => cl170 hu p29 p1)
    let p31 := fun hu => cl281 hu p30
    let p32 := fun hu => cl461 hu p30
    let p33 := of_not_ne (fun hu => cl130 p32 a7 hu)
    let p34 := fun hu => cl382 hu p33
    let p35 := fun hu => cl573 hu p27 p11 p3
    let p36 := of_not_ne (fun hu => cl74 p28 hu p34)
    let p37 := of_not_ne (fun hu => cl34 p31 hu p35)
    cl276 p37 p36
  have cl575 : col 8 ≠ 2 → col 8 ≠ 0 → col 25 ≠ 0 → col 17 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl560 hu
    let p1 := of_not_ne (fun hu => cl34 a1 hu a0)
    let p2 := fun hu => cl511 hu a2 a0 a3 a4
    let p3 := fun hu => cl282 p1 hu
    cl170 p2 p3 p0
  have cl576 : col 5 = 0 → col 38 ≠ 1 → col 15 ≠ 2 → col 28 ≠ 2 → col 30 ≠ 1 → col 9 = 2 → col 32 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl313 a5 hu
    let p2 := fun hu => cl310 a5 hu
    let p3 := fun hu => cl301 a5 hu
    let p4 := fun hu => cl298 a5 hu
    let p5 := fun hu => cl295 a5 hu
    let p6 := fun hu => cl292 a5 hu
    let p7 := fun hu => cl248 a0 hu
    let p8 := fun hu => cl251 a0 hu
    let p9 := fun hu => cl254 a0 hu
    let p10 := of_not_ne (fun hu => cl122 p8 a4 hu)
    let p11 := of_not_ne (fun hu => cl154 p9 a1 hu)
    let p12 := fun hu => cl373 hu p10
    let p13 := fun hu => cl469 hu p11
    let p14 := fun hu => cl574 hu p13 p12 p7 a2 a3 a5 a6 a7
    let p15 := of_not_ne (fun hu => cl86 p14 hu a7)
    let p16 := fun hu => cl375 hu p15
    let p17 := fun hu => cl408 p15 hu
    let p18 := of_not_ne (fun hu => cl70 hu p16 p6)
    let p19 := of_not_ne (fun hu => cl190 hu p17 p0)
    let p20 := fun hu => cl377 p18 hu
    let p21 := fun hu => cl443 hu p19
    let p22 := of_not_ne (fun hu => cl114 p21 hu a3)
    let p23 := fun hu => cl441 p22 hu
    let p24 := of_not_ne (fun hu => cl162 hu p23 p1)
    let p25 := fun hu => cl362 hu p24
    let p26 := of_not_ne (fun hu => cl62 p25 hu a2)
    let p27 := fun hu => cl357 p26 hu
    let p28 := of_not_ne (fun hu => cl90 hu p27 p5)
    let p29 := fun hu => cl410 p28 hu
    let p30 := of_not_ne (fun hu => cl142 p29 hu p13)
    let p31 := fun hu => cl420 hu p30
    let p32 := fun hu => cl435 hu p30
    let p33 := of_not_ne (fun hu => cl98 hu p31 p4)
    let p34 := of_not_ne (fun hu => cl110 p7 p32 hu)
    let p35 := fun hu => cl422 p33 hu
    let p36 := fun hu => cl439 p34 hu
    let p37 := of_not_ne (fun hu => cl174 p35 hu p36)
    let p38 := fun hu => cl384 hu p37
    let p39 := fun hu => cl432 hu p37
    let p40 := of_not_ne (fun hu => cl106 hu p39 p3)
    let p41 := fun hu => cl428 p40 hu
    let p42 := of_not_ne (fun hu => cl130 p41 a6 hu)
    let p43 := fun hu => cl382 hu p42
    let p44 := of_not_ne (fun hu => cl513 p42 hu p7 p39 p36)
    let p45 := of_not_ne (fun hu => cl74 hu p38 p43)
    let p46 := fun hu => cl201 hu p44
    let p47 := fun hu => cl275 hu p45
    let p48 := of_not_ne (fun hu => cl575 hu p47 p20 p16 a7)
    let p49 := fun hu => cl196 hu p48
    let p50 := fun hu => cl280 p48 hu
    let p51 := of_not_ne (fun hu => cl2 hu p46 p49)
    let p52 := of_not_ne (fun hu => cl102 p20 hu p50)
    let p53 := fun hu => cl203 p51 hu
    let p54 := fun hu => cl426 p52 hu
    cl150 p53 p54 p2
  have cl577 : col 8 = 2 → col 25 ≠ 0 → col 0 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl196 hu a0
    let p1 := fun hu => cl280 a0 hu
    let p2 := of_not_ne (fun hu => cl2 hu a2 p0)
    let p3 := of_not_ne (fun hu => cl102 a1 hu p1)
    let p4 := fun hu => cl203 p2 hu
    let p5 := fun hu => cl426 p3 hu
    cl150 p4 p5 a3
  have cl578 : col 7 = 2 → col 28 ≠ 2 → col 14 ≠ 0 → col 30 ≠ 1 → col 9 = 2 → col 32 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl313 a4 hu
    let p2 := fun hu => cl310 a4 hu
    let p3 := fun hu => cl301 a4 hu
    let p4 := fun hu => cl292 a4 hu
    let p5 := fun hu => cl289 a4 hu
    let p6 := fun hu => cl268 a0 hu
    let p7 := fun hu => cl271 a0 hu
    let p8 := of_not_ne (fun hu => cl58 a2 hu p6)
    let p9 := fun hu => cl354 p8 hu
    let p10 := fun hu => cl576 hu p9 p7 a1 a3 a4 a5 a6
    let p11 := of_not_ne (fun hu => cl22 p10 a7 hu)
    let p12 := fun hu => cl250 p11 hu
    let p13 := fun hu => cl253 p11 hu
    let p14 := fun hu => cl256 p11 hu
    let p15 := of_not_ne (fun hu => cl122 hu a3 p13)
    let p16 := of_not_ne (fun hu => cl565 a0 hu p14 a2)
    let p17 := fun hu => cl344 hu p15
    let p18 := fun hu => cl371 hu p15
    let p19 := fun hu => cl363 p16 hu
    let p20 := of_not_ne (fun hu => cl54 p17 hu p5)
    let p21 := of_not_ne (fun hu => cl162 hu p19 p1)
    let p22 := fun hu => cl198 hu p20
    let p23 := fun hu => cl440 hu p21
    let p24 := of_not_ne (fun hu => cl114 p23 hu a1)
    let p25 := fun hu => cl444 p24 hu
    let p26 := of_not_ne (fun hu => cl190 hu p25 p0)
    let p27 := fun hu => cl407 hu p26
    let p28 := of_not_ne (fun hu => cl86 p27 hu a6)
    let p29 := fun hu => cl375 hu p28
    let p30 := of_not_ne (fun hu => cl70 hu p29 p4)
    let p31 := fun hu => cl377 p30 hu
    let p32 := fun hu => cl577 hu p31 p22 p2
    let p33 := of_not_ne (fun hu => cl575 p32 hu p31 p29 a6)
    let p34 := fun hu => cl194 hu p33
    let p35 := fun hu => cl275 p33 hu
    let p36 := of_not_ne (fun hu => cl2 p34 p22 hu)
    let p37 := fun hu => cl202 p36 hu
    let p38 := of_not_ne (fun hu => cl66 p18 hu p37)
    let p39 := fun hu => cl366 p38 hu
    let p40 := fun hu => cl369 p38 hu
    let p41 := of_not_ne (fun hu => cl74 p35 p39 hu)
    let p42 := of_not_ne (fun hu => cl110 hu p40 p12)
    let p43 := fun hu => cl382 p41 hu
    let p44 := fun hu => cl385 p41 hu
    let p45 := fun hu => cl437 p42 hu
    let p46 := of_not_ne (fun hu => cl130 hu a5 p43)
    let p47 := of_not_ne (fun hu => cl174 p45 hu p44)
    let p48 := fun hu => cl428 hu p46
    let p49 := fun hu => cl432 hu p47
    cl106 p48 p49 p3
  have cl579 : col 27 = 0 → col 16 ≠ 2 → col 18 ≠ 0 → col 26 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl368 hu a0
    let p1 := fun hu => cl437 a0 hu
    let p2 := of_not_ne (fun hu => cl66 p0 hu a1)
    let p3 := fun hu => cl366 p2 hu
    let p4 := of_not_ne (fun hu => cl74 a2 p3 hu)
    let p5 := fun hu => cl382 p4 hu
    let p6 := fun hu => cl385 p4 hu
    let p7 := of_not_ne (fun hu => cl130 hu a4 p5)
    let p8 := of_not_ne (fun hu => cl174 p1 hu p6)
    let p9 := fun hu => cl428 hu p7
    let p10 := fun hu => cl432 hu p8
    cl106 p9 p10 a3
  have cl580 : col 5 = 0 → col 28 ≠ 2 → col 14 ≠ 0 → col 30 ≠ 1 → col 23 ≠ 1 → col 9 = 2 → col 32 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl245 a0 hu
    let p1 := fun hu => cl254 a0 hu
    let p2 := of_not_ne (fun hu => cl94 p0 a4 hu)
    let p3 := fun hu => cl349 hu p2
    let p4 := of_not_ne (fun hu => cl58 a2 hu p3)
    let p5 := fun hu => cl354 p4 hu
    let p6 := of_not_ne (fun hu => cl576 a0 p5 hu a1 a3 a5 a6 a7)
    let p7 := of_not_ne (fun hu => cl154 p1 p5 hu)
    cl361 p6 p7
  have cl581 : col 16 ≠ 2 → col 18 ≠ 0 → col 16 ≠ 0 → col 27 ≠ 2 → col 26 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl579 hu a0 a1 a4 a5
    let p1 := of_not_ne (fun hu => cl110 p0 hu a3)
    let p2 := fun hu => cl369 hu p1
    cl66 a2 p2 a0
  have cl582 : col 29 = 0 → col 4 ≠ 0 → col 10 ≠ 0 → col 6 ≠ 2 → col 44 ≠ 1 → col 30 ≠ 1 → col 23 ≠ 1 → col 9 = 2 → col 32 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl310 a7 hu
    let p2 := fun hu => cl301 a7 hu
    let p3 := fun hu => cl292 a7 hu
    let p4 := fun hu => cl289 a7 hu
    let p5 := fun hu => cl260 hu a0
    let p6 := fun hu => cl350 hu a0
    let p7 := of_not_ne (fun hu => cl26 p5 hu a3)
    let p8 := fun hu => cl566 hu p6 a3 a4 a2
    let p9 := fun hu => cl234 hu p7
    let p10 := of_not_ne (fun hu => cl18 a1 p9 hu)
    let p11 := fun hu => cl241 p10 hu
    let p12 := fun hu => cl578 hu p11 p6 a5 a7 a8 a9 a10
    let p13 := of_not_ne (fun hu => cl30 hu p8 p12)
    let p14 := of_not_ne (fun hu => cl567 p13 a3 a1 hu)
    let p15 := fun hu => cl444 p14 hu
    let p16 := of_not_ne (fun hu => cl190 hu p15 p0)
    let p17 := fun hu => cl407 hu p16
    let p18 := of_not_ne (fun hu => cl86 p17 hu a9)
    let p19 := fun hu => cl375 hu p18
    let p20 := of_not_ne (fun hu => cl70 hu p19 p3)
    let p21 := fun hu => cl377 p20 hu
    let p22 := fun hu => cl580 hu p11 p6 a5 a6 a7 a8 a9
    let p23 := of_not_ne (fun hu => cl22 p22 a10 hu)
    let p24 := fun hu => cl250 p23 hu
    let p25 := fun hu => cl253 p23 hu
    let p26 := of_not_ne (fun hu => cl122 hu a5 p25)
    let p27 := fun hu => cl371 hu p26
    let p28 := fun hu => cl344 hu p26
    let p29 := of_not_ne (fun hu => cl54 p28 hu p4)
    let p30 := fun hu => cl198 hu p29
    let p31 := fun hu => cl577 hu p21 p30 p1
    let p32 := of_not_ne (fun hu => cl575 p31 hu p21 p19 a9)
    let p33 := fun hu => cl194 hu p32
    let p34 := fun hu => cl275 p32 hu
    let p35 := of_not_ne (fun hu => cl2 p33 p30 hu)
    let p36 := of_not_ne (fun hu => cl581 hu p34 p27 p24 p2 a8)
    cl202 p35 p36
  have cl583 : col 17 ≠ 1 → col 8 ≠ 0 → col 8 ≠ 2 → col 17 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl70 hu a0 a3)
    let p1 := of_not_ne (fun hu => cl575 a2 a1 hu a0 a4)
    cl377 p0 p1
  have cl584 : col 7 = 2 → col 14 ≠ 0 → col 30 ≠ 1 → col 9 = 2 → col 32 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl274 a0 hu
    cl578 a0 p0 a1 a2 a3 a4 a5 a6
  have cl585 : col 5 = 2 → col 4 ≠ 0 → col 10 ≠ 0 → col 6 ≠ 2 → col 44 ≠ 1 → col 30 ≠ 1 → col 23 ≠ 1 → col 9 = 2 → col 32 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl310 a7 hu
    let p2 := fun hu => cl301 a7 hu
    let p3 := fun hu => cl292 a7 hu
    let p4 := fun hu => cl289 a7 hu
    let p5 := fun hu => cl247 a0 hu
    let p6 := fun hu => cl250 a0 hu
    let p7 := fun hu => cl253 a0 hu
    let p8 := of_not_ne (fun hu => cl94 hu a6 p5)
    let p9 := of_not_ne (fun hu => cl122 hu a5 p7)
    let p10 := fun hu => cl347 hu p8
    let p11 := fun hu => cl344 hu p9
    let p12 := fun hu => cl371 hu p9
    let p13 := fun hu => cl566 hu p10 a3 a4 a2
    let p14 := of_not_ne (fun hu => cl54 p11 hu p4)
    let p15 := fun hu => cl198 hu p14
    let p16 := fun hu => cl584 hu p10 a5 a7 a8 a9 a10
    let p17 := of_not_ne (fun hu => cl30 hu p13 p16)
    let p18 := of_not_ne (fun hu => cl567 p17 a3 a1 hu)
    let p19 := fun hu => cl444 p18 hu
    let p20 := of_not_ne (fun hu => cl190 hu p19 p0)
    let p21 := fun hu => cl407 hu p20
    let p22 := of_not_ne (fun hu => cl86 p21 hu a9)
    let p23 := fun hu => cl375 hu p22
    let p24 := of_not_ne (fun hu => cl70 hu p23 p3)
    let p25 := fun hu => cl377 p24 hu
    let p26 := fun hu => cl577 hu p25 p15 p1
    let p27 := of_not_ne (fun hu => cl575 p26 hu p25 p23 a9)
    let p28 := fun hu => cl194 hu p27
    let p29 := fun hu => cl275 p27 hu
    let p30 := of_not_ne (fun hu => cl2 p28 p15 hu)
    let p31 := of_not_ne (fun hu => cl581 hu p29 p12 p6 p2 a8)
    cl202 p30 p31
  have cl586 : col 14 ≠ 0 → col 4 ≠ 0 → col 10 ≠ 0 → col 6 ≠ 2 → col 44 ≠ 1 → col 30 ≠ 1 → col 23 ≠ 1 → col 9 = 2 → col 32 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl585 hu a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    let p1 := of_not_ne (fun hu => cl22 hu a10 p0)
    let p2 := fun hu => cl566 hu a0 a3 a4 a2
    let p3 := fun hu => cl584 hu a0 a5 a7 a8 a9 a10
    let p4 := of_not_ne (fun hu => cl580 p1 hu a0 a5 a6 a7 a8 a9)
    let p5 := of_not_ne (fun hu => cl30 hu p2 p3)
    let p6 := fun hu => cl117 hu p4
    cl567 p5 a3 a1 p6
  have cl587 : col 35 = 1 → col 15 ≠ 1 → col 38 ≠ 0 → col 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl411 hu a0
    let p1 := fun hu => cl468 a0 hu
    let p2 := of_not_ne (fun hu => cl90 hu p0 a3)
    let p3 := of_not_ne (fun hu => cl154 a2 p1 hu)
    let p4 := fun hu => cl356 hu p2
    let p5 := fun hu => cl361 hu p3
    cl62 p4 a1 p5
  have cl588 : col 16 = 0 → col 25 ≠ 1 → col 17 ≠ 0 → col 37 ≠ 2 → col 32 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl200 hu a0
    let p2 := fun hu => cl365 a0 hu
    let p3 := fun hu => cl573 hu p1 a1 a3
    let p4 := fun hu => cl572 hu p1 a1 a2 a3 a5
    let p5 := of_not_ne (fun hu => cl170 hu p4 p0)
    let p6 := fun hu => cl281 hu p5
    let p7 := fun hu => cl461 hu p5
    let p8 := of_not_ne (fun hu => cl34 p6 hu p3)
    let p9 := of_not_ne (fun hu => cl130 p7 a4 hu)
    let p10 := fun hu => cl276 p8 hu
    let p11 := fun hu => cl382 hu p9
    cl74 p2 p10 p11
  have cl589 : col 17 ≠ 0 → col 35 ≠ 1 → col 16 ≠ 2 → col 27 ≠ 0 → col 9 = 2 → col 32 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl310 a4 hu
    let p1 := fun hu => cl298 a4 hu
    let p2 := fun hu => cl292 a4 hu
    let p3 := of_not_ne (fun hu => cl70 a0 hu p2)
    let p4 := fun hu => cl378 p3 hu
    let p5 := fun hu => cl588 hu p4 a0 p0 a5 a6
    let p6 := of_not_ne (fun hu => cl66 p5 hu a2)
    let p7 := fun hu => cl369 p6 hu
    let p8 := of_not_ne (fun hu => cl571 p6 hu p4 a0 a3 a5 a6)
    let p9 := of_not_ne (fun hu => cl110 a3 p7 hu)
    let p10 := fun hu => cl423 hu p8
    let p11 := fun hu => cl436 p9 hu
    let p12 := of_not_ne (fun hu => cl98 hu p10 p1)
    let p13 := of_not_ne (fun hu => cl142 hu a1 p11)
    cl419 p12 p13
  have cl590 : col 7 = 1 → col 16 ≠ 2 → col 38 ≠ 0 → col 27 ≠ 0 → col 4 ≠ 0 → col 9 = 2 → col 32 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl295 a5 hu
    let p2 := fun hu => cl270 a0 hu
    let p3 := fun hu => cl273 a0 hu
    let p4 := fun hu => cl587 hu p2 a2 p1
    let p5 := of_not_ne (fun hu => cl589 hu p4 a1 a3 a5 a6 a7)
    let p6 := fun hu => cl374 p5 hu
    let p7 := of_not_ne (fun hu => cl86 p6 hu a7)
    let p8 := fun hu => cl237 hu p7
    let p9 := fun hu => cl408 p7 hu
    let p10 := of_not_ne (fun hu => cl18 a4 p8 hu)
    let p11 := of_not_ne (fun hu => cl190 hu p9 p0)
    let p12 := fun hu => cl241 p10 hu
    let p13 := fun hu => cl443 hu p11
    cl114 p13 p3 p12
  have cl591 : col 4 ≠ 0 → col 10 ≠ 0 → col 6 ≠ 2 → col 44 ≠ 1 → col 30 ≠ 1 → col 23 ≠ 1 → col 9 = 2 → col 32 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl313 a6 hu
    let p2 := fun hu => cl585 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    let p3 := of_not_ne (fun hu => cl22 hu a9 p2)
    let p4 := fun hu => cl248 p3 hu
    let p5 := fun hu => cl251 p3 hu
    let p6 := fun hu => cl254 p3 hu
    let p7 := of_not_ne (fun hu => cl122 p5 a4 hu)
    let p8 := fun hu => cl373 hu p7
    let p9 := of_not_ne (fun hu => cl586 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
    let p10 := fun hu => cl266 hu p9
    let p11 := fun hu => cl590 hu p8 p6 p4 a0 a6 a7 a8
    let p12 := of_not_ne (fun hu => cl30 p10 p11 hu)
    let p13 := fun hu => cl271 p12 hu
    let p14 := fun hu => cl274 p12 hu
    let p15 := of_not_ne (fun hu => cl576 p3 hu p13 p14 a4 a6 a7 a8)
    let p16 := fun hu => cl360 hu p15
    let p17 := fun hu => cl468 hu p15
    let p18 := of_not_ne (fun hu => cl62 hu p16 p13)
    let p19 := of_not_ne (fun hu => cl589 hu p17 p8 p4 a6 a7 a8)
    let p20 := fun hu => cl362 p18 hu
    let p21 := fun hu => cl374 p19 hu
    let p22 := of_not_ne (fun hu => cl162 p20 hu p1)
    let p23 := of_not_ne (fun hu => cl86 p21 hu a8)
    let p24 := fun hu => cl441 hu p22
    let p25 := fun hu => cl408 p23 hu
    let p26 := of_not_ne (fun hu => cl114 hu p24 p14)
    let p27 := of_not_ne (fun hu => cl190 hu p25 p0)
    cl443 p26 p27
  have cl592 : col 7 = 2 → col 15 ≠ 1 → col 28 ≠ 0 → col 40 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl271 a0 hu
    let p1 := fun hu => cl274 a0 hu
    let p2 := of_not_ne (fun hu => cl62 hu a1 p0)
    let p3 := of_not_ne (fun hu => cl114 a2 hu p1)
    let p4 := fun hu => cl362 p2 hu
    let p5 := fun hu => cl441 p3 hu
    cl162 p4 p5 a3
  have cl593 : col 7 = 0 → col 15 ≠ 1 → col 5 = 0 → col 4 ≠ 1 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl254 a2 hu
    let p2 := fun hu => cl245 a2 hu
    let p3 := fun hu => cl316 a4 hu
    let p4 := fun hu => cl286 a4 hu
    let p5 := fun hu => cl257 hu a0
    let p6 := fun hu => cl266 a0 hu
    let p7 := fun hu => cl269 a0 hu
    let p8 := of_not_ne (fun hu => cl62 p7 a1 hu)
    let p9 := fun hu => cl361 p8 hu
    let p10 := of_not_ne (fun hu => cl154 p1 hu p9)
    let p11 := fun hu => cl354 hu p10
    let p12 := of_not_ne (fun hu => cl58 p6 p11 hu)
    let p13 := fun hu => cl349 p12 hu
    let p14 := fun hu => cl352 p12 hu
    let p15 := of_not_ne (fun hu => cl94 p2 hu p13)
    let p16 := fun hu => cl417 p15 hu
    let p17 := of_not_ne (fun hu => cl182 hu p16 p3)
    let p18 := fun hu => cl446 hu p17
    let p19 := of_not_ne (fun hu => cl118 p18 hu p14)
    let p20 := fun hu => cl261 hu p19
    let p21 := fun hu => cl321 hu p19
    let p22 := of_not_ne (fun hu => cl26 p5 p20 hu)
    let p23 := of_not_ne (fun hu => cl42 hu p21 p4)
    let p24 := fun hu => cl235 hu p22
    let p25 := fun hu => cl265 p22 hu
    let p26 := fun hu => cl323 p23 hu
    let p27 := of_not_ne (fun hu => cl18 hu a3 p24)
    let p28 := of_not_ne (fun hu => cl178 p26 hu p25)
    let p29 := fun hu => cl242 p27 hu
    let p30 := fun hu => cl456 hu p28
    cl126 p29 p30 p0
  have cl594 : col 7 = 1 → col 5 = 0 → col 16 ≠ 2 → col 32 ≠ 1 → col 21 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl254 a1 hu
    let p2 := fun hu => cl248 a1 hu
    let p3 := fun hu => cl245 a1 hu
    let p4 := fun hu => cl316 a5 hu
    let p5 := fun hu => cl286 a5 hu
    let p6 := fun hu => cl258 hu a0
    let p7 := fun hu => cl267 a0 hu
    let p8 := of_not_ne (fun hu => cl590 a0 a2 p1 p2 hu a5 a3 a4)
    let p9 := fun hu => cl233 p8 hu
    let p10 := fun hu => cl242 p8 hu
    let p11 := of_not_ne (fun hu => cl26 p9 p6 hu)
    let p12 := of_not_ne (fun hu => cl126 p10 hu p0)
    let p13 := fun hu => cl262 p11 hu
    let p14 := fun hu => cl265 p11 hu
    let p15 := fun hu => cl456 p12 hu
    let p16 := of_not_ne (fun hu => cl178 hu p15 p14)
    let p17 := fun hu => cl323 hu p16
    let p18 := of_not_ne (fun hu => cl42 p17 hu p5)
    let p19 := fun hu => cl321 p18 hu
    let p20 := of_not_ne (fun hu => cl118 hu p19 p13)
    let p21 := fun hu => cl350 hu p20
    let p22 := fun hu => cl446 p20 hu
    let p23 := of_not_ne (fun hu => cl58 p21 p7 hu)
    let p24 := of_not_ne (fun hu => cl182 p22 hu p4)
    let p25 := fun hu => cl349 p23 hu
    let p26 := fun hu => cl417 hu p24
    cl94 p3 p26 p25
  have cl595 : col 32 = 2 → col 17 ≠ 1 → col 21 ≠ 2 → col 35 = 1 → col 27 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl292 a5 hu
    let p1 := of_not_ne (fun hu => cl70 hu a1 p0)
    let p2 := fun hu => cl377 p1 hu
    let p3 := fun hu => cl435 hu a3
    let p4 := of_not_ne (fun hu => cl110 a4 p3 hu)
    let p5 := fun hu => cl439 p4 hu
    let p6 := fun hu => cl420 hu a3
    let p7 := fun hu => cl298 a5 hu
    let p8 := of_not_ne (fun hu => cl98 hu p6 p7)
    let p9 := fun hu => cl422 p8 hu
    let p10 := of_not_ne (fun hu => cl174 p9 hu p5)
    let p11 := fun hu => cl432 hu p10
    let p12 := fun hu => cl384 hu p10
    let p13 := fun hu => cl310 a5 hu
    let p14 := fun hu => cl382 hu a0
    let p15 := of_not_ne (fun hu => cl513 a0 hu a4 p11 p5)
    let p16 := of_not_ne (fun hu => cl74 hu p12 p14)
    let p17 := fun hu => cl201 hu p15
    let p18 := fun hu => cl275 hu p16
    let p19 := fun hu => cl577 hu p2 p17 p13
    cl583 a1 p18 p19 p0 a2
  have cl596 : col 21 ≠ 2 → col 35 = 1 → col 21 ≠ 0 → col 27 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl435 hu a1
    let p2 := of_not_ne (fun hu => cl110 a3 p1 hu)
    let p3 := fun hu => cl439 p2 hu
    let p4 := fun hu => cl420 hu a1
    let p5 := fun hu => cl298 a4 hu
    let p6 := of_not_ne (fun hu => cl98 hu p4 p5)
    let p7 := fun hu => cl422 p6 hu
    let p8 := of_not_ne (fun hu => cl174 p7 hu p3)
    let p9 := fun hu => cl432 hu p8
    let p10 := fun hu => cl301 a4 hu
    let p11 := of_not_ne (fun hu => cl106 hu p9 p10)
    let p12 := fun hu => cl428 p11 hu
    let p13 := fun hu => cl384 hu p8
    let p14 := fun hu => cl310 a4 hu
    let p15 := fun hu => cl292 a4 hu
    let p16 := of_not_ne (fun hu => cl86 a2 hu a0)
    let p17 := fun hu => cl375 hu p16
    let p18 := of_not_ne (fun hu => cl70 hu p17 p15)
    let p19 := fun hu => cl377 p18 hu
    let p20 := fun hu => cl595 hu p17 a0 a1 a3 a4
    let p21 := of_not_ne (fun hu => cl130 p12 hu p20)
    let p22 := fun hu => cl462 p21 hu
    let p23 := of_not_ne (fun hu => cl170 hu p22 p0)
    let p24 := of_not_ne (fun hu => cl511 p23 p19 hu p17 a0)
    let p25 := fun hu => cl277 p24 hu
    let p26 := of_not_ne (fun hu => cl577 p24 p19 hu p14)
    let p27 := of_not_ne (fun hu => cl74 hu p13 p25)
    let p28 := fun hu => cl201 p26 hu
    cl514 p27 p28 a3 p3
  have cl597 : col 4 = 0 → col 7 = 0 → col 5 = 0 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl560 hu
    let p2 := fun hu => cl254 a2 hu
    let p3 := fun hu => cl248 a2 hu
    let p4 := fun hu => cl310 a3 hu
    let p5 := fun hu => cl301 a3 hu
    let p6 := fun hu => cl298 a3 hu
    let p7 := fun hu => cl295 a3 hu
    let p8 := fun hu => cl19 a0 hu
    let p9 := fun hu => cl236 a0 hu
    let p10 := fun hu => cl242 a0 hu
    let p11 := of_not_ne (fun hu => cl593 a1 hu a2 p8 a3)
    let p12 := of_not_ne (fun hu => cl126 p10 hu p0)
    let p13 := fun hu => cl65 p11 hu
    let p14 := fun hu => cl357 p11 hu
    let p15 := fun hu => cl402 hu p12
    let p16 := of_not_ne (fun hu => cl90 hu p14 p7)
    let p17 := fun hu => cl531 hu p2 p13 p14
    let p18 := fun hu => cl410 p16 hu
    let p19 := of_not_ne (fun hu => cl142 p18 hu p17)
    let p20 := fun hu => cl420 hu p19
    let p21 := fun hu => cl435 hu p19
    let p22 := of_not_ne (fun hu => cl98 hu p20 p6)
    let p23 := of_not_ne (fun hu => cl110 p3 p21 hu)
    let p24 := fun hu => cl422 p22 hu
    let p25 := fun hu => cl439 p23 hu
    let p26 := of_not_ne (fun hu => cl174 p24 hu p25)
    let p27 := fun hu => cl384 hu p26
    let p28 := fun hu => cl432 hu p26
    let p29 := of_not_ne (fun hu => cl106 hu p28 p5)
    let p30 := fun hu => cl428 p29 hu
    let p31 := of_not_ne (fun hu => cl596 hu p19 p9 p3 a3)
    let p32 := fun hu => cl397 hu p31
    let p33 := of_not_ne (fun hu => cl82 hu p15 p32)
    let p34 := fun hu => cl398 p33 hu
    let p35 := fun hu => cl404 p33 hu
    let p36 := of_not_ne (fun hu => cl170 p35 hu p1)
    let p37 := fun hu => cl282 hu p36
    let p38 := fun hu => cl462 hu p36
    let p39 := of_not_ne (fun hu => cl130 p30 p38 hu)
    let p40 := fun hu => cl382 hu p39
    let p41 := of_not_ne (fun hu => cl513 p39 hu p3 p28 p25)
    let p42 := of_not_ne (fun hu => cl74 hu p27 p40)
    let p43 := fun hu => cl201 hu p41
    let p44 := fun hu => cl275 hu p42
    let p45 := fun hu => cl577 hu p34 p43 p4
    cl34 p44 p37 p45
  have cl598 : col 16 = 1 → col 18 ≠ 2 → col 35 ≠ 1 → col 27 ≠ 0 → col 24 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl366 a0 hu
    let p1 := fun hu => cl369 a0 hu
    let p2 := of_not_ne (fun hu => cl74 hu p0 a1)
    let p3 := of_not_ne (fun hu => cl110 a3 p1 hu)
    let p4 := fun hu => cl383 p2 hu
    let p5 := fun hu => cl436 p3 hu
    let p6 := fun hu => cl439 p3 hu
    let p7 := of_not_ne (fun hu => cl142 hu a2 p5)
    let p8 := of_not_ne (fun hu => cl174 p4 hu p6)
    let p9 := fun hu => cl419 hu p7
    let p10 := fun hu => cl423 hu p8
    cl98 p9 p10 a4
  have cl599 : col 16 = 2 → col 20 = 1 → col 30 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl405 a1 hu
    let p2 := of_not_ne (fun hu => cl170 hu p1 p0)
    let p3 := fun hu => cl281 hu p2
    let p4 := fun hu => cl399 a1 hu
    let p5 := fun hu => cl310 a3 hu
    let p6 := fun hu => cl289 a3 hu
    let p7 := fun hu => cl202 hu a0
    let p8 := fun hu => cl373 a0 hu
    let p9 := of_not_ne (fun hu => cl122 a2 hu p8)
    let p10 := fun hu => cl345 hu p9
    let p11 := of_not_ne (fun hu => cl54 hu p10 p6)
    let p12 := fun hu => cl197 hu p11
    let p13 := fun hu => cl573 hu p12 p4 p5
    let p14 := of_not_ne (fun hu => cl2 p12 hu p7)
    let p15 := of_not_ne (fun hu => cl34 p3 hu p13)
    cl195 p14 p15
  have cl600 : col 18 ≠ 2 → col 16 ≠ 2 → col 35 ≠ 1 → col 8 ≠ 0 → col 25 ≠ 1 → col 27 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl310 a6 hu
    let p1 := fun hu => cl298 a6 hu
    let p2 := fun hu => cl598 hu a0 a2 a5 p1
    let p3 := of_not_ne (fun hu => cl66 hu p2 a1)
    let p4 := fun hu => cl200 hu p3
    let p5 := fun hu => cl365 p3 hu
    let p6 := fun hu => cl573 hu p4 a4 p0
    let p7 := of_not_ne (fun hu => cl74 p5 hu a0)
    let p8 := of_not_ne (fun hu => cl34 a3 hu p6)
    cl276 p8 p7
  have cl601 : col 21 = 2 → col 7 = 0 → col 5 = 0 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl560 hu
    let p2 := fun hu => cl597 hu a1 a2 a3
    let p3 := fun hu => cl266 a1 hu
    let p4 := fun hu => cl257 hu a1
    let p5 := fun hu => cl254 a2 hu
    let p6 := fun hu => cl251 a2 hu
    let p7 := fun hu => cl248 a2 hu
    let p8 := fun hu => cl301 a3 hu
    let p9 := fun hu => cl298 a3 hu
    let p10 := fun hu => cl286 a3 hu
    let p11 := fun hu => cl238 hu a0
    let p12 := fun hu => cl397 hu a0
    let p13 := of_not_ne (fun hu => cl18 p2 hu p11)
    let p14 := fun hu => cl234 p13 hu
    let p15 := fun hu => cl243 p13 hu
    let p16 := of_not_ne (fun hu => cl26 p4 p14 hu)
    let p17 := of_not_ne (fun hu => cl126 hu p15 p0)
    let p18 := fun hu => cl262 p16 hu
    let p19 := of_not_ne (fun hu => cl564 p16 p2 hu)
    let p20 := fun hu => cl401 hu p17
    let p21 := fun hu => cl324 hu p19
    let p22 := of_not_ne (fun hu => cl82 p20 hu p12)
    let p23 := of_not_ne (fun hu => cl42 hu p21 p10)
    let p24 := fun hu => cl399 p22 hu
    let p25 := fun hu => cl405 p22 hu
    let p26 := fun hu => cl320 p23 hu
    let p27 := of_not_ne (fun hu => cl170 hu p25 p1)
    let p28 := of_not_ne (fun hu => cl118 p26 hu p18)
    let p29 := fun hu => cl281 hu p27
    let p30 := fun hu => cl461 hu p27
    let p31 := fun hu => cl351 hu p28
    let p32 := of_not_ne (fun hu => cl58 p3 p31 hu)
    let p33 := fun hu => cl355 p32 hu
    let p34 := of_not_ne (fun hu => cl154 p5 hu p33)
    let p35 := fun hu => cl468 hu p34
    let p36 := fun hu => cl599 hu p22 p6 a3
    let p37 := of_not_ne (fun hu => cl600 hu p36 p35 p29 p24 p7 a3)
    let p38 := fun hu => cl382 p37 hu
    let p39 := fun hu => cl385 p37 hu
    let p40 := of_not_ne (fun hu => cl130 p30 hu p38)
    let p41 := fun hu => cl429 hu p40
    let p42 := of_not_ne (fun hu => cl106 hu p41 p8)
    let p43 := fun hu => cl431 p42 hu
    let p44 := of_not_ne (fun hu => cl174 p43 hu p39)
    let p45 := fun hu => cl423 hu p44
    let p46 := fun hu => cl438 hu p44
    let p47 := of_not_ne (fun hu => cl98 hu p45 p9)
    let p48 := of_not_ne (fun hu => cl110 p7 p46 hu)
    let p49 := fun hu => cl419 p47 hu
    let p50 := fun hu => cl436 p48 hu
    cl142 p49 p35 p50
  have cl602 : col 20 = 1 → col 8 ≠ 0 → col 7 = 0 → col 5 = 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl601 hu a2 a3 a4
    let p2 := fun hu => cl597 hu a2 a3 a4
    let p3 := fun hu => cl266 a2 hu
    let p4 := fun hu => cl254 a3 hu
    let p5 := fun hu => cl251 a3 hu
    let p6 := fun hu => cl248 a3 hu
    let p7 := fun hu => cl301 a4 hu
    let p8 := fun hu => cl298 a4 hu
    let p9 := fun hu => cl286 a4 hu
    let p10 := fun hu => cl396 a0 hu
    let p11 := fun hu => cl399 a0 hu
    let p12 := fun hu => cl599 hu a0 p5 a4
    let p13 := of_not_ne (fun hu => cl86 hu p10 p1)
    let p14 := fun hu => cl374 hu p13
    let p15 := fun hu => cl407 p13 hu
    let p16 := of_not_ne (fun hu => cl190 p15 hu p0)
    let p17 := fun hu => cl444 hu p16
    let p18 := of_not_ne (fun hu => cl567 a2 hu p2 p17)
    let p19 := fun hu => cl262 p18 hu
    let p20 := of_not_ne (fun hu => cl564 p18 p2 hu)
    let p21 := fun hu => cl324 hu p20
    let p22 := of_not_ne (fun hu => cl42 hu p21 p9)
    let p23 := fun hu => cl320 p22 hu
    let p24 := of_not_ne (fun hu => cl118 p23 hu p19)
    let p25 := fun hu => cl351 hu p24
    let p26 := of_not_ne (fun hu => cl58 p3 p25 hu)
    let p27 := fun hu => cl355 p26 hu
    let p28 := of_not_ne (fun hu => cl154 p4 hu p27)
    let p29 := fun hu => cl468 hu p28
    let p30 := of_not_ne (fun hu => cl589 p14 p29 p12 p6 a4 hu p1)
    let p31 := of_not_ne (fun hu => cl600 hu p12 p29 a1 p11 p6 a4)
    let p32 := fun hu => cl429 hu p30
    let p33 := fun hu => cl385 p31 hu
    let p34 := of_not_ne (fun hu => cl106 hu p32 p7)
    let p35 := fun hu => cl431 p34 hu
    let p36 := of_not_ne (fun hu => cl174 p35 hu p33)
    let p37 := fun hu => cl423 hu p36
    let p38 := fun hu => cl438 hu p36
    let p39 := of_not_ne (fun hu => cl98 hu p37 p8)
    let p40 := of_not_ne (fun hu => cl110 p6 p38 hu)
    let p41 := fun hu => cl419 p39 hu
    let p42 := fun hu => cl436 p40 hu
    cl142 p41 p29 p42
  have cl603 : col 35 ≠ 1 → col 25 ≠ 1 → col 16 ≠ 2 → col 8 ≠ 0 → col 21 ≠ 2 → col 27 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl301 a6 hu
    let p1 := fun hu => cl298 a6 hu
    let p2 := fun hu => cl292 a6 hu
    let p3 := of_not_ne (fun hu => cl600 hu a2 a0 a3 a1 a5 a6)
    let p4 := fun hu => cl277 hu p3
    let p5 := fun hu => cl385 p3 hu
    let p6 := of_not_ne (fun hu => cl583 hu a3 p4 p2 a4)
    let p7 := fun hu => cl71 hu p6
    let p8 := of_not_ne (fun hu => cl589 p7 a0 a2 a5 a6 hu a4)
    let p9 := fun hu => cl429 hu p8
    let p10 := of_not_ne (fun hu => cl106 hu p9 p0)
    let p11 := fun hu => cl431 p10 hu
    let p12 := of_not_ne (fun hu => cl174 p11 hu p5)
    let p13 := fun hu => cl423 hu p12
    let p14 := fun hu => cl438 hu p12
    let p15 := of_not_ne (fun hu => cl98 hu p13 p1)
    let p16 := of_not_ne (fun hu => cl110 a5 p14 hu)
    let p17 := fun hu => cl419 p15 hu
    let p18 := fun hu => cl436 p16 hu
    cl142 p17 a0 p18
  have cl604 : col 35 = 1 → col 7 = 0 → col 5 = 0 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl601 hu a1 a2 a3
    let p2 := fun hu => cl597 hu a1 a2 a3
    let p3 := fun hu => cl266 a1 hu
    let p4 := fun hu => cl254 a2 hu
    let p5 := fun hu => cl248 a2 hu
    let p6 := fun hu => cl286 a3 hu
    let p7 := fun hu => cl468 a0 hu
    let p8 := of_not_ne (fun hu => cl596 p1 a0 hu p5 a3)
    let p9 := of_not_ne (fun hu => cl154 p4 p7 hu)
    let p10 := fun hu => cl407 p8 hu
    let p11 := fun hu => cl355 hu p9
    let p12 := of_not_ne (fun hu => cl190 p10 hu p0)
    let p13 := of_not_ne (fun hu => cl58 p3 hu p11)
    let p14 := fun hu => cl444 hu p12
    let p15 := fun hu => cl351 p13 hu
    let p16 := of_not_ne (fun hu => cl567 a1 hu p2 p14)
    let p17 := fun hu => cl262 p16 hu
    let p18 := of_not_ne (fun hu => cl564 p16 p2 hu)
    let p19 := of_not_ne (fun hu => cl118 hu p15 p17)
    let p20 := fun hu => cl324 hu p18
    let p21 := fun hu => cl320 hu p19
    cl42 p21 p20 p6
  have cl605 : col 15 = 1 → col 35 ≠ 1 → col 38 ≠ 0 → col 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl65 a0 hu
    let p1 := fun hu => cl357 a0 hu
    let p2 := of_not_ne (fun hu => cl90 hu p1 a3)
    let p3 := fun hu => cl531 hu a2 p0 p1
    let p4 := fun hu => cl410 p2 hu
    cl142 p4 a1 p3
  have cl606 : col 8 ≠ 0 → col 7 = 0 → col 5 = 0 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl604 hu a1 a2 a3
    let p1 := fun hu => cl254 a2 hu
    let p2 := fun hu => cl295 a3 hu
    let p3 := fun hu => cl605 hu p0 p1 p2
    let p4 := of_not_ne (fun hu => cl593 a1 p3 a2 hu a3)
    let p5 := fun hu => cl237 p4 hu
    let p6 := fun hu => cl601 hu a1 a2 a3
    let p7 := of_not_ne (fun hu => cl86 hu p5 p6)
    let p8 := fun hu => cl374 hu p7
    let p9 := fun hu => cl292 a3 hu
    let p10 := of_not_ne (fun hu => cl70 p8 hu p9)
    let p11 := fun hu => cl378 p10 hu
    let p12 := fun hu => cl251 a2 hu
    let p13 := fun hu => cl248 a2 hu
    let p14 := fun hu => cl310 a3 hu
    let p15 := fun hu => cl289 a3 hu
    let p16 := fun hu => cl602 hu a0 a1 a2 a3
    let p17 := fun hu => cl502 hu p16 p8 p6
    let p18 := of_not_ne (fun hu => cl102 hu p11 p17)
    let p19 := of_not_ne (fun hu => cl603 p0 p11 hu a0 p6 p13 a3)
    let p20 := fun hu => cl425 p18 hu
    let p21 := fun hu => cl202 hu p19
    let p22 := fun hu => cl373 p19 hu
    let p23 := of_not_ne (fun hu => cl150 p20 hu p14)
    let p24 := of_not_ne (fun hu => cl122 p12 hu p22)
    let p25 := fun hu => cl204 hu p23
    let p26 := fun hu => cl345 hu p24
    let p27 := of_not_ne (fun hu => cl2 hu p25 p21)
    let p28 := of_not_ne (fun hu => cl54 hu p26 p15)
    cl197 p27 p28
  have cl607 : col 7 = 0 → col 5 = 0 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl254 a1 hu
    let p2 := fun hu => cl295 a2 hu
    let p3 := fun hu => cl292 a2 hu
    let p4 := fun hu => cl601 hu a0 a1 a2
    let p5 := fun hu => cl604 hu a0 a1 a2
    let p6 := fun hu => cl605 hu p5 p1 p2
    let p7 := of_not_ne (fun hu => cl593 a0 p6 a1 hu a2)
    let p8 := fun hu => cl237 p7 hu
    let p9 := of_not_ne (fun hu => cl86 hu p8 p4)
    let p10 := fun hu => cl374 hu p9
    let p11 := of_not_ne (fun hu => cl70 p10 hu p3)
    let p12 := fun hu => cl378 p11 hu
    let p13 := of_not_ne (fun hu => cl606 hu a0 a1 a2)
    let p14 := fun hu => cl36 p13 hu
    let p15 := fun hu => cl281 p13 hu
    let p16 := fun hu => cl504 hu p12 p14 p10 p4
    cl170 p15 p16 p0
  have cl608 : col 29 = 0 → col 14 ≠ 1 → col 23 ≠ 0 → col 45 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := fun hu => cl446 a0 hu
    let p2 := of_not_ne (fun hu => cl58 p0 a1 hu)
    let p3 := of_not_ne (fun hu => cl182 p1 hu a3)
    let p4 := fun hu => cl349 p2 hu
    let p5 := fun hu => cl417 hu p3
    cl94 a2 p5 p4
  have cl609 : col 4 = 2 → col 21 ≠ 0 → col 28 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl238 a0 hu
    let p2 := fun hu => cl241 a0 hu
    let p3 := of_not_ne (fun hu => cl86 a1 hu p1)
    let p4 := of_not_ne (fun hu => cl114 hu a2 p2)
    let p5 := fun hu => cl408 p3 hu
    let p6 := fun hu => cl443 p4 hu
    cl190 p6 p5 p0
  have cl610 : col 20 = 0 → col 29 ≠ 0 → col 28 ≠ 1 → col 6 ≠ 1 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl395 a0 hu
    let p2 := fun hu => cl401 a0 hu
    let p3 := of_not_ne (fun hu => cl126 p2 hu p0)
    let p4 := fun hu => cl243 hu p3
    let p5 := fun hu => cl456 p3 hu
    let p6 := fun hu => cl609 hu p1 a2
    let p7 := of_not_ne (fun hu => cl18 hu p4 p6)
    let p8 := fun hu => cl233 p7 hu
    let p9 := of_not_ne (fun hu => cl26 p8 a3 hu)
    let p10 := fun hu => cl262 p9 hu
    let p11 := fun hu => cl265 p9 hu
    let p12 := of_not_ne (fun hu => cl118 a1 hu p10)
    let p13 := of_not_ne (fun hu => cl178 hu p5 p11)
    let p14 := fun hu => cl321 hu p12
    let p15 := fun hu => cl323 hu p13
    cl42 p15 p14 a4
  have cl611 : col 4 = 0 → col 29 ≠ 0 → col 6 ≠ 1 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl233 a0 hu
    let p2 := fun hu => cl242 a0 hu
    let p3 := of_not_ne (fun hu => cl26 p1 a2 hu)
    let p4 := of_not_ne (fun hu => cl126 p2 hu p0)
    let p5 := fun hu => cl262 p3 hu
    let p6 := fun hu => cl265 p3 hu
    let p7 := fun hu => cl456 p4 hu
    let p8 := of_not_ne (fun hu => cl118 a1 hu p5)
    let p9 := of_not_ne (fun hu => cl178 hu p7 p6)
    let p10 := fun hu => cl321 hu p8
    let p11 := fun hu => cl323 hu p9
    cl42 p11 p10 a3
  have cl612 : col 25 = 0 → col 25 ≠ 1 → col 21 ≠ 2 → col 35 ≠ 1 → col 30 ≠ 0 → col 27 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl310 a6 hu
    let p1 := fun hu => cl289 a6 hu
    let p2 := fun hu => cl278 hu a0
    let p3 := fun hu => cl425 a0 hu
    let p4 := of_not_ne (fun hu => cl603 a3 a1 hu p2 a2 a5 a6)
    let p5 := of_not_ne (fun hu => cl150 p3 hu p0)
    let p6 := fun hu => cl202 hu p4
    let p7 := fun hu => cl373 p4 hu
    let p8 := fun hu => cl204 hu p5
    let p9 := of_not_ne (fun hu => cl122 a4 hu p7)
    let p10 := of_not_ne (fun hu => cl2 hu p8 p6)
    let p11 := fun hu => cl345 hu p9
    let p12 := fun hu => cl197 p10 hu
    cl54 p12 p11 p1
  have cl613 : col 4 = 2 → col 35 ≠ 1 → col 28 ≠ 1 → col 30 ≠ 0 → col 27 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl292 a5 hu
    let p2 := fun hu => cl238 a0 hu
    let p3 := of_not_ne (fun hu => cl609 a0 hu a2)
    let p4 := fun hu => cl374 hu p3
    let p5 := of_not_ne (fun hu => cl70 p4 hu p1)
    let p6 := fun hu => cl378 p5 hu
    let p7 := fun hu => cl612 hu p6 p2 a1 a3 a4 a5
    let p8 := of_not_ne (fun hu => cl102 p7 p6 hu)
    let p9 := fun hu => cl280 hu p8
    let p10 := of_not_ne (fun hu => cl502 p8 hu p4 p2)
    let p11 := fun hu => cl504 hu p6 p9 p4 p2
    let p12 := fun hu => cl599 hu p10 a3 a5
    let p13 := of_not_ne (fun hu => cl170 hu p11 p0)
    let p14 := of_not_ne (fun hu => cl603 a1 p6 p12 hu p2 a4 a5)
    cl281 p14 p13
  have cl614 : col 21 ≠ 2 → col 21 ≠ 1 → col 35 ≠ 1 → col 30 ≠ 0 → col 27 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl292 a5 hu
    let p2 := of_not_ne (fun hu => cl86 hu a1 a0)
    let p3 := fun hu => cl374 hu p2
    let p4 := of_not_ne (fun hu => cl70 p3 hu p1)
    let p5 := fun hu => cl378 p4 hu
    let p6 := fun hu => cl612 hu p5 a0 a2 a3 a4 a5
    let p7 := of_not_ne (fun hu => cl102 p6 p5 hu)
    let p8 := fun hu => cl280 hu p7
    let p9 := of_not_ne (fun hu => cl502 p7 hu p3 a0)
    let p10 := fun hu => cl504 hu p5 p8 p3 a0
    let p11 := fun hu => cl599 hu p9 a3 a5
    let p12 := of_not_ne (fun hu => cl170 hu p10 p0)
    let p13 := of_not_ne (fun hu => cl603 a2 p5 p11 hu a0 a4 a5)
    cl281 p13 p12
  have cl615 : col 5 = 0 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl316 a2 hu
    let p2 := fun hu => cl301 a2 hu
    let p3 := fun hu => cl298 a2 hu
    let p4 := fun hu => cl295 a2 hu
    let p5 := fun hu => cl286 a2 hu
    let p6 := fun hu => cl245 a0 hu
    let p7 := fun hu => cl248 a0 hu
    let p8 := fun hu => cl251 a0 hu
    let p9 := fun hu => cl254 a0 hu
    let p10 := fun hu => cl607 hu a0 a2
    let p11 := of_not_ne (fun hu => cl30 p10 hu a1)
    let p12 := fun hu => cl258 hu p11
    let p13 := fun hu => cl267 p11 hu
    let p14 := fun hu => cl270 p11 hu
    let p15 := fun hu => cl273 p11 hu
    let p16 := fun hu => cl587 hu p14 p9 p4
    let p17 := fun hu => cl608 hu p13 p6 p1
    let p18 := fun hu => cl610 hu p17 p15 p12 p5
    let p19 := fun hu => cl611 hu p17 p12 p5
    let p20 := fun hu => cl613 hu p16 p15 p8 p7 a2
    let p21 := of_not_ne (fun hu => cl18 p19 hu p20)
    let p22 := fun hu => cl237 p21 hu
    let p23 := of_not_ne (fun hu => cl614 hu p22 p16 p8 p7 a2)
    let p24 := fun hu => cl397 hu p23
    let p25 := of_not_ne (fun hu => cl82 p18 hu p24)
    let p26 := fun hu => cl399 p25 hu
    let p27 := fun hu => cl405 p25 hu
    let p28 := fun hu => cl599 hu p25 p8 a2
    let p29 := of_not_ne (fun hu => cl170 hu p27 p0)
    let p30 := fun hu => cl281 hu p29
    let p31 := fun hu => cl461 hu p29
    let p32 := of_not_ne (fun hu => cl600 hu p28 p16 p30 p26 p7 a2)
    let p33 := fun hu => cl382 p32 hu
    let p34 := fun hu => cl385 p32 hu
    let p35 := of_not_ne (fun hu => cl130 p31 hu p33)
    let p36 := fun hu => cl429 hu p35
    let p37 := of_not_ne (fun hu => cl106 hu p36 p2)
    let p38 := fun hu => cl431 p37 hu
    let p39 := of_not_ne (fun hu => cl174 p38 hu p34)
    let p40 := fun hu => cl423 hu p39
    let p41 := fun hu => cl438 hu p39
    let p42 := of_not_ne (fun hu => cl98 hu p40 p3)
    let p43 := of_not_ne (fun hu => cl110 p7 p41 hu)
    let p44 := fun hu => cl419 p42 hu
    let p45 := fun hu => cl436 p43 hu
    cl142 p44 p16 p45
  have cl616 : col 27 ≠ 0 → col 16 ≠ 2 → col 25 ≠ 1 → col 8 ≠ 0 → col 35 ≠ 1 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl301 a5 hu
    let p2 := fun hu => cl298 a5 hu
    let p3 := of_not_ne (fun hu => cl600 hu a1 a4 a3 a2 a0 a5)
    let p4 := fun hu => cl277 hu p3
    let p5 := fun hu => cl382 p3 hu
    let p6 := fun hu => cl385 p3 hu
    let p7 := of_not_ne (fun hu => cl34 a3 hu p4)
    let p8 := fun hu => cl282 p7 hu
    let p9 := of_not_ne (fun hu => cl170 hu p8 p0)
    let p10 := fun hu => cl461 hu p9
    let p11 := of_not_ne (fun hu => cl130 p10 hu p5)
    let p12 := fun hu => cl429 hu p11
    let p13 := of_not_ne (fun hu => cl106 hu p12 p1)
    let p14 := fun hu => cl431 p13 hu
    let p15 := of_not_ne (fun hu => cl174 p14 hu p6)
    let p16 := fun hu => cl423 hu p15
    let p17 := fun hu => cl438 hu p15
    let p18 := of_not_ne (fun hu => cl98 hu p16 p2)
    let p19 := of_not_ne (fun hu => cl110 a0 p17 hu)
    let p20 := fun hu => cl419 p18 hu
    let p21 := fun hu => cl436 p19 hu
    cl142 p20 a4 p21
  have cl617 : col 4 ≠ 0 → col 44 ≠ 1 → col 6 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl18 a0 hu a3)
    let p1 := fun hu => cl564 hu a0 a1
    let p2 := fun hu => cl234 p0 hu
    cl26 a2 p2 p1
  have cl618 : col 16 ≠ 2 → col 38 ≠ 0 → col 25 ≠ 1 → col 8 ≠ 0 → col 35 ≠ 1 → col 21 = 2 → col 5 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl560 hu
    let p2 := fun hu => cl397 hu a5
    let p3 := fun hu => cl238 hu a5
    let p4 := fun hu => cl316 a7 hu
    let p5 := fun hu => cl310 a7 hu
    let p6 := fun hu => cl307 a7 hu
    let p7 := fun hu => cl286 a7 hu
    let p8 := of_not_ne (fun hu => cl616 hu a0 a2 a3 a4 a7)
    let p9 := fun hu => cl368 hu p8
    let p10 := fun hu => cl434 p8 hu
    let p11 := of_not_ne (fun hu => cl66 p9 hu a0)
    let p12 := of_not_ne (fun hu => cl142 p10 a4 hu)
    let p13 := fun hu => cl201 hu p11
    let p14 := fun hu => cl372 p11 hu
    let p15 := fun hu => cl469 p12 hu
    let p16 := of_not_ne (fun hu => cl154 a1 hu p15)
    let p17 := fun hu => cl255 hu p16
    let p18 := fun hu => cl354 hu p16
    let p19 := of_not_ne (fun hu => cl22 a6 p17 hu)
    let p20 := fun hu => cl247 p19 hu
    let p21 := fun hu => cl253 p19 hu
    let p22 := of_not_ne (fun hu => cl122 hu p14 p21)
    let p23 := fun hu => cl449 p22 hu
    let p24 := of_not_ne (fun hu => cl146 p23 hu p6)
    let p25 := fun hu => cl414 hu p24
    let p26 := of_not_ne (fun hu => cl94 hu p25 p20)
    let p27 := fun hu => cl347 hu p26
    let p28 := fun hu => cl416 p26 hu
    let p29 := of_not_ne (fun hu => cl58 p27 p18 hu)
    let p30 := of_not_ne (fun hu => cl182 p28 hu p4)
    let p31 := fun hu => cl352 p29 hu
    let p32 := fun hu => cl447 hu p30
    let p33 := of_not_ne (fun hu => cl118 hu p32 p31)
    let p34 := fun hu => cl260 hu p33
    let p35 := fun hu => cl320 hu p33
    let p36 := of_not_ne (fun hu => cl42 p35 hu p7)
    let p37 := fun hu => cl324 p36 hu
    let p38 := of_not_ne (fun hu => cl617 hu p37 p34 p3)
    let p39 := fun hu => cl242 p38 hu
    let p40 := of_not_ne (fun hu => cl126 p39 hu p0)
    let p41 := fun hu => cl402 hu p40
    let p42 := of_not_ne (fun hu => cl82 hu p41 p2)
    let p43 := fun hu => cl398 p42 hu
    let p44 := fun hu => cl404 p42 hu
    let p45 := fun hu => cl577 hu p43 p13 p5
    let p46 := of_not_ne (fun hu => cl170 p44 hu p1)
    let p47 := of_not_ne (fun hu => cl34 a3 hu p45)
    cl282 p47 p46
  have cl619 : col 20 = 0 → col 25 ≠ 1 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl398 a0 hu
    let p2 := fun hu => cl404 a0 hu
    let p3 := of_not_ne (fun hu => cl102 p1 a1 hu)
    let p4 := of_not_ne (fun hu => cl170 p2 hu p0)
    let p5 := fun hu => cl280 hu p3
    let p6 := fun hu => cl282 hu p4
    cl34 a2 p6 p5
  have cl620 : col 29 = 0 → col 4 ≠ 0 → col 4 ≠ 2 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl260 hu a0
    let p1 := fun hu => cl320 hu a0
    let p2 := of_not_ne (fun hu => cl617 a1 hu p0 a2)
    let p3 := of_not_ne (fun hu => cl42 p1 hu a3)
    cl324 p3 p2
  have cl621 : col 5 = 1 → col 27 ≠ 2 → col 38 ≠ 0 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl249 a0 hu
    let p1 := fun hu => cl255 a0 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 a1)
    let p3 := of_not_ne (fun hu => cl154 a2 p1 hu)
    let p4 := fun hu => cl434 p2 hu
    let p5 := fun hu => cl469 hu p3
    cl142 p4 a3 p5
  have cl622 : col 38 ≠ 0 → col 25 ≠ 1 → col 8 ≠ 0 → col 35 ≠ 1 → col 21 = 2 → col 5 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl619 hu a1 a2
    let p2 := fun hu => cl397 hu a4
    let p3 := of_not_ne (fun hu => cl82 p1 hu p2)
    let p4 := fun hu => cl402 p3 hu
    let p5 := of_not_ne (fun hu => cl126 hu p4 p0)
    let p6 := fun hu => cl242 hu p5
    let p7 := fun hu => cl238 hu a4
    let p8 := fun hu => cl286 a6 hu
    let p9 := fun hu => cl620 hu p6 p7 p8
    let p10 := fun hu => cl316 a6 hu
    let p11 := fun hu => cl307 a6 hu
    let p12 := of_not_ne (fun hu => cl618 hu a0 a1 a2 a3 a4 a5 a6)
    let p13 := fun hu => cl370 p12 hu
    let p14 := of_not_ne (fun hu => cl599 p12 p3 hu a6)
    let p15 := fun hu => cl449 p14 hu
    let p16 := of_not_ne (fun hu => cl146 p15 hu p11)
    let p17 := fun hu => cl414 hu p16
    let p18 := fun hu => cl621 hu p13 a0 a3
    let p19 := of_not_ne (fun hu => cl22 a5 p18 hu)
    let p20 := fun hu => cl247 p19 hu
    let p21 := fun hu => cl256 p19 hu
    let p22 := of_not_ne (fun hu => cl94 hu p17 p20)
    let p23 := of_not_ne (fun hu => cl154 a0 hu p21)
    let p24 := fun hu => cl347 hu p22
    let p25 := fun hu => cl416 p22 hu
    let p26 := fun hu => cl354 hu p23
    let p27 := of_not_ne (fun hu => cl58 p24 p26 hu)
    let p28 := of_not_ne (fun hu => cl182 p25 hu p10)
    let p29 := fun hu => cl352 p27 hu
    let p30 := fun hu => cl447 hu p28
    cl118 p9 p30 p29
  have cl623 : col 29 = 2 → col 14 ≠ 0 → col 28 ≠ 1 → col 4 ≠ 0 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl262 hu a0
    let p1 := fun hu => cl352 hu a0
    let p2 := fun hu => cl567 hu p0 a3 a2
    let p3 := of_not_ne (fun hu => cl58 a1 hu p1)
    let p4 := of_not_ne (fun hu => cl30 p2 hu a4)
    cl267 p4 p3
  have cl624 : col 25 ≠ 1 → col 8 ≠ 0 → col 35 ≠ 1 → col 21 = 2 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl397 hu a3
    let p2 := fun hu => cl238 hu a3
    let p3 := fun hu => cl615 hu a4 a5
    let p4 := fun hu => cl316 a5 hu
    let p5 := fun hu => cl307 a5 hu
    let p6 := fun hu => cl286 a5 hu
    let p7 := fun hu => cl619 hu a0 a1
    let p8 := of_not_ne (fun hu => cl82 p7 hu p1)
    let p9 := fun hu => cl402 p8 hu
    let p10 := of_not_ne (fun hu => cl126 hu p9 p0)
    let p11 := fun hu => cl242 hu p10
    let p12 := of_not_ne (fun hu => cl18 p11 hu p2)
    let p13 := fun hu => cl240 p12 hu
    let p14 := fun hu => cl620 hu p11 p2 p6
    let p15 := of_not_ne (fun hu => cl622 hu a0 a1 a2 a3 p3 a5)
    let p16 := fun hu => cl353 hu p15
    let p17 := fun hu => cl623 hu p16 p13 p11 a4
    let p18 := of_not_ne (fun hu => cl118 p14 hu p17)
    let p19 := fun hu => cl351 hu p18
    let p20 := fun hu => cl447 p18 hu
    let p21 := of_not_ne (fun hu => cl58 p16 p19 hu)
    let p22 := of_not_ne (fun hu => cl182 hu p20 p4)
    let p23 := fun hu => cl349 p21 hu
    let p24 := fun hu => cl416 hu p22
    let p25 := of_not_ne (fun hu => cl94 p24 hu p23)
    let p26 := fun hu => cl246 hu p25
    let p27 := fun hu => cl414 p25 hu
    let p28 := of_not_ne (fun hu => cl22 p3 p26 hu)
    let p29 := of_not_ne (fun hu => cl146 hu p27 p5)
    let p30 := fun hu => cl253 p28 hu
    let p31 := fun hu => cl449 hu p29
    let p32 := of_not_ne (fun hu => cl122 p31 hu p30)
    let p33 := fun hu => cl599 hu p8 p31 a5
    let p34 := fun hu => cl372 hu p32
    let p35 := of_not_ne (fun hu => cl616 hu p33 a0 a1 a2 a5)
    let p36 := of_not_ne (fun hu => cl66 hu p34 p33)
    cl368 p36 p35
  have cl625 : col 5 = 2 → col 23 ≠ 1 → col 30 ≠ 0 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl247 a0 hu
    let p1 := fun hu => cl253 a0 hu
    let p2 := of_not_ne (fun hu => cl94 hu a1 p0)
    let p3 := of_not_ne (fun hu => cl122 a2 hu p1)
    let p4 := fun hu => cl413 p2 hu
    let p5 := fun hu => cl450 p3 hu
    cl146 p4 p5 a3
  have cl626 : col 5 = 1 → col 27 ≠ 2 → col 30 ≠ 0 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl249 a0 hu
    let p1 := fun hu => cl252 a0 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 a1)
    let p3 := of_not_ne (fun hu => cl122 a2 p1 hu)
    let p4 := fun hu => cl368 hu p2
    let p5 := fun hu => cl373 hu p3
    cl66 p4 a3 p5
  have cl627 : col 38 = 0 → col 4 = 0 → col 30 ≠ 0 → col 16 ≠ 1 → col 35 ≠ 1 → col 5 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl316 a6 hu
    let p1 := fun hu => cl307 a6 hu
    let p2 := fun hu => cl286 a6 hu
    let p3 := fun hu => cl353 hu a0
    let p4 := fun hu => cl467 hu a0
    let p5 := of_not_ne (fun hu => cl142 p4 a4 hu)
    let p6 := fun hu => cl436 hu p5
    let p7 := fun hu => cl626 hu p6 a2 a3
    let p8 := of_not_ne (fun hu => cl22 a5 p7 hu)
    let p9 := of_not_ne (fun hu => cl625 p8 hu a2 p1)
    let p10 := fun hu => cl95 hu p9
    let p11 := fun hu => cl348 hu p9
    let p12 := fun hu => cl608 hu p11 p10 p0
    let p13 := of_not_ne (fun hu => cl58 p3 p11 hu)
    let p14 := of_not_ne (fun hu => cl611 a1 p12 hu p2)
    let p15 := fun hu => cl352 p13 hu
    let p16 := fun hu => cl261 p14 hu
    cl118 p12 p16 p15
  have cl628 : col 23 = 1 → col 4 = 0 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl316 a3 hu
    let p1 := fun hu => cl286 a3 hu
    let p2 := fun hu => cl95 hu a0
    let p3 := fun hu => cl348 hu a0
    let p4 := fun hu => cl608 hu p3 p2 p0
    let p5 := of_not_ne (fun hu => cl611 a1 p4 hu p1)
    let p6 := fun hu => cl258 p5 hu
    let p7 := fun hu => cl261 p5 hu
    let p8 := of_not_ne (fun hu => cl30 hu p6 a2)
    let p9 := of_not_ne (fun hu => cl118 p4 p7 hu)
    let p10 := fun hu => cl266 p8 hu
    let p11 := fun hu => cl352 hu p9
    cl58 p10 p3 p11
  have cl629 : col 8 ≠ 0 → col 35 ≠ 1 → col 21 = 2 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl397 hu a2
    let p2 := fun hu => cl238 hu a2
    let p3 := fun hu => cl615 hu a3 a4
    let p4 := fun hu => cl310 a4 hu
    let p5 := fun hu => cl307 a4 hu
    let p6 := fun hu => cl295 a4 hu
    let p7 := fun hu => cl289 a4 hu
    let p8 := fun hu => cl286 a4 hu
    let p9 := of_not_ne (fun hu => cl624 hu a0 a1 a2 a3 a4)
    let p10 := fun hu => cl103 hu p9
    let p11 := fun hu => cl279 hu p9
    let p12 := fun hu => cl399 hu p9
    let p13 := of_not_ne (fun hu => cl34 a0 p11 hu)
    let p14 := of_not_ne (fun hu => cl82 hu p12 p1)
    let p15 := of_not_ne (fun hu => cl577 p13 p10 hu p4)
    let p16 := fun hu => cl401 p14 hu
    let p17 := fun hu => cl198 p15 hu
    let p18 := fun hu => cl201 p15 hu
    let p19 := of_not_ne (fun hu => cl126 p16 hu p0)
    let p20 := of_not_ne (fun hu => cl54 hu p17 p7)
    let p21 := fun hu => cl243 hu p19
    let p22 := fun hu => cl344 p20 hu
    let p23 := of_not_ne (fun hu => cl18 hu p21 p2)
    let p24 := fun hu => cl627 hu p23 p22 p18 a1 p3 a4
    let p25 := fun hu => cl605 hu a1 p24 p6
    let p26 := fun hu => cl628 hu p23 a3 a4
    let p27 := fun hu => cl625 hu p26 p22 p5
    let p28 := of_not_ne (fun hu => cl22 p3 hu p27)
    let p29 := fun hu => cl255 p28 hu
    let p30 := of_not_ne (fun hu => cl154 p24 p29 hu)
    let p31 := fun hu => cl355 hu p30
    let p32 := fun hu => cl361 hu p30
    let p33 := of_not_ne (fun hu => cl62 hu p25 p32)
    let p34 := fun hu => cl269 hu p33
    let p35 := of_not_ne (fun hu => cl30 p34 hu a3)
    let p36 := fun hu => cl258 hu p35
    let p37 := fun hu => cl267 p35 hu
    let p38 := of_not_ne (fun hu => cl611 p23 hu p36 p8)
    let p39 := of_not_ne (fun hu => cl58 hu p37 p31)
    cl350 p39 p38
  have cl630 : col 38 ≠ 0 → col 38 ≠ 1 → col 4 = 0 → col 35 ≠ 1 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl295 a5 hu
    let p1 := fun hu => cl286 a5 hu
    let p2 := fun hu => cl605 hu a3 a0 p0
    let p3 := of_not_ne (fun hu => cl154 a0 a1 hu)
    let p4 := fun hu => cl355 hu p3
    let p5 := fun hu => cl361 hu p3
    let p6 := of_not_ne (fun hu => cl62 hu p2 p5)
    let p7 := fun hu => cl269 hu p6
    let p8 := of_not_ne (fun hu => cl30 p7 hu a4)
    let p9 := fun hu => cl258 hu p8
    let p10 := fun hu => cl267 p8 hu
    let p11 := of_not_ne (fun hu => cl611 a2 hu p9 p1)
    let p12 := of_not_ne (fun hu => cl58 hu p10 p4)
    cl350 p12 p11
  have cl631 : col 5 = 1 → col 4 = 0 → col 32 ≠ 1 → col 18 ≠ 0 → col 0 ≠ 0 → col 35 ≠ 1 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl615 hu a6 a7
    let p1 := fun hu => cl301 a7 hu
    let p2 := fun hu => cl289 a7 hu
    let p3 := fun hu => cl249 a0 hu
    let p4 := fun hu => cl255 a0 hu
    let p5 := of_not_ne (fun hu => cl630 hu p4 a1 a5 a6 a7)
    let p6 := fun hu => cl467 hu p5
    let p7 := of_not_ne (fun hu => cl142 p6 a5 hu)
    let p8 := fun hu => cl436 hu p7
    let p9 := of_not_ne (fun hu => cl110 hu p3 p8)
    let p10 := of_not_ne (fun hu => cl579 p9 hu a3 p1 a2)
    let p11 := fun hu => cl69 hu p10
    let p12 := fun hu => cl202 hu p10
    let p13 := of_not_ne (fun hu => cl627 p5 a1 hu p11 a5 p0 a7)
    let p14 := of_not_ne (fun hu => cl2 a4 hu p12)
    let p15 := fun hu => cl344 hu p13
    let p16 := fun hu => cl198 p14 hu
    cl54 p15 p16 p2
  have cl632 : col 35 ≠ 1 → col 21 = 2 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl491 hu
    let p2 := fun hu => cl397 hu a1
    let p3 := fun hu => cl238 hu a1
    let p4 := fun hu => cl615 hu a2 a3
    let p5 := fun hu => cl307 a3 hu
    let p6 := fun hu => cl301 a3 hu
    let p7 := fun hu => cl289 a3 hu
    let p8 := of_not_ne (fun hu => cl629 hu a0 a1 a2 a3)
    let p9 := fun hu => cl194 hu p8
    let p10 := fun hu => cl275 p8 hu
    let p11 := fun hu => cl281 p8 hu
    let p12 := of_not_ne (fun hu => cl170 p11 hu p0)
    let p13 := fun hu => cl405 hu p12
    let p14 := fun hu => cl462 hu p12
    let p15 := of_not_ne (fun hu => cl82 hu p13 p2)
    let p16 := fun hu => cl401 p15 hu
    let p17 := of_not_ne (fun hu => cl126 p16 hu p1)
    let p18 := fun hu => cl243 hu p17
    let p19 := of_not_ne (fun hu => cl18 hu p18 p3)
    let p20 := fun hu => cl628 hu p19 a2 a3
    let p21 := fun hu => cl631 hu p19 p14 p10 p9 a0 a2 a3
    let p22 := of_not_ne (fun hu => cl22 p4 p21 hu)
    let p23 := fun hu => cl250 p22 hu
    let p24 := of_not_ne (fun hu => cl625 p22 p20 hu p5)
    let p25 := fun hu => cl344 hu p24
    let p26 := fun hu => cl371 hu p24
    let p27 := of_not_ne (fun hu => cl54 p25 hu p7)
    let p28 := of_not_ne (fun hu => cl581 hu p10 p26 p23 p6 p14)
    let p29 := fun hu => cl198 hu p27
    let p30 := fun hu => cl202 hu p28
    cl2 p9 p29 p30
  have cl633 : col 5 = 2 → col 32 ≠ 1 → col 8 ≠ 1 → col 25 ≠ 0 → col 23 ≠ 1 → col 27 ≠ 1 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl310 a6 hu
    let p1 := fun hu => cl307 a6 hu
    let p2 := fun hu => cl301 a6 hu
    let p3 := fun hu => cl289 a6 hu
    let p4 := fun hu => cl250 a0 hu
    let p5 := of_not_ne (fun hu => cl625 a0 a4 hu p1)
    let p6 := of_not_ne (fun hu => cl110 hu a5 p4)
    let p7 := fun hu => cl344 hu p5
    let p8 := of_not_ne (fun hu => cl54 p7 hu p3)
    let p9 := fun hu => cl198 hu p8
    let p10 := fun hu => cl577 hu a3 p9 p0
    let p11 := of_not_ne (fun hu => cl34 hu a2 p10)
    let p12 := fun hu => cl194 hu p11
    let p13 := fun hu => cl275 p11 hu
    let p14 := of_not_ne (fun hu => cl2 p12 p9 hu)
    let p15 := of_not_ne (fun hu => cl579 p6 hu p13 p2 a1)
    cl202 p14 p15
  have cl634 : col 30 = 0 → col 20 = 0 → col 43 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl404 a1 hu
    let p2 := of_not_ne (fun hu => cl170 p1 hu p0)
    let p3 := fun hu => cl462 hu p2
    let p4 := fun hu => cl282 hu p2
    let p5 := fun hu => cl398 a1 hu
    let p6 := fun hu => cl310 a3 hu
    let p7 := fun hu => cl301 a3 hu
    let p8 := fun hu => cl289 a3 hu
    let p9 := fun hu => cl344 hu a0
    let p10 := fun hu => cl371 hu a0
    let p11 := of_not_ne (fun hu => cl54 p9 hu p8)
    let p12 := fun hu => cl198 hu p11
    let p13 := fun hu => cl577 hu p5 p12 p6
    let p14 := of_not_ne (fun hu => cl34 hu p4 p13)
    let p15 := fun hu => cl194 hu p14
    let p16 := fun hu => cl275 p14 hu
    let p17 := of_not_ne (fun hu => cl2 p15 p12 hu)
    let p18 := fun hu => cl202 p17 hu
    let p19 := of_not_ne (fun hu => cl581 p18 p16 p10 hu p7 p3)
    let p20 := of_not_ne (fun hu => cl66 p10 hu p18)
    let p21 := fun hu => cl439 p19 hu
    let p22 := fun hu => cl366 p20 hu
    let p23 := of_not_ne (fun hu => cl174 a2 hu p21)
    let p24 := of_not_ne (fun hu => cl74 p16 p22 hu)
    let p25 := fun hu => cl432 hu p23
    let p26 := fun hu => cl382 p24 hu
    let p27 := of_not_ne (fun hu => cl106 hu p25 p7)
    let p28 := of_not_ne (fun hu => cl130 hu p3 p26)
    cl428 p27 p28
  have cl635 : col 18 ≠ 0 → col 16 ≠ 2 → col 32 ≠ 1 → col 43 ≠ 0 → col 27 ≠ 1 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl579 hu a1 a0 a5 a2
    let p1 := of_not_ne (fun hu => cl110 p0 a4 hu)
    let p2 := fun hu => cl439 p1 hu
    let p3 := of_not_ne (fun hu => cl174 a3 hu p2)
    let p4 := fun hu => cl384 hu p3
    let p5 := fun hu => cl432 hu p3
    let p6 := of_not_ne (fun hu => cl74 a0 p4 hu)
    let p7 := of_not_ne (fun hu => cl106 hu p5 a5)
    let p8 := fun hu => cl382 p6 hu
    let p9 := fun hu => cl428 p7 hu
    cl130 p9 a2 p8
  have cl636 : col 4 = 0 → col 21 = 2 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl560 hu
    let p2 := of_not_ne (fun hu => cl632 hu a1 a2 a3)
    let p3 := fun hu => cl420 hu p2
    let p4 := fun hu => cl298 a3 hu
    let p5 := of_not_ne (fun hu => cl98 hu p3 p4)
    let p6 := fun hu => cl422 p5 hu
    let p7 := fun hu => cl435 hu p2
    let p8 := fun hu => cl397 hu a1
    let p9 := fun hu => cl615 hu a2 a3
    let p10 := fun hu => cl310 a3 hu
    let p11 := fun hu => cl301 a3 hu
    let p12 := fun hu => cl242 a0 hu
    let p13 := fun hu => cl628 hu a0 a2 a3
    let p14 := of_not_ne (fun hu => cl126 p12 hu p0)
    let p15 := fun hu => cl402 hu p14
    let p16 := of_not_ne (fun hu => cl82 hu p15 p8)
    let p17 := fun hu => cl398 p16 hu
    let p18 := fun hu => cl404 p16 hu
    let p19 := of_not_ne (fun hu => cl170 p18 hu p1)
    let p20 := fun hu => cl282 hu p19
    let p21 := fun hu => cl462 hu p19
    let p22 := fun hu => cl633 hu p21 p20 p17 p13 p7 a3
    let p23 := of_not_ne (fun hu => cl22 p9 hu p22)
    let p24 := fun hu => cl252 p23 hu
    let p25 := fun hu => cl634 hu p16 p6 a3
    let p26 := of_not_ne (fun hu => cl122 p25 p24 hu)
    let p27 := fun hu => cl373 hu p26
    let p28 := of_not_ne (fun hu => cl635 hu p27 p21 p6 p7 p11)
    let p29 := fun hu => cl275 hu p28
    let p30 := fun hu => cl365 hu p28
    let p31 := of_not_ne (fun hu => cl34 p29 p20 hu)
    let p32 := of_not_ne (fun hu => cl66 p30 hu p27)
    let p33 := of_not_ne (fun hu => cl577 p31 p17 hu p10)
    cl201 p33 p32
  have cl637 : col 14 ≠ 0 → col 23 ≠ 1 → col 28 ≠ 1 → col 29 ≠ 0 → col 4 ≠ 0 → col 7 ≠ 2 → col 45 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl623 hu a0 a2 a4 a5
    let p1 := of_not_ne (fun hu => cl118 a3 hu p0)
    let p2 := fun hu => cl351 hu p1
    let p3 := fun hu => cl447 p1 hu
    let p4 := of_not_ne (fun hu => cl58 a0 p2 hu)
    let p5 := of_not_ne (fun hu => cl182 hu p3 a6)
    let p6 := fun hu => cl349 p4 hu
    let p7 := fun hu => cl416 hu p5
    cl94 p7 a1 p6
  have cl638 : col 14 = 0 → col 35 = 1 → col 7 ≠ 2 → col 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl266 hu a0
    let p1 := fun hu => cl353 a0 hu
    let p2 := of_not_ne (fun hu => cl30 p0 hu a2)
    let p3 := of_not_ne (fun hu => cl587 a1 hu p1 a3)
    cl270 p2 p3
  have cl639 : col 21 = 2 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl615 hu a1 a2
    let p1 := fun hu => cl316 a2 hu
    let p2 := fun hu => cl307 a2 hu
    let p3 := fun hu => cl295 a2 hu
    let p4 := fun hu => cl286 a2 hu
    let p5 := fun hu => cl238 hu a0
    let p6 := fun hu => cl397 hu a0
    let p7 := of_not_ne (fun hu => cl632 hu a0 a1 a2)
    let p8 := fun hu => cl435 hu p7
    let p9 := fun hu => cl636 hu a0 a1 a2
    let p10 := of_not_ne (fun hu => cl18 p9 hu p5)
    let p11 := fun hu => cl620 hu p9 p5 p4
    let p12 := fun hu => cl234 p10 hu
    let p13 := fun hu => cl240 p10 hu
    let p14 := fun hu => cl610 hu p11 p13 p12 p4
    let p15 := of_not_ne (fun hu => cl82 p14 hu p6)
    let p16 := fun hu => cl638 hu p7 a1 p3
    let p17 := of_not_ne (fun hu => cl637 p16 hu p13 p11 p9 a1 p1)
    let p18 := fun hu => cl246 hu p17
    let p19 := fun hu => cl414 p17 hu
    let p20 := of_not_ne (fun hu => cl22 p0 p18 hu)
    let p21 := of_not_ne (fun hu => cl146 hu p19 p2)
    let p22 := fun hu => cl250 p20 hu
    let p23 := fun hu => cl253 p20 hu
    let p24 := fun hu => cl449 hu p21
    let p25 := of_not_ne (fun hu => cl110 hu p8 p22)
    let p26 := of_not_ne (fun hu => cl122 p24 hu p23)
    let p27 := fun hu => cl368 hu p25
    let p28 := fun hu => cl372 hu p26
    let p29 := of_not_ne (fun hu => cl66 p27 p28 hu)
    cl599 p29 p15 p24 a2
  have cl640 : col 21 ≠ 0 → col 28 ≠ 1 → col 4 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl609 hu a0 a1
    let p1 := of_not_ne (fun hu => cl86 a0 hu a3)
    let p2 := of_not_ne (fun hu => cl18 a2 hu p0)
    cl237 p2 p1
  have cl641 : col 17 ≠ 0 → col 0 ≠ 0 → col 16 ≠ 1 → col 27 ≠ 2 → col 21 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl310 a5 hu
    let p2 := fun hu => cl292 a5 hu
    let p3 := of_not_ne (fun hu => cl70 a0 hu p2)
    let p4 := fun hu => cl378 p3 hu
    let p5 := fun hu => cl573 hu a1 p4 p1
    let p6 := fun hu => cl572 hu a1 p4 a0 p1 a4
    let p7 := of_not_ne (fun hu => cl170 hu p6 p0)
    let p8 := fun hu => cl281 hu p7
    let p9 := of_not_ne (fun hu => cl34 p8 hu p5)
    let p10 := fun hu => cl195 hu p9
    let p11 := of_not_ne (fun hu => cl2 a1 p10 hu)
    let p12 := fun hu => cl202 p11 hu
    let p13 := of_not_ne (fun hu => cl66 hu a2 p12)
    let p14 := fun hu => cl368 p13 hu
    let p15 := of_not_ne (fun hu => cl616 p14 p12 p4 p8 hu a5)
    let p16 := of_not_ne (fun hu => cl110 p14 hu a3)
    cl435 p16 p15
  have cl642 : col 23 = 1 → col 4 ≠ 0 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl639 hu a2 a3
    let p1 := fun hu => cl615 hu a2 a3
    let p2 := fun hu => cl316 a3 hu
    let p3 := fun hu => cl307 a3 hu
    let p4 := fun hu => cl289 a3 hu
    let p5 := fun hu => cl95 hu a0
    let p6 := fun hu => cl246 hu a0
    let p7 := fun hu => cl348 hu a0
    let p8 := fun hu => cl414 a0 hu
    let p9 := fun hu => cl608 hu p7 p5 p2
    let p10 := of_not_ne (fun hu => cl22 p1 p6 hu)
    let p11 := of_not_ne (fun hu => cl146 hu p8 p3)
    let p12 := fun hu => cl250 p10 hu
    let p13 := fun hu => cl253 p10 hu
    let p14 := fun hu => cl449 hu p11
    let p15 := of_not_ne (fun hu => cl122 p14 hu p13)
    let p16 := fun hu => cl345 hu p15
    let p17 := fun hu => cl372 hu p15
    let p18 := of_not_ne (fun hu => cl54 hu p16 p4)
    let p19 := fun hu => cl197 hu p18
    let p20 := of_not_ne (fun hu => cl641 hu p19 p17 p12 p0 a3)
    let p21 := fun hu => cl374 p20 hu
    let p22 := of_not_ne (fun hu => cl640 p21 hu a1 p0)
    let p23 := fun hu => cl117 p22 hu
    let p24 := fun hu => cl273 hu p22
    let p25 := of_not_ne (fun hu => cl30 hu p24 a2)
    let p26 := fun hu => cl529 hu p24 a1 p23
    let p27 := fun hu => cl257 hu p25
    let p28 := of_not_ne (fun hu => cl26 p27 hu p26)
    let p29 := fun hu => cl266 p25 hu
    let p30 := fun hu => cl261 p28 hu
    let p31 := of_not_ne (fun hu => cl58 p29 p7 hu)
    let p32 := of_not_ne (fun hu => cl118 p9 p30 hu)
    cl352 p31 p32
  have cl643 : col 30 = 0 → col 16 ≠ 1 → col 17 ≠ 1 → col 21 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl292 a4 hu
    let p1 := of_not_ne (fun hu => cl70 hu a2 p0)
    let p2 := fun hu => cl377 p1 hu
    let p3 := fun hu => cl310 a4 hu
    let p4 := fun hu => cl289 a4 hu
    let p5 := fun hu => cl344 hu a0
    let p6 := fun hu => cl371 hu a0
    let p7 := of_not_ne (fun hu => cl54 p5 hu p4)
    let p8 := of_not_ne (fun hu => cl66 p6 a1 hu)
    let p9 := fun hu => cl198 hu p7
    let p10 := fun hu => cl202 hu p8
    let p11 := fun hu => cl577 hu p2 p9 p3
    let p12 := of_not_ne (fun hu => cl2 hu p9 p10)
    let p13 := of_not_ne (fun hu => cl583 a2 hu p11 p0 a3)
    cl194 p12 p13
  have cl644 : col 16 ≠ 1 → col 15 ≠ 0 → col 21 ≠ 0 → col 23 ≠ 1 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl639 hu a4 a5
    let p1 := of_not_ne (fun hu => cl86 a2 hu p0)
    let p2 := fun hu => cl375 hu p1
    let p3 := fun hu => cl615 hu a4 a5
    let p4 := fun hu => cl307 a5 hu
    let p5 := fun hu => cl295 a5 hu
    let p6 := fun hu => cl643 hu a0 p2 p0 a5
    let p7 := fun hu => cl625 hu a3 p6 p4
    let p8 := of_not_ne (fun hu => cl22 p3 hu p7)
    let p9 := fun hu => cl255 p8 hu
    let p10 := of_not_ne (fun hu => cl626 p8 hu p6 a0)
    let p11 := fun hu => cl112 hu p10
    let p12 := fun hu => cl436 p10 hu
    let p13 := fun hu => cl596 p0 hu a2 p11 a5
    let p14 := of_not_ne (fun hu => cl142 hu p13 p12)
    let p15 := fun hu => cl467 p14 hu
    let p16 := fun hu => cl605 hu p13 p15 p5
    let p17 := of_not_ne (fun hu => cl154 p15 p9 hu)
    let p18 := of_not_ne (fun hu => cl62 a1 p16 hu)
    cl361 p18 p17
  have cl645 : col 21 ≠ 0 → col 4 ≠ 0 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl642 hu a1 a2 a3
    let p2 := fun hu => cl639 hu a2 a3
    let p3 := fun hu => cl615 hu a2 a3
    let p4 := fun hu => cl310 a3 hu
    let p5 := fun hu => cl301 a3 hu
    let p6 := fun hu => cl295 a3 hu
    let p7 := fun hu => cl292 a3 hu
    let p8 := of_not_ne (fun hu => cl86 a0 hu p2)
    let p9 := of_not_ne (fun hu => cl640 a0 hu a1 p2)
    let p10 := fun hu => cl375 hu p8
    let p11 := fun hu => cl273 hu p9
    let p12 := of_not_ne (fun hu => cl70 hu p10 p7)
    let p13 := of_not_ne (fun hu => cl30 hu p11 a2)
    let p14 := fun hu => cl377 p12 hu
    let p15 := fun hu => cl269 p13 hu
    let p16 := of_not_ne (fun hu => cl644 hu p15 a0 p1 a2 a3)
    let p17 := fun hu => cl67 hu p16
    let p18 := fun hu => cl69 p16 hu
    let p19 := fun hu => cl201 hu p16
    let p20 := fun hu => cl369 p16 hu
    let p21 := fun hu => cl577 hu p14 p19 p4
    let p22 := of_not_ne (fun hu => cl583 p10 hu p21 p7 p2)
    let p23 := fun hu => cl511 hu p14 p21 p10 p2
    let p24 := fun hu => cl35 p22 hu
    let p25 := fun hu => cl275 p22 hu
    let p26 := of_not_ne (fun hu => cl170 p23 hu p0)
    let p27 := fun hu => cl462 hu p26
    let p28 := fun hu => cl579 hu p18 p25 p5 p27
    let p29 := of_not_ne (fun hu => cl581 p18 p25 p17 hu p5 p27)
    let p30 := fun hu => cl633 hu p27 p24 p14 p1 p20 a3
    let p31 := fun hu => cl596 p2 hu a0 p28 a3
    let p32 := fun hu => cl436 p29 hu
    let p33 := of_not_ne (fun hu => cl22 p3 hu p30)
    let p34 := of_not_ne (fun hu => cl142 hu p31 p32)
    let p35 := fun hu => cl255 p33 hu
    let p36 := fun hu => cl467 p34 hu
    let p37 := fun hu => cl605 hu p31 p36 p6
    let p38 := of_not_ne (fun hu => cl154 p36 p35 hu)
    let p39 := of_not_ne (fun hu => cl62 p15 p37 hu)
    cl361 p39 p38
  have cl646 : col 7 = 0 → col 4 ≠ 0 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl562 hu
    let p1 := of_not_ne (fun hu => cl645 hu a1 a2 a3)
    let p2 := fun hu => cl407 p1 hu
    let p3 := of_not_ne (fun hu => cl190 p2 hu p0)
    let p4 := fun hu => cl444 hu p3
    let p5 := fun hu => cl642 hu a1 a2 a3
    let p6 := fun hu => cl316 a3 hu
    let p7 := fun hu => cl286 a3 hu
    let p8 := fun hu => cl266 a0 hu
    let p9 := of_not_ne (fun hu => cl567 a0 hu a1 p4)
    let p10 := of_not_ne (fun hu => cl637 p8 p5 p4 hu a1 a2 p6)
    let p11 := fun hu => cl235 hu p9
    cl620 p10 a1 p11 p7
  have cl647 : col 29 = 0 → col 6 ≠ 1 → col 4 ≠ 0 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl260 hu a0
    let p1 := of_not_ne (fun hu => cl620 a0 a2 hu a3)
    let p2 := of_not_ne (fun hu => cl26 p0 a1 hu)
    cl235 p1 p2
  have cl648 : col 27 ≠ 0 → col 16 ≠ 2 → col 35 ≠ 1 → col 38 ≠ 0 → col 7 = 1 → col 25 ≠ 1 → col 4 ≠ 0 → col 21 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl560 hu
    let p1 := of_not_ne (fun hu => cl590 a4 a1 a3 a0 a6 a8 hu a7)
    let p2 := of_not_ne (fun hu => cl616 a0 a1 a5 hu a2 a8)
    let p3 := fun hu => cl462 p1 hu
    let p4 := fun hu => cl281 p2 hu
    cl170 p4 p3 p0
  have cl649 : col 4 ≠ 0 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl639 hu a1 a2
    let p2 := fun hu => cl615 hu a1 a2
    let p3 := fun hu => cl316 a2 hu
    let p4 := fun hu => cl295 a2 hu
    let p5 := fun hu => cl292 a2 hu
    let p6 := fun hu => cl286 a2 hu
    let p7 := fun hu => cl642 hu a0 a1 a2
    let p8 := of_not_ne (fun hu => cl645 hu a0 a1 a2)
    let p9 := fun hu => cl374 hu p8
    let p10 := fun hu => cl407 p8 hu
    let p11 := of_not_ne (fun hu => cl70 p9 hu p5)
    let p12 := of_not_ne (fun hu => cl190 p10 hu p0)
    let p13 := fun hu => cl378 p11 hu
    let p14 := fun hu => cl444 hu p12
    let p15 := fun hu => cl646 hu a0 a1 a2
    let p16 := of_not_ne (fun hu => cl30 p15 hu a1)
    let p17 := fun hu => cl258 hu p16
    let p18 := fun hu => cl647 hu p17 a0 p6
    let p19 := of_not_ne (fun hu => cl637 hu p7 p14 p18 a0 a1 p3)
    let p20 := fun hu => cl347 p19 hu
    let p21 := fun hu => cl353 p19 hu
    let p22 := fun hu => cl638 p19 hu a1 p4
    let p23 := of_not_ne (fun hu => cl94 p20 p7 hu)
    let p24 := fun hu => cl247 hu p23
    let p25 := of_not_ne (fun hu => cl22 p2 hu p24)
    let p26 := of_not_ne (fun hu => cl621 p25 hu p21 p22)
    let p27 := fun hu => cl112 hu p26
    let p28 := fun hu => cl370 hu p26
    cl648 p27 p28 p22 p21 p16 p13 a0 p1 a2
  have cl650 : col 27 = 2 → col 38 ≠ 2 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl649 hu a2 a3)
    let p1 := fun hu => cl236 p0 hu
    let p2 := fun hu => cl639 hu a2 a3
    let p3 := fun hu => cl615 hu a2 a3
    let p4 := fun hu => cl112 hu a0
    let p5 := fun hu => cl250 hu a0
    let p6 := fun hu => cl436 a0 hu
    let p7 := fun hu => cl596 p2 hu p1 p4 a3
    let p8 := of_not_ne (fun hu => cl22 p3 hu p5)
    let p9 := of_not_ne (fun hu => cl142 hu p7 p6)
    let p10 := fun hu => cl255 p8 hu
    let p11 := fun hu => cl467 p9 hu
    cl154 p11 p10 a1
  have cl651 : col 27 = 1 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl649 hu a1 a2)
    let p1 := fun hu => cl236 p0 hu
    let p2 := fun hu => cl639 hu a1 a2
    let p3 := of_not_ne (fun hu => cl86 p1 hu p2)
    let p4 := fun hu => cl375 hu p3
    let p5 := fun hu => cl628 hu p0 a1 a2
    let p6 := fun hu => cl615 hu a1 a2
    let p7 := fun hu => cl307 a2 hu
    let p8 := fun hu => cl249 hu a0
    let p9 := fun hu => cl369 hu a0
    let p10 := of_not_ne (fun hu => cl22 p6 p8 hu)
    let p11 := fun hu => cl643 hu p9 p4 p2 a2
    cl625 p10 p5 p11 p7
  have cl652 : col 5 = 2 → col 43 ≠ 0 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl651 hu a2 a3
    let p2 := of_not_ne (fun hu => cl649 hu a2 a3)
    let p3 := fun hu => cl236 p2 hu
    let p4 := fun hu => cl639 hu a2 a3
    let p5 := of_not_ne (fun hu => cl86 p3 hu p4)
    let p6 := fun hu => cl375 hu p5
    let p7 := fun hu => cl292 a3 hu
    let p8 := of_not_ne (fun hu => cl70 hu p6 p7)
    let p9 := fun hu => cl377 p8 hu
    let p10 := fun hu => cl628 hu p2 a2 a3
    let p11 := fun hu => cl310 a3 hu
    let p12 := fun hu => cl307 a3 hu
    let p13 := of_not_ne (fun hu => cl625 a0 p10 hu p12)
    let p14 := of_not_ne (fun hu => cl643 p13 hu p6 p4 a3)
    let p15 := fun hu => cl634 p13 hu a1 a3
    let p16 := fun hu => cl201 hu p14
    let p17 := fun hu => cl508 hu p15 p6 p4
    let p18 := fun hu => cl577 hu p9 p16 p11
    let p19 := of_not_ne (fun hu => cl102 p9 hu p17)
    let p20 := fun hu => cl511 hu p9 p18 p6 p4
    let p21 := fun hu => cl279 hu p19
    let p22 := of_not_ne (fun hu => cl170 p20 hu p0)
    let p23 := of_not_ne (fun hu => cl633 a0 hu p21 p9 p10 p1 a3)
    cl462 p23 p22
  have cl653 : col 7 = 1 → col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl651 hu a1 a2
    let p2 := of_not_ne (fun hu => cl649 hu a1 a2)
    let p3 := fun hu => cl236 p2 hu
    let p4 := fun hu => cl639 hu a1 a2
    let p5 := of_not_ne (fun hu => cl86 p3 hu p4)
    let p6 := fun hu => cl375 hu p5
    let p7 := fun hu => cl292 a2 hu
    let p8 := of_not_ne (fun hu => cl70 hu p6 p7)
    let p9 := fun hu => cl377 p8 hu
    let p10 := fun hu => cl628 hu p2 a1 a2
    let p11 := fun hu => cl615 hu a1 a2
    let p12 := fun hu => cl316 a2 hu
    let p13 := fun hu => cl310 a2 hu
    let p14 := fun hu => cl301 a2 hu
    let p15 := fun hu => cl286 a2 hu
    let p16 := fun hu => cl31 hu a0
    let p17 := fun hu => cl258 hu a0
    let p18 := fun hu => cl267 a0 hu
    let p19 := of_not_ne (fun hu => cl611 p2 hu p17 p15)
    let p20 := fun hu => cl350 hu p19
    let p21 := of_not_ne (fun hu => cl608 p19 p18 hu p12)
    let p22 := of_not_ne (fun hu => cl58 p20 p18 hu)
    let p23 := fun hu => cl96 p21 hu
    let p24 := fun hu => cl355 p22 hu
    let p25 := fun hu => cl650 hu p24 a1 a2
    let p26 := of_not_ne (fun hu => cl110 hu p1 p25)
    let p27 := fun hu => cl437 p26 hu
    let p28 := fun hu => cl652 hu p27 a1 a2
    let p29 := of_not_ne (fun hu => cl22 p11 hu p28)
    let p30 := of_not_ne (fun hu => cl509 p29 p16 p18 p24 hu p23)
    let p31 := fun hu => cl64 hu p30
    let p32 := of_not_ne (fun hu => cl644 hu p31 p3 p10 a1 a2)
    let p33 := fun hu => cl69 p32 hu
    let p34 := fun hu => cl201 hu p32
    let p35 := fun hu => cl577 hu p9 p34 p13
    let p36 := of_not_ne (fun hu => cl583 p6 hu p35 p7 p4)
    let p37 := fun hu => cl511 hu p9 p35 p6 p4
    let p38 := fun hu => cl275 p36 hu
    let p39 := of_not_ne (fun hu => cl170 p37 hu p0)
    let p40 := of_not_ne (fun hu => cl579 p26 p33 p38 p14 hu)
    cl462 p40 p39
  have cl654 : col 7 ≠ 2 → col 9 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl310 a1 hu
    let p2 := fun hu => cl301 a1 hu
    let p3 := fun hu => cl292 a1 hu
    let p4 := fun hu => cl615 hu a0 a1
    let p5 := fun hu => cl639 hu a0 a1
    let p6 := of_not_ne (fun hu => cl649 hu a0 a1)
    let p7 := fun hu => cl236 p6 hu
    let p8 := fun hu => cl628 hu p6 a0 a1
    let p9 := of_not_ne (fun hu => cl86 p7 hu p5)
    let p10 := fun hu => cl375 hu p9
    let p11 := of_not_ne (fun hu => cl70 hu p10 p3)
    let p12 := fun hu => cl377 p11 hu
    let p13 := fun hu => cl651 hu a0 a1
    let p14 := fun hu => cl653 hu a0 a1
    let p15 := of_not_ne (fun hu => cl30 hu p14 a0)
    let p16 := fun hu => cl269 p15 hu
    let p17 := of_not_ne (fun hu => cl644 hu p16 p7 p8 a0 a1)
    let p18 := fun hu => cl69 p17 hu
    let p19 := fun hu => cl201 hu p17
    let p20 := fun hu => cl577 hu p12 p19 p1
    let p21 := of_not_ne (fun hu => cl583 p10 hu p20 p3 p5)
    let p22 := fun hu => cl511 hu p12 p20 p10 p5
    let p23 := fun hu => cl35 p21 hu
    let p24 := fun hu => cl194 hu p21
    let p25 := fun hu => cl275 p21 hu
    let p26 := of_not_ne (fun hu => cl170 p22 hu p0)
    let p27 := fun hu => cl462 hu p26
    let p28 := fun hu => cl579 hu p18 p25 p2 p27
    let p29 := fun hu => cl633 hu p27 p23 p12 p8 p13 a1
    let p30 := fun hu => cl596 p5 hu p7 p28 a1
    let p31 := of_not_ne (fun hu => cl22 p4 hu p29)
    cl631 p31 p6 p27 p25 p24 p30 a0 a1
  have cl655 : col 21 ≠ 0 → col 5 ≠ 2 → col 27 ≠ 0 → col 21 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl562 hu
    let p1 := of_not_ne (fun hu => cl654 hu a4)
    let p2 := fun hu => cl313 a4 hu
    let p3 := fun hu => cl295 a4 hu
    let p4 := of_not_ne (fun hu => cl86 a0 hu a3)
    let p5 := fun hu => cl596 a3 hu a0 a2 a4
    let p6 := fun hu => cl408 p4 hu
    let p7 := of_not_ne (fun hu => cl190 hu p6 p0)
    let p8 := fun hu => cl443 hu p7
    let p9 := of_not_ne (fun hu => cl592 p1 hu p8 p2)
    let p10 := of_not_ne (fun hu => cl605 p9 p5 hu p3)
    let p11 := fun hu => cl254 hu p10
    let p12 := fun hu => cl467 hu p10
    let p13 := of_not_ne (fun hu => cl22 p11 hu a1)
    let p14 := of_not_ne (fun hu => cl142 p12 p5 hu)
    let p15 := fun hu => cl249 p13 hu
    let p16 := fun hu => cl436 hu p14
    cl110 a2 p15 p16
  have cl656 : col 5 ≠ 2 → col 27 ≠ 0 → col 21 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl560 hu
    let p2 := of_not_ne (fun hu => cl654 hu a3)
    let p3 := fun hu => cl274 p2 hu
    let p4 := fun hu => cl271 p2 hu
    let p5 := fun hu => cl313 a3 hu
    let p6 := fun hu => cl295 a3 hu
    let p7 := fun hu => cl292 a3 hu
    let p8 := of_not_ne (fun hu => cl655 hu a0 a1 a2 a3)
    let p9 := fun hu => cl87 p8 hu
    let p10 := fun hu => cl374 hu p8
    let p11 := fun hu => cl407 p8 hu
    let p12 := of_not_ne (fun hu => cl70 p10 hu p7)
    let p13 := of_not_ne (fun hu => cl190 p11 hu p0)
    let p14 := fun hu => cl378 p12 hu
    let p15 := fun hu => cl444 hu p13
    let p16 := of_not_ne (fun hu => cl114 hu p15 p3)
    let p17 := fun hu => cl440 p16 hu
    let p18 := of_not_ne (fun hu => cl162 p17 hu p5)
    let p19 := fun hu => cl363 hu p18
    let p20 := of_not_ne (fun hu => cl62 hu p19 p4)
    let p21 := fun hu => cl359 p20 hu
    let p22 := fun hu => cl587 hu p19 p21 p6
    let p23 := of_not_ne (fun hu => cl614 a2 p9 p22 hu a1 a3)
    let p24 := fun hu => cl251 hu p23
    let p25 := of_not_ne (fun hu => cl22 p24 hu a0)
    let p26 := of_not_ne (fun hu => cl621 p25 hu p21 p22)
    let p27 := fun hu => cl370 hu p26
    let p28 := of_not_ne (fun hu => cl589 p10 p22 p27 a1 a3 hu a2)
    let p29 := of_not_ne (fun hu => cl616 a1 p27 p14 hu p22 a3)
    let p30 := fun hu => cl462 p28 hu
    let p31 := fun hu => cl281 p29 hu
    cl170 p31 p30 p1
  have cl657 : col 21 = 0 → col 27 ≠ 0 → col 21 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl562 hu
    let p1 := of_not_ne (fun hu => cl656 hu a1 a2 a3)
    let p2 := fun hu => cl250 p1 hu
    let p3 := of_not_ne (fun hu => cl110 a1 hu p2)
    let p4 := fun hu => cl435 p3 hu
    let p5 := fun hu => cl256 p1 hu
    let p6 := fun hu => cl247 p1 hu
    let p7 := of_not_ne (fun hu => cl654 hu a3)
    let p8 := fun hu => cl274 p7 hu
    let p9 := fun hu => cl313 a3 hu
    let p10 := fun hu => cl307 a3 hu
    let p11 := fun hu => cl87 a0 hu
    let p12 := fun hu => cl407 a0 hu
    let p13 := of_not_ne (fun hu => cl614 a2 p11 p4 hu a1 a3)
    let p14 := of_not_ne (fun hu => cl190 p12 hu p0)
    let p15 := fun hu => cl449 p13 hu
    let p16 := fun hu => cl444 hu p14
    let p17 := of_not_ne (fun hu => cl146 p15 hu p10)
    let p18 := of_not_ne (fun hu => cl114 hu p16 p8)
    let p19 := fun hu => cl414 hu p17
    let p20 := fun hu => cl440 p18 hu
    let p21 := of_not_ne (fun hu => cl94 hu p19 p6)
    let p22 := of_not_ne (fun hu => cl162 p20 hu p9)
    let p23 := fun hu => cl347 hu p21
    let p24 := fun hu => cl363 hu p22
    cl565 p7 p24 p5 p23
  have cl658 : col 27 ≠ 0 → col 21 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl562 hu
    let p1 := of_not_ne (fun hu => cl654 hu a2)
    let p2 := fun hu => cl271 p1 hu
    let p3 := fun hu => cl32 hu p1
    let p4 := fun hu => cl313 a2 hu
    let p5 := fun hu => cl307 a2 hu
    let p6 := fun hu => cl295 a2 hu
    let p7 := of_not_ne (fun hu => cl656 hu a0 a1 a2)
    let p8 := fun hu => cl250 p7 hu
    let p9 := of_not_ne (fun hu => cl110 a0 hu p8)
    let p10 := fun hu => cl369 hu p9
    let p11 := fun hu => cl435 p9 hu
    let p12 := fun hu => cl657 hu a0 a1 a2
    let p13 := of_not_ne (fun hu => cl86 p12 hu a1)
    let p14 := fun hu => cl375 hu p13
    let p15 := fun hu => cl408 p13 hu
    let p16 := fun hu => cl643 hu p10 p14 a1 a2
    let p17 := of_not_ne (fun hu => cl190 hu p15 p0)
    let p18 := of_not_ne (fun hu => cl625 p7 hu p16 p5)
    let p19 := fun hu => cl443 hu p17
    let p20 := fun hu => cl348 hu p18
    let p21 := of_not_ne (fun hu => cl592 p1 hu p19 p4)
    let p22 := fun hu => cl510 hu p3 p20 p2
    cl605 p21 p11 p22 p6
  have cl659 : col 16 = 1 → col 17 ≠ 1 → col 21 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl292 a3 hu
    let p2 := of_not_ne (fun hu => cl70 hu a1 p1)
    let p3 := fun hu => cl377 p2 hu
    let p4 := of_not_ne (fun hu => cl658 hu a2 a3)
    let p5 := fun hu => cl368 hu p4
    let p6 := fun hu => cl112 p4 hu
    let p7 := fun hu => cl310 a3 hu
    let p8 := fun hu => cl301 a3 hu
    let p9 := fun hu => cl69 a0 hu
    let p10 := fun hu => cl201 hu a0
    let p11 := fun hu => cl577 hu p3 p10 p7
    let p12 := of_not_ne (fun hu => cl583 a1 hu p11 p1 a2)
    let p13 := fun hu => cl511 hu p3 p11 a1 a2
    let p14 := fun hu => cl275 p12 hu
    let p15 := of_not_ne (fun hu => cl170 p13 hu p0)
    let p16 := of_not_ne (fun hu => cl581 p9 p14 p5 p6 p8 hu)
    cl462 p16 p15
  have cl660 : col 21 = 1 → col 21 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl562 hu
    let p1 := of_not_ne (fun hu => cl658 hu a1 a2)
    let p2 := fun hu => cl248 hu p1
    let p3 := fun hu => cl112 p1 hu
    let p4 := of_not_ne (fun hu => cl654 hu a2)
    let p5 := fun hu => cl271 p4 hu
    let p6 := fun hu => cl32 hu p4
    let p7 := fun hu => cl313 a2 hu
    let p8 := fun hu => cl307 a2 hu
    let p9 := fun hu => cl375 hu a0
    let p10 := fun hu => cl408 a0 hu
    let p11 := of_not_ne (fun hu => cl190 hu p10 p0)
    let p12 := fun hu => cl443 hu p11
    let p13 := of_not_ne (fun hu => cl592 p4 hu p12 p7)
    let p14 := fun hu => cl357 p13 hu
    let p15 := fun hu => cl659 hu p9 a1 a2
    let p16 := fun hu => cl643 hu p15 p9 a1 a2
    let p17 := fun hu => cl626 hu p3 p16 p15
    let p18 := of_not_ne (fun hu => cl22 p2 p17 hu)
    let p19 := of_not_ne (fun hu => cl530 p1 hu p5 p17 p14)
    let p20 := of_not_ne (fun hu => cl625 p18 hu p16 p8)
    let p21 := of_not_ne (fun hu => cl510 p19 p6 hu p5)
    cl348 p21 p20
  have cl661 : col 21 ≠ 2 → col 9 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl562 hu
    let p1 := of_not_ne (fun hu => cl654 hu a1)
    let p2 := fun hu => cl274 p1 hu
    let p3 := fun hu => cl271 p1 hu
    let p4 := fun hu => cl313 a1 hu
    let p5 := fun hu => cl307 a1 hu
    let p6 := fun hu => cl295 a1 hu
    let p7 := fun hu => cl289 a1 hu
    let p8 := of_not_ne (fun hu => cl658 hu a0 a1)
    let p9 := fun hu => cl112 p8 hu
    let p10 := fun hu => cl248 hu p8
    let p11 := fun hu => cl434 p8 hu
    let p12 := fun hu => cl660 hu a0 a1
    let p13 := of_not_ne (fun hu => cl86 hu p12 a0)
    let p14 := fun hu => cl374 hu p13
    let p15 := fun hu => cl407 p13 hu
    let p16 := of_not_ne (fun hu => cl190 p15 hu p0)
    let p17 := fun hu => cl444 hu p16
    let p18 := of_not_ne (fun hu => cl114 hu p17 p2)
    let p19 := fun hu => cl440 p18 hu
    let p20 := of_not_ne (fun hu => cl162 p19 hu p4)
    let p21 := fun hu => cl363 hu p20
    let p22 := of_not_ne (fun hu => cl62 hu p21 p3)
    let p23 := fun hu => cl359 p22 hu
    let p24 := fun hu => cl587 hu p21 p23 p6
    let p25 := fun hu => cl621 hu p9 p23 p24
    let p26 := of_not_ne (fun hu => cl142 p11 p24 hu)
    let p27 := of_not_ne (fun hu => cl22 p10 p25 hu)
    let p28 := fun hu => cl469 p26 hu
    let p29 := fun hu => cl247 p27 hu
    let p30 := fun hu => cl253 p27 hu
    let p31 := of_not_ne (fun hu => cl565 p1 p21 p28 hu)
    let p32 := fun hu => cl347 p31 hu
    let p33 := of_not_ne (fun hu => cl94 p32 hu p29)
    let p34 := fun hu => cl414 p33 hu
    let p35 := of_not_ne (fun hu => cl146 hu p34 p5)
    let p36 := fun hu => cl449 hu p35
    let p37 := of_not_ne (fun hu => cl122 p36 hu p30)
    let p38 := fun hu => cl345 hu p37
    let p39 := fun hu => cl372 hu p37
    let p40 := of_not_ne (fun hu => cl54 hu p38 p7)
    let p41 := of_not_ne (fun hu => cl641 p14 hu p39 p9 a0 a1)
    cl197 p41 p40
  have cl662 : col 27 = 0 → col 5 ≠ 1 → col 16 ≠ 1 → col 30 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl491 hu
    let p1 := of_not_ne (fun hu => cl661 hu a4)
    let p2 := fun hu => cl397 hu p1
    let p3 := fun hu => cl238 hu p1
    let p4 := of_not_ne (fun hu => cl654 hu a4)
    let p5 := fun hu => cl271 p4 hu
    let p6 := fun hu => cl32 hu p4
    let p7 := fun hu => cl313 a4 hu
    let p8 := fun hu => cl307 a4 hu
    let p9 := fun hu => cl248 hu a0
    let p10 := fun hu => cl368 hu a0
    let p11 := of_not_ne (fun hu => cl22 p9 a1 hu)
    let p12 := of_not_ne (fun hu => cl66 p10 a2 hu)
    let p13 := of_not_ne (fun hu => cl625 p11 hu a3 p8)
    let p14 := fun hu => cl599 p12 hu a3 a4
    let p15 := fun hu => cl348 hu p13
    let p16 := of_not_ne (fun hu => cl82 hu p14 p2)
    let p17 := fun hu => cl510 hu p6 p15 p5
    let p18 := fun hu => cl401 p16 hu
    let p19 := of_not_ne (fun hu => cl530 a0 p17 p5 a1 hu)
    let p20 := of_not_ne (fun hu => cl126 p18 hu p0)
    let p21 := fun hu => cl357 hu p19
    let p22 := fun hu => cl243 hu p20
    let p23 := of_not_ne (fun hu => cl592 p4 p21 hu p7)
    let p24 := of_not_ne (fun hu => cl18 hu p22 p3)
    cl239 p24 p23
  have cl663 : col 20 = 1 → col 35 ≠ 1 → col 27 ≠ 0 → col 30 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl399 a0 hu
    let p2 := fun hu => cl405 a0 hu
    let p3 := fun hu => cl599 hu a0 a3 a4
    let p4 := of_not_ne (fun hu => cl170 hu p2 p0)
    let p5 := of_not_ne (fun hu => cl616 a2 p3 p1 hu a1 a4)
    cl281 p5 p4
  have cl664 : col 16 ≠ 1 → col 27 ≠ 2 → col 30 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl491 hu
    let p1 := of_not_ne (fun hu => cl661 hu a3)
    let p2 := fun hu => cl397 hu p1
    let p3 := fun hu => cl238 hu p1
    let p4 := of_not_ne (fun hu => cl654 hu a3)
    let p5 := fun hu => cl313 a3 hu
    let p6 := fun hu => cl295 a3 hu
    let p7 := fun hu => cl626 hu a1 a2 a0
    let p8 := fun hu => cl662 hu p7 a0 a2 a3
    let p9 := of_not_ne (fun hu => cl110 p8 hu a1)
    let p10 := fun hu => cl435 p9 hu
    let p11 := fun hu => cl663 hu p10 p8 a2 a3
    let p12 := of_not_ne (fun hu => cl82 hu p11 p2)
    let p13 := fun hu => cl401 p12 hu
    let p14 := of_not_ne (fun hu => cl126 p13 hu p0)
    let p15 := fun hu => cl243 hu p14
    let p16 := of_not_ne (fun hu => cl18 hu p15 p3)
    let p17 := fun hu => cl239 p16 hu
    let p18 := of_not_ne (fun hu => cl592 p4 hu p17 p5)
    let p19 := of_not_ne (fun hu => cl605 p18 p10 hu p6)
    let p20 := fun hu => cl254 hu p19
    cl627 p19 p16 a2 a0 p10 p20 a3
  have cl665 : col 20 = 0 → col 27 = 0 → col 0 ≠ 1 → col 16 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl310 a4 hu
    let p2 := fun hu => cl301 a4 hu
    let p3 := fun hu => cl398 a0 hu
    let p4 := fun hu => cl404 a0 hu
    let p5 := fun hu => cl577 hu p3 a2 p1
    let p6 := of_not_ne (fun hu => cl170 p4 hu p0)
    let p7 := fun hu => cl282 hu p6
    let p8 := fun hu => cl462 hu p6
    let p9 := of_not_ne (fun hu => cl34 hu p7 p5)
    let p10 := of_not_ne (fun hu => cl579 a1 a3 hu p2 p8)
    cl275 p9 p10
  have cl666 : col 27 ≠ 2 → col 30 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl491 hu
    let p1 := of_not_ne (fun hu => cl661 hu a2)
    let p2 := fun hu => cl397 hu p1
    let p3 := fun hu => cl238 hu p1
    let p4 := of_not_ne (fun hu => cl654 hu a2)
    let p5 := fun hu => cl274 p4 hu
    let p6 := fun hu => cl271 p4 hu
    let p7 := fun hu => cl313 a2 hu
    let p8 := fun hu => cl295 a2 hu
    let p9 := of_not_ne (fun hu => cl664 hu a0 a1 a2)
    let p10 := fun hu => cl69 p9 hu
    let p11 := fun hu => cl201 hu p9
    let p12 := fun hu => cl369 p9 hu
    let p13 := fun hu => cl372 p9 hu
    let p14 := of_not_ne (fun hu => cl110 hu p12 a0)
    let p15 := of_not_ne (fun hu => cl122 a1 p13 hu)
    let p16 := fun hu => cl248 hu p14
    let p17 := fun hu => cl253 hu p15
    let p18 := of_not_ne (fun hu => cl22 p16 hu p17)
    let p19 := fun hu => cl665 hu p14 p11 p10 a2
    let p20 := of_not_ne (fun hu => cl82 p19 hu p2)
    let p21 := fun hu => cl402 p20 hu
    let p22 := of_not_ne (fun hu => cl126 hu p21 p0)
    let p23 := fun hu => cl242 hu p22
    let p24 := of_not_ne (fun hu => cl18 p23 hu p3)
    let p25 := fun hu => cl240 p24 hu
    let p26 := of_not_ne (fun hu => cl114 hu p25 p5)
    let p27 := fun hu => cl440 p26 hu
    let p28 := of_not_ne (fun hu => cl162 p27 hu p7)
    let p29 := fun hu => cl363 hu p28
    let p30 := of_not_ne (fun hu => cl62 hu p29 p6)
    let p31 := fun hu => cl359 p30 hu
    let p32 := of_not_ne (fun hu => cl621 p18 a0 p31 hu)
    cl587 p32 p29 p31 p8
  have cl667 : col 20 = 1 → col 30 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl491 hu
    let p1 := of_not_ne (fun hu => cl666 hu a1 a2)
    let p2 := fun hu => cl112 hu p1
    let p3 := of_not_ne (fun hu => cl661 hu a2)
    let p4 := fun hu => cl238 hu p3
    let p5 := of_not_ne (fun hu => cl654 hu a2)
    let p6 := fun hu => cl274 p5 hu
    let p7 := fun hu => cl271 p5 hu
    let p8 := fun hu => cl313 a2 hu
    let p9 := fun hu => cl295 a2 hu
    let p10 := fun hu => cl402 a0 hu
    let p11 := of_not_ne (fun hu => cl663 a0 hu p2 a1 a2)
    let p12 := of_not_ne (fun hu => cl126 hu p10 p0)
    let p13 := fun hu => cl411 hu p11
    let p14 := fun hu => cl242 hu p12
    let p15 := of_not_ne (fun hu => cl90 hu p13 p9)
    let p16 := of_not_ne (fun hu => cl18 p14 hu p4)
    let p17 := fun hu => cl356 hu p15
    let p18 := fun hu => cl240 p16 hu
    let p19 := of_not_ne (fun hu => cl62 p17 hu p7)
    let p20 := of_not_ne (fun hu => cl114 hu p18 p6)
    let p21 := fun hu => cl363 p19 hu
    let p22 := fun hu => cl440 p20 hu
    cl162 p22 p21 p8
  have cl668 : col 30 ≠ 0 → col 9 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl560 hu
    let p2 := of_not_ne (fun hu => cl661 hu a1)
    let p3 := fun hu => cl397 hu p2
    let p4 := fun hu => cl238 hu p2
    let p5 := of_not_ne (fun hu => cl654 hu a1)
    let p6 := fun hu => cl313 a1 hu
    let p7 := fun hu => cl310 a1 hu
    let p8 := fun hu => cl301 a1 hu
    let p9 := fun hu => cl298 a1 hu
    let p10 := fun hu => cl295 a1 hu
    let p11 := of_not_ne (fun hu => cl666 hu a0 a1)
    let p12 := fun hu => cl112 hu p11
    let p13 := fun hu => cl113 hu p11
    let p14 := fun hu => cl370 hu p11
    let p15 := fun hu => cl436 p11 hu
    let p16 := fun hu => cl439 p11 hu
    let p17 := fun hu => cl667 hu a0 a1
    let p18 := of_not_ne (fun hu => cl82 hu p17 p3)
    let p19 := fun hu => cl398 p18 hu
    let p20 := fun hu => cl401 p18 hu
    let p21 := fun hu => cl404 p18 hu
    let p22 := of_not_ne (fun hu => cl126 p20 hu p0)
    let p23 := of_not_ne (fun hu => cl170 p21 hu p1)
    let p24 := fun hu => cl243 hu p22
    let p25 := fun hu => cl282 hu p23
    let p26 := fun hu => cl462 hu p23
    let p27 := of_not_ne (fun hu => cl18 hu p24 p4)
    let p28 := fun hu => cl239 p27 hu
    let p29 := of_not_ne (fun hu => cl592 p5 hu p28 p6)
    let p30 := fun hu => cl357 p29 hu
    let p31 := of_not_ne (fun hu => cl90 hu p30 p10)
    let p32 := fun hu => cl410 p31 hu
    let p33 := of_not_ne (fun hu => cl142 p32 hu p15)
    let p34 := fun hu => cl420 hu p33
    let p35 := of_not_ne (fun hu => cl98 hu p34 p9)
    let p36 := fun hu => cl422 p35 hu
    let p37 := of_not_ne (fun hu => cl635 hu p14 p26 p36 p13 p8)
    let p38 := fun hu => cl275 hu p37
    let p39 := of_not_ne (fun hu => cl514 p37 hu p12 p16)
    let p40 := of_not_ne (fun hu => cl34 p38 p25 hu)
    let p41 := fun hu => cl201 hu p39
    cl577 p40 p19 p41 p7
  have cl669 : col 20 = 0 → col 9 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl560 hu
    let p2 := of_not_ne (fun hu => cl668 hu a1)
    let p3 := fun hu => cl344 hu p2
    let p4 := fun hu => cl289 a1 hu
    let p5 := of_not_ne (fun hu => cl54 p3 hu p4)
    let p6 := fun hu => cl198 hu p5
    let p7 := fun hu => cl371 hu p2
    let p8 := of_not_ne (fun hu => cl661 hu a1)
    let p9 := fun hu => cl238 hu p8
    let p10 := of_not_ne (fun hu => cl654 hu a1)
    let p11 := fun hu => cl313 a1 hu
    let p12 := fun hu => cl310 a1 hu
    let p13 := fun hu => cl301 a1 hu
    let p14 := fun hu => cl298 a1 hu
    let p15 := fun hu => cl295 a1 hu
    let p16 := fun hu => cl398 a0 hu
    let p17 := fun hu => cl401 a0 hu
    let p18 := fun hu => cl404 a0 hu
    let p19 := of_not_ne (fun hu => cl634 p2 a0 hu a1)
    let p20 := fun hu => cl577 hu p16 p6 p12
    let p21 := of_not_ne (fun hu => cl126 p17 hu p0)
    let p22 := of_not_ne (fun hu => cl170 p18 hu p1)
    let p23 := fun hu => cl383 hu p19
    let p24 := fun hu => cl422 hu p19
    let p25 := fun hu => cl243 hu p21
    let p26 := fun hu => cl282 hu p22
    let p27 := fun hu => cl462 hu p22
    let p28 := of_not_ne (fun hu => cl98 p24 hu p14)
    let p29 := of_not_ne (fun hu => cl18 hu p25 p9)
    let p30 := of_not_ne (fun hu => cl34 hu p26 p20)
    let p31 := fun hu => cl420 p28 hu
    let p32 := fun hu => cl239 p29 hu
    let p33 := fun hu => cl194 hu p30
    let p34 := of_not_ne (fun hu => cl592 p10 hu p32 p11)
    let p35 := of_not_ne (fun hu => cl2 p33 p6 hu)
    let p36 := of_not_ne (fun hu => cl605 p34 p31 hu p15)
    let p37 := fun hu => cl202 p35 hu
    let p38 := fun hu => cl467 hu p36
    let p39 := of_not_ne (fun hu => cl581 p37 p23 p7 hu p13 p27)
    let p40 := of_not_ne (fun hu => cl142 p38 p31 hu)
    cl436 p39 p40
  have cl670 : col 9 = 2 → False := fun a0 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl560 hu
    let p2 := fun hu => cl295 a0 hu
    let p3 := fun hu => cl313 a0 hu
    let p4 := of_not_ne (fun hu => cl654 hu a0)
    let p5 := fun hu => cl271 p4 hu
    let p6 := fun hu => cl274 p4 hu
    let p7 := of_not_ne (fun hu => cl661 hu a0)
    let p8 := fun hu => cl238 hu p7
    let p9 := fun hu => cl397 hu p7
    let p10 := of_not_ne (fun hu => cl668 hu a0)
    let p11 := fun hu => cl251 hu p10
    let p12 := fun hu => cl669 hu a0
    let p13 := of_not_ne (fun hu => cl82 p12 hu p9)
    let p14 := fun hu => cl399 p13 hu
    let p15 := fun hu => cl402 p13 hu
    let p16 := fun hu => cl405 p13 hu
    let p17 := of_not_ne (fun hu => cl126 hu p15 p0)
    let p18 := of_not_ne (fun hu => cl170 hu p16 p1)
    let p19 := fun hu => cl242 hu p17
    let p20 := fun hu => cl281 hu p18
    let p21 := of_not_ne (fun hu => cl18 p19 hu p8)
    let p22 := fun hu => cl240 p21 hu
    let p23 := of_not_ne (fun hu => cl114 hu p22 p6)
    let p24 := fun hu => cl440 p23 hu
    let p25 := of_not_ne (fun hu => cl162 p24 hu p3)
    let p26 := fun hu => cl363 hu p25
    let p27 := of_not_ne (fun hu => cl62 hu p26 p5)
    let p28 := fun hu => cl359 p27 hu
    let p29 := of_not_ne (fun hu => cl622 p28 p14 p20 hu p7 p11 a0)
    cl587 p29 p26 p28 p2
  have cl671 : col 9 = 0 → col 15 ≠ 1 → col 35 = 1 → col 30 = 0 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl560 hu
    let p2 := fun hu => cl468 a2 hu
    let p3 := fun hu => cl435 hu a2
    let p4 := fun hu => cl420 hu a2
    let p5 := fun hu => cl411 hu a2
    let p6 := fun hu => cl371 hu a3
    let p7 := fun hu => cl251 hu a3
    let p8 := fun hu => cl293 a0 hu
    let p9 := fun hu => cl296 a0 hu
    let p10 := fun hu => cl299 a0 hu
    let p11 := fun hu => cl302 a0 hu
    let p12 := of_not_ne (fun hu => cl90 p8 p5 hu)
    let p13 := of_not_ne (fun hu => cl98 p9 p4 hu)
    let p14 := of_not_ne (fun hu => cl138 p11 hu p0)
    let p15 := fun hu => cl358 hu p12
    let p16 := fun hu => cl424 p13 hu
    let p17 := fun hu => cl459 hu p14
    let p18 := of_not_ne (fun hu => cl62 hu a1 p15)
    let p19 := fun hu => cl359 p18 hu
    let p20 := of_not_ne (fun hu => cl154 p19 p2 hu)
    let p21 := fun hu => cl256 hu p20
    let p22 := of_not_ne (fun hu => cl22 p7 hu p21)
    let p23 := of_not_ne (fun hu => cl527 p22 p15 a0 p1 hu)
    let p24 := fun hu => cl397 hu p23
    let p25 := of_not_ne (fun hu => cl82 a4 hu p24)
    let p26 := fun hu => cl405 p25 hu
    let p27 := of_not_ne (fun hu => cl170 hu p26 p1)
    let p28 := fun hu => cl461 hu p27
    let p29 := of_not_ne (fun hu => cl130 p28 p17 hu)
    let p30 := of_not_ne (fun hu => cl506 p29 hu p10 p16)
    let p31 := fun hu => cl366 hu p30
    let p32 := fun hu => cl384 p30 hu
    let p33 := of_not_ne (fun hu => cl66 p6 p31 hu)
    let p34 := of_not_ne (fun hu => cl174 hu p32 p16)
    let p35 := fun hu => cl370 p33 hu
    let p36 := fun hu => cl437 hu p34
    cl110 p36 p3 p35
  have cl672 : col 15 = 0 → col 28 ≠ 0 → col 23 ≠ 2 → col 44 ≠ 0 → col 45 ≠ 1 → col 40 ≠ 1 → col 10 ≠ 1 → col 38 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl269 hu a0
    let p1 := fun hu => cl359 a0 hu
    let p2 := fun hu => cl362 a0 hu
    let p3 := of_not_ne (fun hu => cl154 p1 a7 hu)
    let p4 := of_not_ne (fun hu => cl162 p2 a5 hu)
    let p5 := fun hu => cl256 hu p3
    let p6 := fun hu => cl355 hu p3
    let p7 := fun hu => cl442 hu p4
    let p8 := of_not_ne (fun hu => cl22 a8 hu p5)
    let p9 := of_not_ne (fun hu => cl114 a1 hu p7)
    let p10 := fun hu => cl246 p8 hu
    let p11 := fun hu => cl273 hu p9
    let p12 := of_not_ne (fun hu => cl94 hu p10 a2)
    let p13 := of_not_ne (fun hu => cl30 p0 p11 hu)
    let p14 := fun hu => cl347 hu p12
    let p15 := fun hu => cl416 p12 hu
    let p16 := fun hu => cl259 hu p13
    let p17 := of_not_ne (fun hu => cl58 p14 hu p6)
    let p18 := of_not_ne (fun hu => cl182 p15 a4 hu)
    let p19 := fun hu => cl351 p17 hu
    let p20 := fun hu => cl448 hu p18
    let p21 := of_not_ne (fun hu => cl118 hu p19 p20)
    let p22 := fun hu => cl260 hu p21
    let p23 := fun hu => cl320 hu p21
    let p24 := of_not_ne (fun hu => cl26 p22 hu p16)
    let p25 := of_not_ne (fun hu => cl42 p23 a6 hu)
    let p26 := fun hu => cl264 p24 hu
    let p27 := fun hu => cl325 p25 hu
    cl178 a3 p26 p27
  have cl673 : col 28 = 1 → col 29 ≠ 2 → col 15 = 2 → col 9 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl271 hu a2
    let p2 := fun hu => cl216 hu a3
    let p3 := of_not_ne (fun hu => cl10 hu p2 p0)
    let p4 := fun hu => cl221 p3 hu
    let p5 := fun hu => cl117 a0 hu
    let p6 := fun hu => cl273 hu a0
    let p7 := fun hu => cl499 a3 a2 hu a1 p5
    let p8 := of_not_ne (fun hu => cl30 hu p6 p1)
    let p9 := of_not_ne (fun hu => cl178 p4 hu p7)
    cl536 p8 p9 p5
  have cl674 : col 21 = 2 → col 0 ≠ 2 → col 37 ≠ 1 → col 17 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl376 hu a0
    let p2 := fun hu => cl397 hu a0
    let p3 := of_not_ne (fun hu => cl70 hu a3 p1)
    let p4 := of_not_ne (fun hu => cl82 a4 hu p2)
    let p5 := fun hu => cl377 p3 hu
    let p6 := fun hu => cl399 p4 hu
    let p7 := fun hu => cl405 p4 hu
    let p8 := of_not_ne (fun hu => cl102 p5 p6 hu)
    let p9 := of_not_ne (fun hu => cl170 hu p7 p0)
    let p10 := fun hu => cl280 hu p8
    let p11 := fun hu => cl427 p8 hu
    let p12 := fun hu => cl281 hu p9
    let p13 := of_not_ne (fun hu => cl34 p12 hu p10)
    let p14 := of_not_ne (fun hu => cl150 hu a2 p11)
    let p15 := fun hu => cl195 hu p13
    let p16 := fun hu => cl203 hu p14
    cl2 p16 p15 a1
  have cl675 : col 29 ≠ 2 → col 21 ≠ 2 → col 15 = 2 → col 9 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl562 hu
    let p2 := fun hu => cl491 hu
    let p3 := fun hu => cl318 a3 hu
    let p4 := of_not_ne (fun hu => cl190 hu p3 p1)
    let p5 := fun hu => cl407 hu p4
    let p6 := fun hu => cl216 hu a3
    let p7 := of_not_ne (fun hu => cl10 hu p6 p0)
    let p8 := fun hu => cl221 p7 hu
    let p9 := fun hu => cl285 a3 hu
    let p10 := fun hu => cl673 hu a0 a2 a3
    let p11 := of_not_ne (fun hu => cl640 p5 p10 hu a1)
    let p12 := fun hu => cl233 p11 hu
    let p13 := fun hu => cl242 p11 hu
    let p14 := of_not_ne (fun hu => cl126 p13 hu p2)
    let p15 := fun hu => cl456 p14 hu
    let p16 := of_not_ne (fun hu => cl178 p8 p15 hu)
    let p17 := fun hu => cl265 hu p16
    let p18 := fun hu => cl325 hu p16
    let p19 := of_not_ne (fun hu => cl26 p12 hu p17)
    let p20 := of_not_ne (fun hu => cl42 hu p9 p18)
    let p21 := fun hu => cl261 p19 hu
    let p22 := fun hu => cl320 p20 hu
    cl118 p22 p21 a0
  have cl676 : col 15 ≠ 1 → col 35 = 1 → col 30 = 0 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl562 hu
    let p3 := fun hu => cl468 a1 hu
    let p4 := fun hu => cl449 a2 hu
    let p5 := fun hu => cl344 hu a2
    let p6 := fun hu => cl251 hu a2
    let p7 := fun hu => cl671 hu a0 a1 a2 a3
    let p8 := of_not_ne (fun hu => cl38 p7 hu p0)
    let p9 := fun hu => cl216 hu p8
    let p10 := fun hu => cl285 p8 hu
    let p11 := fun hu => cl288 p8 hu
    let p12 := fun hu => cl291 p8 hu
    let p13 := fun hu => cl306 p8 hu
    let p14 := fun hu => cl309 p8 hu
    let p15 := fun hu => cl312 p8 hu
    let p16 := fun hu => cl315 p8 hu
    let p17 := fun hu => cl318 p8 hu
    let p18 := of_not_ne (fun hu => cl10 hu p9 p1)
    let p19 := of_not_ne (fun hu => cl54 p5 p11 hu)
    let p20 := of_not_ne (fun hu => cl146 p4 p13 hu)
    let p21 := of_not_ne (fun hu => cl190 hu p17 p2)
    let p22 := fun hu => cl221 p18 hu
    let p23 := fun hu => cl199 hu p19
    let p24 := fun hu => cl415 hu p20
    let p25 := fun hu => cl443 hu p21
    let p26 := fun hu => cl672 hu p25 p24 p22 p16 p15 p10 p3 p6
    let p27 := of_not_ne (fun hu => cl62 p26 a0 hu)
    let p28 := fun hu => cl271 hu p27
    let p29 := fun hu => cl358 p27 hu
    let p30 := fun hu => cl638 hu a1 p28 p29
    let p31 := fun hu => cl674 hu p23 p14 p12 a3
    let p32 := of_not_ne (fun hu => cl675 hu p31 p27 p8)
    let p33 := fun hu => cl352 hu p32
    let p34 := fun hu => cl448 p32 hu
    let p35 := of_not_ne (fun hu => cl58 p30 hu p33)
    let p36 := of_not_ne (fun hu => cl182 hu p16 p34)
    let p37 := fun hu => cl348 p35 hu
    let p38 := fun hu => cl416 hu p36
    cl94 p38 p37 p24
  have cl677 : col 45 ≠ 2 → col 21 ≠ 2 → col 23 ≠ 2 → col 9 = 1 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl560 hu
    let p2 := fun hu => cl491 hu
    let p3 := fun hu => cl318 a3 hu
    let p4 := of_not_ne (fun hu => cl190 hu p3 p0)
    let p5 := fun hu => cl407 hu p4
    let p6 := fun hu => cl315 a3 hu
    let p7 := of_not_ne (fun hu => cl182 hu p6 a0)
    let p8 := fun hu => cl416 hu p7
    let p9 := of_not_ne (fun hu => cl94 p8 hu a2)
    let p10 := fun hu => cl246 hu p9
    let p11 := of_not_ne (fun hu => cl549 a3 p10 a4 hu a0 p1 a1)
    let p12 := fun hu => cl257 hu p11
    let p13 := fun hu => cl266 p11 hu
    let p14 := of_not_ne (fun hu => cl555 a3 hu p13 p12 a0 p1 a1)
    let p15 := fun hu => cl456 hu p14
    let p16 := of_not_ne (fun hu => cl536 p11 p14 hu)
    let p17 := of_not_ne (fun hu => cl126 hu p15 p2)
    let p18 := fun hu => cl117 hu p16
    let p19 := fun hu => cl242 hu p17
    cl640 p5 p18 p19 a1
  have cl678 : col 44 = 2 → col 6 ≠ 0 → col 29 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl265 hu a0
    let p1 := fun hu => cl325 hu a0
    let p2 := of_not_ne (fun hu => cl26 a1 hu p0)
    let p3 := of_not_ne (fun hu => cl42 hu a3 p1)
    let p4 := fun hu => cl261 p2 hu
    let p5 := fun hu => cl320 p3 hu
    cl118 p5 p4 a2
  have cl679 : col 7 = 0 → col 29 ≠ 2 → col 21 ≠ 2 → col 21 ≠ 0 → col 44 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl257 hu a0
    let p2 := fun hu => cl678 hu p1 a1 a5
    let p3 := of_not_ne (fun hu => cl178 a4 hu p2)
    let p4 := fun hu => cl456 hu p3
    let p5 := of_not_ne (fun hu => cl536 a0 p3 hu)
    let p6 := of_not_ne (fun hu => cl126 hu p4 p0)
    let p7 := fun hu => cl117 hu p5
    let p8 := fun hu => cl242 hu p6
    cl640 a3 p7 p8 a2
  have cl680 : col 14 = 0 → col 21 ≠ 2 → col 23 ≠ 2 → col 32 ≠ 0 → col 37 ≠ 1 → col 26 ≠ 1 → col 17 ≠ 1 → col 13 ≠ 1 → col 15 ≠ 2 → col 24 ≠ 1 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl347 a0 hu
    let p2 := fun hu => cl353 a0 hu
    let p3 := of_not_ne (fun hu => cl94 p1 hu a2)
    let p4 := of_not_ne (fun hu => cl533 p2 a8 hu a3 a4 a5 a9 a10 a7 a6 p0 a1)
    cl246 p4 p3
  have cl681 : col 9 = 1 → col 35 = 1 → col 30 = 0 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl492 hu
    let p2 := fun hu => cl562 hu
    let p3 := of_not_ne (fun hu => cl676 hu a1 a2 a3)
    let p4 := fun hu => cl270 hu p3
    let p5 := fun hu => cl65 p3 hu
    let p6 := fun hu => cl420 hu a1
    let p7 := fun hu => cl411 hu a1
    let p8 := fun hu => cl449 a2 hu
    let p9 := fun hu => cl344 hu a2
    let p10 := fun hu => cl216 hu a0
    let p11 := fun hu => cl285 a0 hu
    let p12 := fun hu => cl288 a0 hu
    let p13 := fun hu => cl291 a0 hu
    let p14 := fun hu => cl300 a0 hu
    let p15 := fun hu => cl303 a0 hu
    let p16 := fun hu => cl306 a0 hu
    let p17 := fun hu => cl309 a0 hu
    let p18 := fun hu => cl318 a0 hu
    let p19 := of_not_ne (fun hu => cl10 hu p10 p0)
    let p20 := of_not_ne (fun hu => cl54 p9 p12 hu)
    let p21 := of_not_ne (fun hu => cl138 hu p15 p1)
    let p22 := of_not_ne (fun hu => cl146 p8 p16 hu)
    let p23 := of_not_ne (fun hu => cl190 hu p18 p2)
    let p24 := fun hu => cl221 p19 hu
    let p25 := fun hu => cl199 hu p20
    let p26 := fun hu => cl458 hu p21
    let p27 := fun hu => cl415 hu p22
    let p28 := fun hu => cl407 hu p23
    let p29 := fun hu => cl674 hu p25 p17 p13 a3
    let p30 := of_not_ne (fun hu => cl677 hu p29 p27 a0 p5)
    let p31 := fun hu => cl448 hu p30
    let p32 := fun hu => cl679 hu p31 p29 p28 p24 p11
    let p33 := of_not_ne (fun hu => cl30 p32 p4 hu)
    let p34 := fun hu => cl259 hu p33
    let p35 := fun hu => cl268 p33 hu
    let p36 := fun hu => cl680 hu p29 p27 p26 p17 p14 p13 p12 p5 p6 p7
    let p37 := of_not_ne (fun hu => cl58 p36 hu p35)
    let p38 := fun hu => cl351 p37 hu
    let p39 := of_not_ne (fun hu => cl118 hu p38 p31)
    let p40 := fun hu => cl260 hu p39
    let p41 := fun hu => cl678 hu p40 p31 p11
    let p42 := of_not_ne (fun hu => cl26 p40 hu p34)
    let p43 := of_not_ne (fun hu => cl178 p24 hu p41)
    cl264 p42 p43
  have cl682 : col 21 ≠ 2 → col 9 = 0 → col 15 ≠ 2 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl560 hu
    let p2 := fun hu => cl302 a1 hu
    let p3 := of_not_ne (fun hu => cl138 p2 hu p0)
    let p4 := fun hu => cl459 hu p3
    let p5 := of_not_ne (fun hu => cl570 a1 a3 p4 a0 hu)
    cl527 p5 a2 a1 p1 a0
  have cl683 : col 35 = 1 → col 30 = 0 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl492 hu
    let p2 := fun hu => cl560 hu
    let p3 := fun hu => cl449 a1 hu
    let p4 := fun hu => cl371 hu a1
    let p5 := fun hu => cl420 hu a0
    let p6 := fun hu => cl435 hu a0
    let p7 := of_not_ne (fun hu => cl676 hu a0 a1 a2)
    let p8 := fun hu => cl65 p7 hu
    let p9 := fun hu => cl681 hu a0 a1 a2
    let p10 := of_not_ne (fun hu => cl38 hu p9 p0)
    let p11 := fun hu => cl296 p10 hu
    let p12 := fun hu => cl299 p10 hu
    let p13 := fun hu => cl302 p10 hu
    let p14 := of_not_ne (fun hu => cl98 p11 p5 hu)
    let p15 := of_not_ne (fun hu => cl138 p13 hu p1)
    let p16 := fun hu => cl424 p14 hu
    let p17 := fun hu => cl459 hu p15
    let p18 := of_not_ne (fun hu => cl682 hu p10 p8 p3)
    let p19 := fun hu => cl397 hu p18
    let p20 := of_not_ne (fun hu => cl82 a2 hu p19)
    let p21 := fun hu => cl405 p20 hu
    let p22 := of_not_ne (fun hu => cl170 hu p21 p2)
    let p23 := fun hu => cl461 hu p22
    let p24 := of_not_ne (fun hu => cl130 p23 p17 hu)
    let p25 := of_not_ne (fun hu => cl506 p24 hu p12 p16)
    let p26 := fun hu => cl366 hu p25
    let p27 := fun hu => cl384 p25 hu
    let p28 := of_not_ne (fun hu => cl66 p4 p26 hu)
    let p29 := of_not_ne (fun hu => cl174 hu p27 p16)
    let p30 := fun hu => cl370 p28 hu
    let p31 := fun hu => cl437 hu p29
    cl110 p31 p6 p30
  have cl684 : col 27 = 2 → col 32 = 2 → col 26 ≠ 0 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl370 hu a0
    let p1 := fun hu => cl439 a0 hu
    let p2 := of_not_ne (fun hu => cl66 a3 hu p0)
    let p3 := of_not_ne (fun hu => cl506 a1 hu a2 p1)
    cl366 p2 p3
  have cl685 : col 38 ≠ 2 → col 15 ≠ 2 → col 27 ≠ 2 → col 23 ≠ 1 → col 14 ≠ 2 → col 22 ≠ 0 → col 35 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl495 hu a5 a6 a0
    let p1 := of_not_ne (fun hu => cl62 hu p0 a1)
    let p2 := fun hu => cl359 p1 hu
    let p3 := of_not_ne (fun hu => cl154 p2 hu a0)
    let p4 := fun hu => cl621 hu a2 p2 a6
    let p5 := fun hu => cl354 hu p3
    let p6 := of_not_ne (fun hu => cl22 a7 p4 hu)
    let p7 := of_not_ne (fun hu => cl58 hu p5 a4)
    let p8 := fun hu => cl247 p6 hu
    let p9 := fun hu => cl347 p7 hu
    cl94 p9 a3 p8
  have cl686 : col 38 = 2 → col 27 ≠ 2 → col 35 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl156 hu a0
    let p1 := fun hu => cl256 hu a0
    let p2 := fun hu => cl621 hu a1 p0 a2
    cl22 a3 p2 p1
  have cl687 : col 21 = 2 → col 9 = 0 → col 30 = 0 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl492 hu
    let p2 := fun hu => cl562 hu
    let p3 := fun hu => cl491 hu
    let p4 := fun hu => cl560 hu
    let p5 := fun hu => cl317 a1 hu
    let p6 := of_not_ne (fun hu => cl190 p5 hu p2)
    let p7 := fun hu => cl444 hu p6
    let p8 := fun hu => cl302 a1 hu
    let p9 := of_not_ne (fun hu => cl138 p8 hu p1)
    let p10 := fun hu => cl459 hu p9
    let p11 := fun hu => cl215 hu a1
    let p12 := of_not_ne (fun hu => cl10 p11 hu p0)
    let p13 := fun hu => cl222 p12 hu
    let p14 := fun hu => cl314 a1 hu
    let p15 := fun hu => cl299 a1 hu
    let p16 := fun hu => cl293 a1 hu
    let p17 := fun hu => cl284 a1 hu
    let p18 := fun hu => cl683 hu a2 a3
    let p19 := fun hu => cl371 hu a2
    let p20 := fun hu => cl251 hu a2
    let p21 := fun hu => cl238 hu a0
    let p22 := fun hu => cl397 hu a0
    let p23 := of_not_ne (fun hu => cl82 a3 hu p22)
    let p24 := fun hu => cl402 p23 hu
    let p25 := fun hu => cl405 p23 hu
    let p26 := of_not_ne (fun hu => cl126 hu p24 p3)
    let p27 := of_not_ne (fun hu => cl170 hu p25 p4)
    let p28 := fun hu => cl242 hu p26
    let p29 := fun hu => cl461 hu p27
    let p30 := fun hu => cl564 hu p28 p13
    let p31 := of_not_ne (fun hu => cl617 p28 p13 hu p21)
    let p32 := of_not_ne (fun hu => cl130 p29 p10 hu)
    let p33 := fun hu => cl569 hu p30 p13 p17
    let p34 := fun hu => cl260 p31 hu
    let p35 := of_not_ne (fun hu => cl118 p34 p33 hu)
    let p36 := fun hu => cl352 hu p35
    let p37 := fun hu => cl448 p35 hu
    let p38 := of_not_ne (fun hu => cl182 p14 hu p37)
    let p39 := fun hu => cl417 hu p38
    let p40 := fun hu => cl684 hu p32 p15 p19
    let p41 := fun hu => cl686 hu p40 p18 p20
    let p42 := of_not_ne (fun hu => cl685 p41 hu p40 p39 p36 p16 p18 p20)
    let p43 := fun hu => cl271 hu p42
    let p44 := of_not_ne (fun hu => cl623 p35 hu p7 p28 p43)
    let p45 := fun hu => cl347 p44 hu
    let p46 := fun hu => cl353 p44 hu
    let p47 := of_not_ne (fun hu => cl94 p45 p39 hu)
    let p48 := fun hu => cl621 hu p40 p46 p18
    let p49 := fun hu => cl247 hu p47
    cl22 p20 p48 p49
  have cl688 : col 9 = 0 → col 30 = 0 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl492 hu
    let p2 := fun hu => cl562 hu
    let p3 := fun hu => cl560 hu
    let p4 := fun hu => cl683 hu a1 a2
    let p5 := fun hu => cl449 a1 hu
    let p6 := fun hu => cl215 hu a0
    let p7 := fun hu => cl284 a0 hu
    let p8 := fun hu => cl302 a0 hu
    let p9 := fun hu => cl317 a0 hu
    let p10 := of_not_ne (fun hu => cl10 p6 hu p0)
    let p11 := of_not_ne (fun hu => cl138 p8 hu p1)
    let p12 := of_not_ne (fun hu => cl190 p9 hu p2)
    let p13 := fun hu => cl222 p10 hu
    let p14 := fun hu => cl459 hu p11
    let p15 := fun hu => cl408 hu p12
    let p16 := fun hu => cl444 hu p12
    let p17 := fun hu => cl687 hu a0 a1 a2
    let p18 := of_not_ne (fun hu => cl86 hu p15 p17)
    let p19 := of_not_ne (fun hu => cl570 a0 p5 p14 p17 hu)
    let p20 := fun hu => cl526 hu p19 a0 p3 p17
    let p21 := of_not_ne (fun hu => cl682 p17 a0 hu p5)
    let p22 := fun hu => cl236 hu p18
    let p23 := of_not_ne (fun hu => cl621 p19 p20 hu p4)
    let p24 := fun hu => cl271 hu p21
    let p25 := fun hu => cl564 hu p22 p13
    let p26 := fun hu => cl353 hu p23
    let p27 := fun hu => cl567 hu p25 p22 p16
    let p28 := fun hu => cl566 hu p26 p25 p13 p7
    cl30 p27 p28 p24
  have cl689 : col 5 = 1 → col 38 ≠ 2 → col 27 ≠ 2 → col 21 ≠ 2 → col 23 ≠ 2 → col 9 = 1 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl562 hu
    let p2 := fun hu => cl670 hu
    let p3 := fun hu => cl318 a5 hu
    let p4 := of_not_ne (fun hu => cl190 hu p3 p1)
    let p5 := fun hu => cl407 hu p4
    let p6 := fun hu => cl216 hu a5
    let p7 := of_not_ne (fun hu => cl10 hu p6 p0)
    let p8 := fun hu => cl221 p7 hu
    let p9 := fun hu => cl315 a5 hu
    let p10 := fun hu => cl285 a5 hu
    let p11 := fun hu => cl246 a0 hu
    let p12 := of_not_ne (fun hu => cl621 a0 a2 hu a6)
    let p13 := of_not_ne (fun hu => cl94 hu p11 a4)
    let p14 := fun hu => cl467 hu p12
    let p15 := fun hu => cl416 p13 hu
    let p16 := of_not_ne (fun hu => cl142 p14 a6 hu)
    let p17 := of_not_ne (fun hu => cl182 p15 p9 hu)
    let p18 := fun hu => cl421 hu p16
    let p19 := fun hu => cl448 hu p17
    let p20 := fun hu => cl675 p19 a3 hu a5
    let p21 := fun hu => cl679 hu p19 a3 p5 p8 p10
    let p22 := of_not_ne (fun hu => cl509 a0 p21 hu a1 p20 a4)
    let p23 := fun hu => cl498 p20 a1 p18 hu p19 p2
    let p24 := fun hu => cl267 hu p22
    let p25 := fun hu => cl351 p22 hu
    let p26 := of_not_ne (fun hu => cl178 p8 hu p23)
    let p27 := of_not_ne (fun hu => cl30 p21 p24 hu)
    let p28 := of_not_ne (fun hu => cl118 hu p25 p19)
    let p29 := fun hu => cl264 hu p26
    let p30 := fun hu => cl259 hu p27
    let p31 := fun hu => cl260 hu p28
    cl26 p31 p29 p30
  have cl690 : col 15 ≠ 2 → col 24 ≠ 2 → col 38 = 0 → col 38 ≠ 2 → col 21 ≠ 2 → col 23 ≠ 2 → col 9 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl562 hu
    let p2 := fun hu => cl670 hu
    let p3 := fun hu => cl359 hu a2
    let p4 := fun hu => cl318 a6 hu
    let p5 := of_not_ne (fun hu => cl190 hu p4 p1)
    let p6 := fun hu => cl407 hu p5
    let p7 := fun hu => cl216 hu a6
    let p8 := of_not_ne (fun hu => cl10 hu p7 p0)
    let p9 := fun hu => cl221 p8 hu
    let p10 := fun hu => cl285 a6 hu
    let p11 := of_not_ne (fun hu => cl677 hu a4 a5 a6 a0)
    let p12 := of_not_ne (fun hu => cl62 p3 hu a0)
    let p13 := fun hu => cl448 hu p11
    let p14 := fun hu => cl270 hu p12
    let p15 := fun hu => cl679 hu p13 a4 p6 p9 p10
    let p16 := fun hu => cl498 a0 a3 a1 hu p13 p2
    let p17 := of_not_ne (fun hu => cl30 p15 p14 hu)
    let p18 := of_not_ne (fun hu => cl510 a2 p15 hu a0)
    let p19 := of_not_ne (fun hu => cl178 p9 hu p16)
    let p20 := fun hu => cl259 hu p17
    let p21 := fun hu => cl351 p18 hu
    let p22 := fun hu => cl264 hu p19
    let p23 := of_not_ne (fun hu => cl118 hu p21 p13)
    let p24 := of_not_ne (fun hu => cl26 hu p22 p20)
    cl260 p24 p23
  have cl691 : col 38 = 0 → col 38 ≠ 2 → col 21 ≠ 2 → col 23 ≠ 2 → col 9 = 1 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl315 a4 hu
    let p1 := fun hu => cl353 hu a0
    let p2 := fun hu => cl467 hu a0
    let p3 := of_not_ne (fun hu => cl142 p2 a5 hu)
    let p4 := fun hu => cl421 hu p3
    let p5 := of_not_ne (fun hu => cl690 hu p4 a0 a1 a2 a3 a4)
    let p6 := of_not_ne (fun hu => cl675 hu a2 p5 a4)
    let p7 := fun hu => cl352 hu p6
    let p8 := fun hu => cl448 p6 hu
    let p9 := of_not_ne (fun hu => cl58 p1 hu p7)
    let p10 := of_not_ne (fun hu => cl182 hu p0 p8)
    let p11 := fun hu => cl348 p9 hu
    let p12 := fun hu => cl416 hu p10
    cl94 p12 p11 a3
  have cl692 : col 27 ≠ 2 → col 21 ≠ 2 → col 23 ≠ 2 → col 9 = 1 → col 35 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl562 hu
    let p2 := fun hu => cl560 hu
    let p3 := fun hu => cl318 a3 hu
    let p4 := of_not_ne (fun hu => cl190 hu p3 p1)
    let p5 := fun hu => cl407 hu p4
    let p6 := fun hu => cl303 a3 hu
    let p7 := of_not_ne (fun hu => cl138 hu p6 p0)
    let p8 := fun hu => cl458 hu p7
    let p9 := fun hu => cl309 a3 hu
    let p10 := fun hu => cl300 a3 hu
    let p11 := fun hu => cl297 a3 hu
    let p12 := fun hu => cl294 a3 hu
    let p13 := fun hu => cl291 a3 hu
    let p14 := fun hu => cl288 a3 hu
    let p15 := fun hu => cl686 hu a0 a4 a5
    let p16 := fun hu => cl689 hu p15 a0 a1 a2 a3 a4
    let p17 := fun hu => cl691 hu p15 a1 a2 a3 a4
    let p18 := of_not_ne (fun hu => cl154 p17 hu p15)
    let p19 := of_not_ne (fun hu => cl533 p17 hu p16 p8 p9 p10 p11 p12 p14 p13 p2 a1)
    let p20 := fun hu => cl354 hu p18
    let p21 := fun hu => cl271 hu p19
    let p22 := of_not_ne (fun hu => cl675 hu a1 p19 a3)
    let p23 := fun hu => cl120 hu p22
    let p24 := fun hu => cl322 hu p22
    let p25 := fun hu => cl352 hu p22
    let p26 := of_not_ne (fun hu => cl58 hu p20 p25)
    let p27 := fun hu => cl266 hu p26
    let p28 := of_not_ne (fun hu => cl30 p27 hu p21)
    let p29 := fun hu => cl258 hu p28
    let p30 := fun hu => cl273 p28 hu
    let p31 := fun hu => cl611 hu p23 p29 p24
    cl640 p5 p30 p31 a1
  have cl693 : col 30 = 0 → col 20 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl562 hu
    let p3 := fun hu => cl251 hu a0
    let p4 := fun hu => cl344 hu a0
    let p5 := fun hu => cl449 a0 hu
    let p6 := fun hu => cl683 hu a0 a1
    let p7 := fun hu => cl688 hu a0 a1
    let p8 := of_not_ne (fun hu => cl38 p7 hu p0)
    let p9 := fun hu => cl216 hu p8
    let p10 := fun hu => cl285 p8 hu
    let p11 := fun hu => cl288 p8 hu
    let p12 := fun hu => cl291 p8 hu
    let p13 := fun hu => cl294 p8 hu
    let p14 := fun hu => cl306 p8 hu
    let p15 := fun hu => cl309 p8 hu
    let p16 := fun hu => cl312 p8 hu
    let p17 := fun hu => cl315 p8 hu
    let p18 := fun hu => cl318 p8 hu
    let p19 := of_not_ne (fun hu => cl10 hu p9 p1)
    let p20 := of_not_ne (fun hu => cl54 p4 p11 hu)
    let p21 := of_not_ne (fun hu => cl146 p5 p14 hu)
    let p22 := of_not_ne (fun hu => cl190 hu p18 p2)
    let p23 := fun hu => cl221 p19 hu
    let p24 := fun hu => cl199 hu p20
    let p25 := fun hu => cl415 hu p21
    let p26 := fun hu => cl407 hu p22
    let p27 := fun hu => cl443 hu p22
    let p28 := fun hu => cl674 hu p24 p15 p12 a1
    let p29 := of_not_ne (fun hu => cl692 hu p28 p25 p8 p6 p3)
    let p30 := fun hu => cl250 hu p29
    let p31 := fun hu => cl436 p29 hu
    let p32 := of_not_ne (fun hu => cl22 p3 hu p30)
    let p33 := of_not_ne (fun hu => cl142 hu p6 p31)
    let p34 := fun hu => cl246 p32 hu
    let p35 := fun hu => cl255 p32 hu
    let p36 := fun hu => cl410 hu p33
    let p37 := fun hu => cl467 p33 hu
    let p38 := of_not_ne (fun hu => cl94 hu p34 p25)
    let p39 := fun hu => cl672 hu p27 p25 p23 p17 p16 p10 p35 p3
    let p40 := of_not_ne (fun hu => cl90 p36 p13 hu)
    let p41 := of_not_ne (fun hu => cl154 p37 p35 hu)
    let p42 := fun hu => cl347 hu p38
    let p43 := fun hu => cl416 p38 hu
    let p44 := fun hu => cl358 hu p40
    let p45 := fun hu => cl355 hu p41
    let p46 := of_not_ne (fun hu => cl182 p43 p17 hu)
    let p47 := of_not_ne (fun hu => cl62 p39 hu p44)
    let p48 := of_not_ne (fun hu => cl58 p42 hu p45)
    let p49 := fun hu => cl448 hu p46
    let p50 := fun hu => cl270 hu p47
    let p51 := fun hu => cl351 p48 hu
    let p52 := fun hu => cl679 hu p49 p28 p26 p23 p10
    let p53 := of_not_ne (fun hu => cl118 hu p51 p49)
    let p54 := of_not_ne (fun hu => cl30 p52 p50 hu)
    let p55 := fun hu => cl260 hu p53
    let p56 := fun hu => cl259 hu p54
    let p57 := of_not_ne (fun hu => cl26 p55 hu p56)
    let p58 := fun hu => cl678 hu p55 p49 p10
    let p59 := fun hu => cl264 p57 hu
    cl178 p23 p59 p58
  have cl694 : col 21 ≠ 2 → col 9 = 1 → col 15 ≠ 2 → col 38 ≠ 0 → col 30 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl560 hu
    let p2 := fun hu => cl303 a1 hu
    let p3 := of_not_ne (fun hu => cl138 hu p2 p0)
    let p4 := fun hu => cl458 hu p3
    let p5 := fun hu => cl309 a1 hu
    let p6 := fun hu => cl300 a1 hu
    let p7 := fun hu => cl297 a1 hu
    let p8 := fun hu => cl294 a1 hu
    let p9 := fun hu => cl291 a1 hu
    let p10 := fun hu => cl288 a1 hu
    let p11 := fun hu => cl554 hu a4 p4 p5 p6 p9 p10 p1 a0
    cl533 a3 a2 p11 p4 p5 p6 p7 p8 p10 p9 p1 a0
  have cl695 : col 9 = 1 → col 15 ≠ 2 → col 27 = 2 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl491 hu
    let p2 := fun hu => cl436 a2 hu
    let p3 := of_not_ne (fun hu => cl142 hu a3 p2)
    let p4 := fun hu => cl467 p3 hu
    let p5 := fun hu => cl410 hu p3
    let p6 := fun hu => cl250 hu a2
    let p7 := fun hu => cl693 hu a4
    let p8 := fun hu => cl306 a0 hu
    let p9 := fun hu => cl312 a0 hu
    let p10 := fun hu => cl315 a0 hu
    let p11 := fun hu => cl318 a0 hu
    let p12 := of_not_ne (fun hu => cl190 hu p11 p0)
    let p13 := fun hu => cl443 hu p12
    let p14 := of_not_ne (fun hu => cl694 hu a0 a1 p4 p7)
    let p15 := fun hu => cl238 hu p14
    let p16 := fun hu => cl397 hu p14
    let p17 := of_not_ne (fun hu => cl82 a4 hu p16)
    let p18 := fun hu => cl402 p17 hu
    let p19 := of_not_ne (fun hu => cl126 hu p18 p1)
    let p20 := fun hu => cl242 hu p19
    let p21 := of_not_ne (fun hu => cl18 p20 hu p15)
    let p22 := fun hu => cl240 p21 hu
    let p23 := of_not_ne (fun hu => cl114 p13 p22 hu)
    let p24 := fun hu => cl274 hu p23
    let p25 := fun hu => cl442 p23 hu
    let p26 := of_not_ne (fun hu => cl162 hu p9 p25)
    let p27 := fun hu => cl362 hu p26
    let p28 := of_not_ne (fun hu => cl62 p27 hu a1)
    let p29 := fun hu => cl270 hu p28
    let p30 := of_not_ne (fun hu => cl495 p28 p5 a3 hu)
    let p31 := of_not_ne (fun hu => cl30 hu p29 p24)
    let p32 := fun hu => cl355 hu p30
    let p33 := fun hu => cl266 p31 hu
    let p34 := of_not_ne (fun hu => cl58 p33 hu p32)
    let p35 := fun hu => cl623 hu p33 p22 p20 p24
    let p36 := fun hu => cl348 p34 hu
    let p37 := fun hu => cl351 p34 hu
    let p38 := of_not_ne (fun hu => cl118 hu p37 p35)
    let p39 := fun hu => cl446 p38 hu
    let p40 := of_not_ne (fun hu => cl182 p39 p10 hu)
    let p41 := fun hu => cl418 hu p40
    let p42 := of_not_ne (fun hu => cl94 hu p36 p41)
    let p43 := fun hu => cl245 hu p42
    let p44 := fun hu => cl413 p42 hu
    let p45 := of_not_ne (fun hu => cl22 p43 hu p6)
    let p46 := of_not_ne (fun hu => cl146 p44 p8 hu)
    let p47 := fun hu => cl252 p45 hu
    let p48 := fun hu => cl451 hu p46
    cl122 p7 p47 p48
  have cl696 : col 15 ≠ 2 → col 27 = 2 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl492 hu
    let p3 := fun hu => cl491 hu
    let p4 := fun hu => cl560 hu
    let p5 := fun hu => cl439 a1 hu
    let p6 := fun hu => cl370 hu a1
    let p7 := fun hu => cl250 hu a1
    let p8 := fun hu => cl695 hu a0 a1 a2 a3
    let p9 := of_not_ne (fun hu => cl38 hu p8 p0)
    let p10 := fun hu => cl215 hu p9
    let p11 := fun hu => cl284 p9 hu
    let p12 := fun hu => cl287 p9 hu
    let p13 := fun hu => cl299 p9 hu
    let p14 := fun hu => cl302 p9 hu
    let p15 := fun hu => cl305 p9 hu
    let p16 := fun hu => cl314 p9 hu
    let p17 := of_not_ne (fun hu => cl682 hu p9 a0 p15)
    let p18 := of_not_ne (fun hu => cl10 p10 hu p1)
    let p19 := of_not_ne (fun hu => cl138 p14 hu p2)
    let p20 := fun hu => cl238 hu p17
    let p21 := fun hu => cl397 hu p17
    let p22 := fun hu => cl222 p18 hu
    let p23 := fun hu => cl459 hu p19
    let p24 := of_not_ne (fun hu => cl82 a3 hu p21)
    let p25 := fun hu => cl402 p24 hu
    let p26 := fun hu => cl405 p24 hu
    let p27 := of_not_ne (fun hu => cl126 hu p25 p3)
    let p28 := of_not_ne (fun hu => cl170 hu p26 p4)
    let p29 := fun hu => cl242 hu p27
    let p30 := fun hu => cl281 hu p28
    let p31 := fun hu => cl461 hu p28
    let p32 := fun hu => cl564 hu p29 p22
    let p33 := of_not_ne (fun hu => cl617 p29 p22 hu p20)
    let p34 := of_not_ne (fun hu => cl130 p31 p23 hu)
    let p35 := fun hu => cl569 hu p32 p22 p11
    let p36 := fun hu => cl260 p33 hu
    let p37 := of_not_ne (fun hu => cl684 a1 p34 p13 hu)
    let p38 := of_not_ne (fun hu => cl506 p34 hu p13 p5)
    let p39 := of_not_ne (fun hu => cl118 p36 p35 hu)
    let p40 := fun hu => cl200 hu p37
    let p41 := fun hu => cl276 hu p38
    let p42 := fun hu => cl448 p39 hu
    let p43 := of_not_ne (fun hu => cl34 p30 p41 hu)
    let p44 := of_not_ne (fun hu => cl182 p16 hu p42)
    let p45 := fun hu => cl196 hu p43
    let p46 := fun hu => cl417 hu p44
    let p47 := of_not_ne (fun hu => cl2 p40 hu p45)
    let p48 := of_not_ne (fun hu => cl503 p47 hu p6 p12)
    let p49 := fun hu => cl252 hu p48
    let p50 := fun hu => cl450 p48 hu
    let p51 := of_not_ne (fun hu => cl22 hu p49 p7)
    let p52 := of_not_ne (fun hu => cl146 p15 p50 hu)
    let p53 := fun hu => cl245 p51 hu
    let p54 := fun hu => cl415 hu p52
    cl94 p53 p46 p54
  have cl697 : col 27 = 2 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl492 hu
    let p3 := fun hu => cl491 hu
    let p4 := fun hu => cl560 hu
    let p5 := fun hu => cl250 hu a0
    let p6 := fun hu => cl370 hu a0
    let p7 := fun hu => cl436 a0 hu
    let p8 := fun hu => cl439 a0 hu
    let p9 := of_not_ne (fun hu => cl142 hu a1 p7)
    let p10 := fun hu => cl410 hu p9
    let p11 := fun hu => cl467 p9 hu
    let p12 := of_not_ne (fun hu => cl696 hu a0 a1 a2)
    let p13 := fun hu => cl358 p12 hu
    let p14 := fun hu => cl361 p12 hu
    let p15 := of_not_ne (fun hu => cl90 p10 hu p13)
    let p16 := of_not_ne (fun hu => cl154 p11 hu p14)
    let p17 := fun hu => cl294 hu p15
    let p18 := fun hu => cl255 hu p16
    let p19 := of_not_ne (fun hu => cl38 hu p17 p0)
    let p20 := of_not_ne (fun hu => cl22 hu p18 p5)
    let p21 := fun hu => cl215 hu p19
    let p22 := fun hu => cl284 p19 hu
    let p23 := fun hu => cl287 p19 hu
    let p24 := fun hu => cl299 p19 hu
    let p25 := fun hu => cl302 p19 hu
    let p26 := fun hu => cl305 p19 hu
    let p27 := fun hu => cl314 p19 hu
    let p28 := fun hu => cl245 p20 hu
    let p29 := of_not_ne (fun hu => cl10 p21 hu p1)
    let p30 := of_not_ne (fun hu => cl138 p25 hu p2)
    let p31 := fun hu => cl222 p29 hu
    let p32 := fun hu => cl459 hu p30
    let p33 := of_not_ne (fun hu => cl570 p19 p26 p32 hu p18)
    let p34 := fun hu => cl238 hu p33
    let p35 := fun hu => cl397 hu p33
    let p36 := of_not_ne (fun hu => cl82 a2 hu p35)
    let p37 := fun hu => cl402 p36 hu
    let p38 := fun hu => cl405 p36 hu
    let p39 := of_not_ne (fun hu => cl126 hu p37 p3)
    let p40 := of_not_ne (fun hu => cl170 hu p38 p4)
    let p41 := fun hu => cl242 hu p39
    let p42 := fun hu => cl281 hu p40
    let p43 := fun hu => cl461 hu p40
    let p44 := fun hu => cl564 hu p41 p31
    let p45 := of_not_ne (fun hu => cl617 p41 p31 hu p34)
    let p46 := of_not_ne (fun hu => cl130 p43 p32 hu)
    let p47 := fun hu => cl569 hu p44 p31 p22
    let p48 := fun hu => cl260 p45 hu
    let p49 := of_not_ne (fun hu => cl684 a0 p46 p24 hu)
    let p50 := of_not_ne (fun hu => cl506 p46 hu p24 p8)
    let p51 := of_not_ne (fun hu => cl118 p48 p47 hu)
    let p52 := fun hu => cl200 hu p49
    let p53 := fun hu => cl276 hu p50
    let p54 := fun hu => cl448 p51 hu
    let p55 := of_not_ne (fun hu => cl34 p42 p53 hu)
    let p56 := of_not_ne (fun hu => cl182 p27 hu p54)
    let p57 := fun hu => cl196 hu p55
    let p58 := fun hu => cl417 hu p56
    let p59 := of_not_ne (fun hu => cl2 p52 hu p57)
    let p60 := of_not_ne (fun hu => cl94 p28 p58 hu)
    let p61 := of_not_ne (fun hu => cl503 p59 hu p6 p23)
    let p62 := fun hu => cl415 p60 hu
    let p63 := fun hu => cl450 p61 hu
    cl146 p26 p63 p62
  have cl698 : col 21 = 2 → col 28 ≠ 1 → col 32 ≠ 1 → col 44 ≠ 1 → col 45 ≠ 0 → col 36 ≠ 0 → col 13 ≠ 0 → col 10 ≠ 0 → col 7 ≠ 2 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl560 hu
    let p2 := fun hu => cl697 hu a9 a10
    let p3 := fun hu => cl693 hu a10
    let p4 := fun hu => cl238 hu a0
    let p5 := fun hu => cl397 hu a0
    let p6 := of_not_ne (fun hu => cl82 a10 hu p5)
    let p7 := fun hu => cl402 p6 hu
    let p8 := fun hu => cl405 p6 hu
    let p9 := of_not_ne (fun hu => cl126 hu p7 p0)
    let p10 := of_not_ne (fun hu => cl170 hu p8 p1)
    let p11 := fun hu => cl242 hu p9
    let p12 := fun hu => cl281 hu p10
    let p13 := fun hu => cl461 hu p10
    let p14 := fun hu => cl564 hu p11 a3
    let p15 := of_not_ne (fun hu => cl617 p11 a3 hu p4)
    let p16 := of_not_ne (fun hu => cl130 p13 a2 hu)
    let p17 := fun hu => cl569 hu p14 a3 a7
    let p18 := fun hu => cl567 hu p14 p11 a1
    let p19 := fun hu => cl260 p15 hu
    let p20 := fun hu => cl382 hu p16
    let p21 := of_not_ne (fun hu => cl30 p18 hu a8)
    let p22 := of_not_ne (fun hu => cl118 p19 p17 hu)
    let p23 := of_not_ne (fun hu => cl566 p21 hu p14 a3 a7)
    let p24 := fun hu => cl448 p22 hu
    let p25 := fun hu => cl347 p23 hu
    let p26 := fun hu => cl353 p23 hu
    let p27 := of_not_ne (fun hu => cl182 a4 hu p24)
    let p28 := fun hu => cl621 hu p2 p26 a9
    let p29 := fun hu => cl417 hu p27
    let p30 := of_not_ne (fun hu => cl94 p25 p29 hu)
    let p31 := fun hu => cl247 hu p30
    let p32 := fun hu => cl415 p30 hu
    let p33 := of_not_ne (fun hu => cl22 hu p28 p31)
    let p34 := of_not_ne (fun hu => cl146 a5 hu p32)
    let p35 := fun hu => cl248 p33 hu
    let p36 := fun hu => cl450 hu p34
    let p37 := of_not_ne (fun hu => cl110 p35 hu p2)
    let p38 := of_not_ne (fun hu => cl122 p3 p36 hu)
    let p39 := fun hu => cl369 hu p37
    let p40 := fun hu => cl373 hu p38
    let p41 := of_not_ne (fun hu => cl66 hu p39 p40)
    let p42 := fun hu => cl503 hu p36 p40 a6
    let p43 := fun hu => cl200 hu p41
    let p44 := fun hu => cl365 p41 hu
    let p45 := of_not_ne (fun hu => cl2 p43 p42 hu)
    let p46 := of_not_ne (fun hu => cl74 p44 hu p20)
    let p47 := fun hu => cl196 p45 hu
    let p48 := fun hu => cl276 hu p46
    cl34 p12 p48 p47
  have cl699 : col 9 = 0 → col 15 = 2 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl492 hu
    let p2 := fun hu => cl562 hu
    let p3 := fun hu => cl364 a1 hu
    let p4 := fun hu => cl271 hu a1
    let p5 := fun hu => cl697 hu a2 a3
    let p6 := fun hu => cl215 hu a0
    let p7 := fun hu => cl284 a0 hu
    let p8 := fun hu => cl287 a0 hu
    let p9 := fun hu => cl302 a0 hu
    let p10 := fun hu => cl305 a0 hu
    let p11 := fun hu => cl311 a0 hu
    let p12 := fun hu => cl314 a0 hu
    let p13 := fun hu => cl317 a0 hu
    let p14 := of_not_ne (fun hu => cl10 p6 hu p0)
    let p15 := of_not_ne (fun hu => cl138 p9 hu p1)
    let p16 := of_not_ne (fun hu => cl162 p11 hu p3)
    let p17 := of_not_ne (fun hu => cl190 p13 hu p2)
    let p18 := fun hu => cl222 p14 hu
    let p19 := fun hu => cl459 hu p15
    let p20 := fun hu => cl441 hu p16
    let p21 := fun hu => cl408 hu p17
    let p22 := fun hu => cl698 hu p20 p19 p18 p12 p10 p8 p7 p4 a2 a3
    let p23 := of_not_ne (fun hu => cl86 hu p21 p22)
    let p24 := of_not_ne (fun hu => cl570 a0 p10 p19 p22 hu)
    let p25 := fun hu => cl236 hu p23
    let p26 := of_not_ne (fun hu => cl621 p24 p5 hu a2)
    let p27 := fun hu => cl564 hu p25 p18
    let p28 := fun hu => cl353 hu p26
    let p29 := fun hu => cl567 hu p27 p25 p20
    let p30 := fun hu => cl566 hu p28 p27 p18 p7
    cl30 p29 p30 p4
  have cl700 : col 7 = 1 → col 10 ≠ 2 → col 29 ≠ 0 → col 21 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl258 hu a0
    let p1 := fun hu => cl273 a0 hu
    let p2 := fun hu => cl611 hu a2 p0 a1
    cl640 a4 p1 p2 a3
  have cl701 : col 21 ≠ 2 → col 9 = 1 → col 15 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl560 hu
    let p2 := fun hu => cl318 a1 hu
    let p3 := of_not_ne (fun hu => cl190 hu p2 p0)
    let p4 := fun hu => cl407 hu p3
    let p5 := fun hu => cl271 hu a2
    let p6 := of_not_ne (fun hu => cl675 hu a0 a2 a1)
    let p7 := fun hu => cl120 hu p6
    let p8 := fun hu => cl262 hu p6
    let p9 := fun hu => cl322 hu p6
    let p10 := fun hu => cl448 p6 hu
    let p11 := fun hu => cl700 hu p9 p7 a0 p4
    let p12 := of_not_ne (fun hu => cl30 hu p11 p5)
    let p13 := fun hu => cl257 hu p12
    let p14 := fun hu => cl266 p12 hu
    let p15 := of_not_ne (fun hu => cl26 p13 hu p8)
    let p16 := of_not_ne (fun hu => cl555 a1 hu p14 p13 p10 p1 a0)
    cl264 p15 p16
  have cl702 : col 16 = 0 → col 18 ≠ 1 → col 43 ≠ 0 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl365 a0 hu
    let p1 := fun hu => cl368 a0 hu
    let p2 := of_not_ne (fun hu => cl74 p0 a1 hu)
    let p3 := of_not_ne (fun hu => cl110 p1 hu a3)
    let p4 := fun hu => cl385 p2 hu
    let p5 := fun hu => cl438 p3 hu
    cl174 a2 p5 p4
  have cl703 : col 15 = 2 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl491 hu
    let p2 := fun hu => cl560 hu
    let p3 := fun hu => cl697 hu a1 a2
    let p4 := fun hu => cl693 hu a2
    let p5 := fun hu => cl271 hu a0
    let p6 := fun hu => cl358 a0 hu
    let p7 := fun hu => cl699 hu a0 a1 a2
    let p8 := of_not_ne (fun hu => cl38 p7 hu p0)
    let p9 := fun hu => cl291 p8 hu
    let p10 := fun hu => cl294 p8 hu
    let p11 := fun hu => cl297 p8 hu
    let p12 := fun hu => cl306 p8 hu
    let p13 := fun hu => cl309 p8 hu
    let p14 := fun hu => cl315 p8 hu
    let p15 := of_not_ne (fun hu => cl90 hu p10 p6)
    let p16 := fun hu => cl410 p15 hu
    let p17 := of_not_ne (fun hu => cl142 p16 a1 hu)
    let p18 := fun hu => cl421 hu p17
    let p19 := of_not_ne (fun hu => cl98 hu p11 p18)
    let p20 := fun hu => cl422 p19 hu
    let p21 := of_not_ne (fun hu => cl701 hu p8 a0)
    let p22 := fun hu => cl238 hu p21
    let p23 := fun hu => cl397 hu p21
    let p24 := of_not_ne (fun hu => cl674 p21 hu p13 p9 a2)
    let p25 := of_not_ne (fun hu => cl82 a2 hu p23)
    let p26 := fun hu => cl196 p24 hu
    let p27 := fun hu => cl202 p24 hu
    let p28 := fun hu => cl402 p25 hu
    let p29 := fun hu => cl405 p25 hu
    let p30 := of_not_ne (fun hu => cl126 hu p28 p1)
    let p31 := of_not_ne (fun hu => cl170 hu p29 p2)
    let p32 := fun hu => cl242 hu p30
    let p33 := fun hu => cl281 hu p31
    let p34 := of_not_ne (fun hu => cl18 p32 hu p22)
    let p35 := of_not_ne (fun hu => cl34 p33 hu p26)
    let p36 := fun hu => cl240 p34 hu
    let p37 := fun hu => cl276 p35 hu
    let p38 := fun hu => cl702 hu p37 p20 p3
    let p39 := of_not_ne (fun hu => cl66 p38 hu p27)
    let p40 := fun hu => cl369 p39 hu
    let p41 := fun hu => cl372 p39 hu
    let p42 := of_not_ne (fun hu => cl110 hu p40 p3)
    let p43 := of_not_ne (fun hu => cl122 p4 p41 hu)
    let p44 := fun hu => cl248 hu p42
    let p45 := fun hu => cl253 hu p43
    let p46 := fun hu => cl451 p43 hu
    let p47 := of_not_ne (fun hu => cl22 p44 hu p45)
    let p48 := of_not_ne (fun hu => cl146 hu p12 p46)
    let p49 := fun hu => cl246 p47 hu
    let p50 := of_not_ne (fun hu => cl621 p47 p3 hu a1)
    let p51 := fun hu => cl413 hu p48
    let p52 := of_not_ne (fun hu => cl94 p51 p49 hu)
    let p53 := fun hu => cl418 p52 hu
    let p54 := of_not_ne (fun hu => cl182 hu p14 p53)
    let p55 := fun hu => cl446 hu p54
    let p56 := fun hu => cl353 hu p50
    cl637 p56 p49 p36 p55 p32 p5 p53
  have cl704 : col 16 = 1 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl492 hu
    let p2 := fun hu => cl562 hu
    let p3 := fun hu => cl560 hu
    let p4 := fun hu => cl491 hu
    let p5 := fun hu => cl703 hu a1 a2
    let p6 := fun hu => cl697 hu a1 a2
    let p7 := fun hu => cl693 hu a2
    let p8 := fun hu => cl369 a0 hu
    let p9 := fun hu => cl372 a0 hu
    let p10 := of_not_ne (fun hu => cl110 hu p8 p6)
    let p11 := of_not_ne (fun hu => cl122 p7 p9 hu)
    let p12 := fun hu => cl248 hu p10
    let p13 := fun hu => cl253 hu p11
    let p14 := fun hu => cl346 hu p11
    let p15 := fun hu => cl451 p11 hu
    let p16 := fun hu => cl686 hu p6 a1 p12
    let p17 := of_not_ne (fun hu => cl22 p12 hu p13)
    let p18 := fun hu => cl246 p17 hu
    let p19 := of_not_ne (fun hu => cl621 p17 p6 hu a1)
    let p20 := fun hu => cl353 hu p19
    let p21 := fun hu => cl359 hu p19
    let p22 := of_not_ne (fun hu => cl62 p21 hu p5)
    let p23 := of_not_ne (fun hu => cl495 p22 hu a1 p16)
    let p24 := fun hu => cl293 hu p23
    let p25 := of_not_ne (fun hu => cl38 p24 hu p0)
    let p26 := fun hu => cl288 p25 hu
    let p27 := fun hu => cl291 p25 hu
    let p28 := fun hu => cl303 p25 hu
    let p29 := fun hu => cl306 p25 hu
    let p30 := fun hu => cl309 p25 hu
    let p31 := fun hu => cl315 p25 hu
    let p32 := fun hu => cl318 p25 hu
    let p33 := of_not_ne (fun hu => cl54 hu p26 p14)
    let p34 := of_not_ne (fun hu => cl138 hu p28 p1)
    let p35 := of_not_ne (fun hu => cl146 hu p29 p15)
    let p36 := of_not_ne (fun hu => cl190 hu p32 p2)
    let p37 := fun hu => cl197 hu p33
    let p38 := fun hu => cl458 hu p34
    let p39 := fun hu => cl413 hu p35
    let p40 := fun hu => cl443 hu p36
    let p41 := of_not_ne (fun hu => cl541 a0 p37 p38 p30 p27 p3 hu)
    let p42 := of_not_ne (fun hu => cl94 p39 p18 hu)
    let p43 := fun hu => cl238 hu p41
    let p44 := fun hu => cl397 hu p41
    let p45 := fun hu => cl349 hu p42
    let p46 := fun hu => cl418 p42 hu
    let p47 := of_not_ne (fun hu => cl82 a2 hu p44)
    let p48 := of_not_ne (fun hu => cl58 p20 hu p45)
    let p49 := of_not_ne (fun hu => cl182 hu p31 p46)
    let p50 := fun hu => cl402 p47 hu
    let p51 := fun hu => cl351 p48 hu
    let p52 := fun hu => cl446 hu p49
    let p53 := of_not_ne (fun hu => cl126 hu p50 p4)
    let p54 := of_not_ne (fun hu => cl118 p52 p51 hu)
    let p55 := fun hu => cl242 hu p53
    let p56 := of_not_ne (fun hu => cl18 p55 hu p43)
    let p57 := fun hu => cl240 p56 hu
    let p58 := of_not_ne (fun hu => cl114 p40 p57 hu)
    let p59 := of_not_ne (fun hu => cl623 p54 p20 p57 p55 hu)
    cl274 p59 p58
  have cl705 : col 7 = 2 → col 28 ≠ 1 → col 44 ≠ 0 → col 27 = 0 → col 15 ≠ 2 → col 27 ≠ 2 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl670 hu
    let p3 := fun hu => cl434 a3 hu
    let p4 := of_not_ne (fun hu => cl142 p3 a6 hu)
    let p5 := fun hu => cl421 hu p4
    let p6 := fun hu => cl248 hu a3
    let p7 := fun hu => cl686 hu a5 a6 p6
    let p8 := fun hu => cl268 a0 hu
    let p9 := fun hu => cl274 a0 hu
    let p10 := of_not_ne (fun hu => cl114 hu a1 p9)
    let p11 := fun hu => cl443 p10 hu
    let p12 := of_not_ne (fun hu => cl190 p11 hu p0)
    let p13 := fun hu => cl318 hu p12
    let p14 := of_not_ne (fun hu => cl38 hu p13 p2)
    let p15 := fun hu => cl215 hu p14
    let p16 := fun hu => cl293 p14 hu
    let p17 := fun hu => cl314 p14 hu
    let p18 := of_not_ne (fun hu => cl10 p15 hu p1)
    let p19 := of_not_ne (fun hu => cl685 p7 a4 a5 hu p8 p16 a6 p6)
    let p20 := fun hu => cl222 p18 hu
    let p21 := fun hu => cl417 p19 hu
    let p22 := of_not_ne (fun hu => cl178 a2 p20 hu)
    let p23 := of_not_ne (fun hu => cl182 p17 p21 hu)
    let p24 := of_not_ne (fun hu => cl498 a4 p7 p5 p22 hu p2)
    cl448 p24 p23
  have cl706 : col 9 = 0 → col 7 ≠ 2 → col 21 = 2 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl492 hu
    let p3 := fun hu => cl397 hu a2
    let p4 := of_not_ne (fun hu => cl82 a4 hu p3)
    let p5 := fun hu => cl402 p4 hu
    let p6 := of_not_ne (fun hu => cl126 hu p5 p0)
    let p7 := fun hu => cl242 hu p6
    let p8 := fun hu => cl238 hu a2
    let p9 := of_not_ne (fun hu => cl18 p7 hu p8)
    let p10 := fun hu => cl240 p9 hu
    let p11 := fun hu => cl215 hu a0
    let p12 := fun hu => cl284 a0 hu
    let p13 := fun hu => cl287 a0 hu
    let p14 := fun hu => cl302 a0 hu
    let p15 := fun hu => cl305 a0 hu
    let p16 := fun hu => cl314 a0 hu
    let p17 := of_not_ne (fun hu => cl10 p11 hu p1)
    let p18 := of_not_ne (fun hu => cl138 p14 hu p2)
    let p19 := fun hu => cl222 p17 hu
    let p20 := fun hu => cl459 hu p18
    cl698 a2 p10 p20 p19 p16 p15 p13 p12 a1 a3 a4
  have cl707 : col 21 = 2 → col 27 = 0 → col 0 ≠ 2 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl670 hu
    let p2 := fun hu => cl703 hu a3 a4
    let p3 := fun hu => cl697 hu a3 a4
    let p4 := fun hu => cl238 hu a0
    let p5 := fun hu => cl397 hu a0
    let p6 := of_not_ne (fun hu => cl82 a4 hu p5)
    let p7 := fun hu => cl402 p6 hu
    let p8 := of_not_ne (fun hu => cl126 hu p7 p0)
    let p9 := fun hu => cl242 hu p8
    let p10 := fun hu => cl455 p8 hu
    let p11 := of_not_ne (fun hu => cl18 p9 hu p4)
    let p12 := fun hu => cl240 p11 hu
    let p13 := fun hu => cl705 hu p12 p10 a1 p2 p3 a3
    let p14 := fun hu => cl706 hu p13 a0 a3 a4
    let p15 := of_not_ne (fun hu => cl38 p14 hu p1)
    let p16 := fun hu => cl291 p15 hu
    let p17 := fun hu => cl309 p15 hu
    cl674 a0 a2 p17 p16 a4
  have cl708 : col 27 = 0 → col 0 ≠ 2 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl704 hu a2 a3
    let p2 := fun hu => cl697 hu a2 a3
    let p3 := fun hu => cl693 hu a3
    let p4 := fun hu => cl626 hu p2 p3 p1
    let p5 := fun hu => cl703 hu a2 a3
    let p6 := fun hu => cl248 hu a0
    let p7 := of_not_ne (fun hu => cl22 p6 p4 hu)
    let p8 := fun hu => cl247 p7 hu
    let p9 := fun hu => cl707 hu a0 a1 a2 a3
    let p10 := fun hu => cl692 p2 p9 p8 hu a2 p6
    let p11 := of_not_ne (fun hu => cl38 hu p10 p0)
    let p12 := fun hu => cl305 p11 hu
    cl682 p9 p11 p5 p12
  have cl709 : col 9 = 0 → col 36 ≠ 1 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl562 hu
    let p2 := fun hu => cl703 hu a2 a3
    let p3 := fun hu => cl697 hu a2 a3
    let p4 := fun hu => cl215 hu a0
    let p5 := fun hu => cl284 a0 hu
    let p6 := fun hu => cl293 a0 hu
    let p7 := fun hu => cl305 a0 hu
    let p8 := fun hu => cl314 a0 hu
    let p9 := fun hu => cl317 a0 hu
    let p10 := of_not_ne (fun hu => cl10 p4 hu p0)
    let p11 := of_not_ne (fun hu => cl146 p7 a1 hu)
    let p12 := of_not_ne (fun hu => cl682 hu a0 p2 p7)
    let p13 := of_not_ne (fun hu => cl190 p9 hu p1)
    let p14 := fun hu => cl222 p10 hu
    let p15 := fun hu => cl415 hu p11
    let p16 := fun hu => cl238 hu p12
    let p17 := of_not_ne (fun hu => cl706 a0 hu p12 a2 a3)
    let p18 := fun hu => cl444 hu p13
    let p19 := fun hu => cl259 hu p17
    let p20 := fun hu => cl268 p17 hu
    let p21 := fun hu => cl274 p17 hu
    let p22 := fun hu => cl569 hu p19 p14 p5
    let p23 := of_not_ne (fun hu => cl114 hu p18 p21)
    let p24 := fun hu => cl239 hu p23
    let p25 := of_not_ne (fun hu => cl617 p24 p14 hu p16)
    let p26 := fun hu => cl260 p25 hu
    let p27 := of_not_ne (fun hu => cl118 p26 p22 hu)
    let p28 := fun hu => cl448 p27 hu
    let p29 := of_not_ne (fun hu => cl182 p8 hu p28)
    let p30 := fun hu => cl417 hu p29
    let p31 := of_not_ne (fun hu => cl94 hu p30 p15)
    let p32 := fun hu => cl245 hu p31
    let p33 := fun hu => cl686 hu p3 a2 p32
    cl685 p33 p2 p3 p30 p20 p6 a2 p32
  have cl710 : col 16 = 2 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl704 hu a1 a2
    let p2 := fun hu => cl697 hu a1 a2
    let p3 := fun hu => cl693 hu a2
    let p4 := fun hu => cl626 hu p2 p3 p1
    let p5 := fun hu => cl703 hu a1 a2
    let p6 := fun hu => cl202 hu a0
    let p7 := fun hu => cl373 a0 hu
    let p8 := of_not_ne (fun hu => cl122 p3 hu p7)
    let p9 := fun hu => cl450 p8 hu
    let p10 := fun hu => cl709 hu p9 a1 a2
    let p11 := of_not_ne (fun hu => cl38 p10 hu p0)
    let p12 := fun hu => cl291 p11 hu
    let p13 := fun hu => cl309 p11 hu
    let p14 := fun hu => cl674 hu p6 p13 p12 a2
    let p15 := of_not_ne (fun hu => cl694 p14 p11 p5 hu p3)
    let p16 := fun hu => cl156 p15 hu
    let p17 := fun hu => cl254 hu p15
    let p18 := of_not_ne (fun hu => cl691 p15 p16 p14 hu p11 a1)
    let p19 := of_not_ne (fun hu => cl22 p17 p4 hu)
    cl247 p19 p18
  have cl711 : col 21 ≠ 2 → col 9 = 1 → col 5 ≠ 1 → col 15 ≠ 2 → col 35 ≠ 1 → col 30 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl694 a0 a1 a3 hu a5)
    let p1 := fun hu => cl156 p0 hu
    let p2 := fun hu => cl254 hu p0
    let p3 := of_not_ne (fun hu => cl691 p0 p1 a0 hu a1 a4)
    let p4 := of_not_ne (fun hu => cl22 p2 a2 hu)
    cl247 p4 p3
  have cl712 : col 9 = 1 → col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl491 hu
    let p2 := fun hu => cl560 hu
    let p3 := fun hu => cl710 hu a1 a2
    let p4 := fun hu => cl704 hu a1 a2
    let p5 := of_not_ne (fun hu => cl66 hu p4 p3)
    let p6 := fun hu => cl697 hu a1 a2
    let p7 := fun hu => cl693 hu a2
    let p8 := fun hu => cl626 hu p6 p7 p4
    let p9 := fun hu => cl703 hu a1 a2
    let p10 := fun hu => cl291 a0 hu
    let p11 := fun hu => cl297 a0 hu
    let p12 := fun hu => cl309 a0 hu
    let p13 := fun hu => cl312 a0 hu
    let p14 := fun hu => cl315 a0 hu
    let p15 := fun hu => cl318 a0 hu
    let p16 := of_not_ne (fun hu => cl190 hu p15 p0)
    let p17 := fun hu => cl443 hu p16
    let p18 := of_not_ne (fun hu => cl711 hu a0 p8 p9 a1 p7)
    let p19 := fun hu => cl238 hu p18
    let p20 := fun hu => cl397 hu p18
    let p21 := of_not_ne (fun hu => cl674 p18 hu p12 p10 a2)
    let p22 := of_not_ne (fun hu => cl82 a2 hu p20)
    let p23 := fun hu => cl196 p21 hu
    let p24 := fun hu => cl402 p22 hu
    let p25 := fun hu => cl405 p22 hu
    let p26 := of_not_ne (fun hu => cl126 hu p24 p1)
    let p27 := of_not_ne (fun hu => cl170 hu p25 p2)
    let p28 := fun hu => cl242 hu p26
    let p29 := fun hu => cl281 hu p27
    let p30 := of_not_ne (fun hu => cl18 p28 hu p19)
    let p31 := of_not_ne (fun hu => cl34 p29 hu p23)
    let p32 := fun hu => cl240 p30 hu
    let p33 := fun hu => cl276 p31 hu
    let p34 := of_not_ne (fun hu => cl114 p17 p32 hu)
    let p35 := of_not_ne (fun hu => cl702 p5 p33 hu p6)
    let p36 := fun hu => cl274 hu p34
    let p37 := fun hu => cl442 p34 hu
    let p38 := fun hu => cl422 hu p35
    let p39 := of_not_ne (fun hu => cl162 hu p13 p37)
    let p40 := of_not_ne (fun hu => cl98 p38 p11 hu)
    let p41 := fun hu => cl362 hu p39
    let p42 := fun hu => cl421 p40 hu
    let p43 := of_not_ne (fun hu => cl62 p41 hu p9)
    let p44 := of_not_ne (fun hu => cl142 hu a1 p42)
    let p45 := fun hu => cl270 hu p43
    let p46 := fun hu => cl410 hu p44
    let p47 := of_not_ne (fun hu => cl30 hu p45 p36)
    let p48 := of_not_ne (fun hu => cl495 p43 p46 a1 hu)
    let p49 := fun hu => cl266 p47 hu
    let p50 := fun hu => cl355 hu p48
    let p51 := of_not_ne (fun hu => cl686 p48 p6 a1 hu)
    let p52 := fun hu => cl623 hu p49 p32 p28 p36
    let p53 := of_not_ne (fun hu => cl58 p49 hu p50)
    let p54 := fun hu => cl245 p51 hu
    let p55 := fun hu => cl348 p53 hu
    let p56 := fun hu => cl351 p53 hu
    let p57 := of_not_ne (fun hu => cl94 p54 p55 hu)
    let p58 := of_not_ne (fun hu => cl118 hu p56 p52)
    let p59 := fun hu => cl418 p57 hu
    let p60 := fun hu => cl446 p58 hu
    cl182 p60 p14 p59
  have cl713 : col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl492 hu
    let p2 := fun hu => cl670 hu
    let p3 := fun hu => cl703 hu a0 a1
    let p4 := fun hu => cl704 hu a0 a1
    let p5 := fun hu => cl710 hu a0 a1
    let p6 := of_not_ne (fun hu => cl66 hu p4 p5)
    let p7 := fun hu => cl200 hu p6
    let p8 := fun hu => cl365 p6 hu
    let p9 := fun hu => cl712 hu a0 a1
    let p10 := of_not_ne (fun hu => cl38 hu p9 p2)
    let p11 := fun hu => cl287 p10 hu
    let p12 := fun hu => cl302 p10 hu
    let p13 := fun hu => cl305 p10 hu
    let p14 := of_not_ne (fun hu => cl709 p10 hu a0 a1)
    let p15 := of_not_ne (fun hu => cl138 p12 hu p1)
    let p16 := of_not_ne (fun hu => cl682 hu p10 p3 p13)
    let p17 := fun hu => cl450 hu p14
    let p18 := fun hu => cl459 hu p15
    let p19 := fun hu => cl397 hu p16
    let p20 := fun hu => cl503 hu p17 p5 p11
    let p21 := of_not_ne (fun hu => cl82 a1 hu p19)
    let p22 := of_not_ne (fun hu => cl2 p7 p20 hu)
    let p23 := fun hu => cl405 p21 hu
    let p24 := fun hu => cl196 p22 hu
    let p25 := of_not_ne (fun hu => cl170 hu p23 p0)
    let p26 := fun hu => cl281 hu p25
    let p27 := fun hu => cl461 hu p25
    let p28 := of_not_ne (fun hu => cl34 p26 hu p24)
    let p29 := of_not_ne (fun hu => cl130 p27 p18 hu)
    let p30 := fun hu => cl276 p28 hu
    let p31 := fun hu => cl382 hu p29
    cl74 p8 p30 p31
  have cl714 : col 35 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 =>
    cl713 a0 a1
  have cl715 : col 9 = 0 → col 15 ≠ 2 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl492 hu
    let p2 := fun hu => cl491 hu
    let p3 := fun hu => cl560 hu
    let p4 := of_not_ne (fun hu => cl714 hu a2)
    let p5 := fun hu => cl435 hu p4
    let p6 := fun hu => cl420 hu p4
    let p7 := fun hu => cl215 hu a0
    let p8 := fun hu => cl284 a0 hu
    let p9 := fun hu => cl287 a0 hu
    let p10 := fun hu => cl296 a0 hu
    let p11 := fun hu => cl299 a0 hu
    let p12 := fun hu => cl302 a0 hu
    let p13 := fun hu => cl305 a0 hu
    let p14 := fun hu => cl314 a0 hu
    let p15 := of_not_ne (fun hu => cl10 p7 hu p0)
    let p16 := of_not_ne (fun hu => cl98 p10 p6 hu)
    let p17 := of_not_ne (fun hu => cl138 p12 hu p1)
    let p18 := of_not_ne (fun hu => cl682 hu a0 a1 p13)
    let p19 := fun hu => cl222 p15 hu
    let p20 := fun hu => cl424 p16 hu
    let p21 := fun hu => cl459 hu p17
    let p22 := fun hu => cl238 hu p18
    let p23 := fun hu => cl397 hu p18
    let p24 := of_not_ne (fun hu => cl82 a2 hu p23)
    let p25 := fun hu => cl402 p24 hu
    let p26 := fun hu => cl405 p24 hu
    let p27 := of_not_ne (fun hu => cl126 hu p25 p2)
    let p28 := of_not_ne (fun hu => cl170 hu p26 p3)
    let p29 := fun hu => cl242 hu p27
    let p30 := fun hu => cl281 hu p28
    let p31 := fun hu => cl461 hu p28
    let p32 := fun hu => cl564 hu p29 p19
    let p33 := of_not_ne (fun hu => cl617 p29 p19 hu p22)
    let p34 := of_not_ne (fun hu => cl130 p31 p21 hu)
    let p35 := fun hu => cl569 hu p32 p19 p8
    let p36 := fun hu => cl260 p33 hu
    let p37 := of_not_ne (fun hu => cl506 p34 hu p11 p20)
    let p38 := of_not_ne (fun hu => cl118 p36 p35 hu)
    let p39 := fun hu => cl276 hu p37
    let p40 := fun hu => cl384 p37 hu
    let p41 := fun hu => cl448 p38 hu
    let p42 := of_not_ne (fun hu => cl34 p30 p39 hu)
    let p43 := of_not_ne (fun hu => cl174 hu p40 p20)
    let p44 := of_not_ne (fun hu => cl182 p14 hu p41)
    let p45 := fun hu => cl196 hu p42
    let p46 := fun hu => cl437 hu p43
    let p47 := fun hu => cl417 hu p44
    let p48 := of_not_ne (fun hu => cl110 p46 p5 hu)
    let p49 := fun hu => cl250 hu p48
    let p50 := fun hu => cl370 hu p48
    let p51 := of_not_ne (fun hu => cl684 p48 p34 p11 hu)
    let p52 := fun hu => cl200 hu p51
    let p53 := of_not_ne (fun hu => cl2 p52 hu p45)
    let p54 := of_not_ne (fun hu => cl503 p53 hu p50 p9)
    let p55 := fun hu => cl252 hu p54
    let p56 := fun hu => cl450 p54 hu
    let p57 := of_not_ne (fun hu => cl22 hu p55 p49)
    let p58 := of_not_ne (fun hu => cl146 p13 p56 hu)
    let p59 := fun hu => cl245 p57 hu
    let p60 := fun hu => cl415 hu p58
    cl94 p59 p47 p60
  have cl716 : col 5 = 0 → col 29 ≠ 2 → col 14 ≠ 0 → col 45 ≠ 1 → col 38 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl245 a0 hu
    let p1 := fun hu => cl254 a0 hu
    let p2 := of_not_ne (fun hu => cl154 p1 a4 hu)
    let p3 := fun hu => cl355 hu p2
    let p4 := of_not_ne (fun hu => cl58 a2 hu p3)
    let p5 := fun hu => cl348 p4 hu
    let p6 := fun hu => cl351 p4 hu
    let p7 := of_not_ne (fun hu => cl94 p0 p5 hu)
    let p8 := of_not_ne (fun hu => cl118 hu p6 a1)
    let p9 := fun hu => cl418 p7 hu
    let p10 := fun hu => cl446 p8 hu
    cl182 p10 a3 p9
  have cl717 : col 5 = 1 → col 14 ≠ 0 → col 28 ≠ 1 → col 4 ≠ 0 → col 9 = 1 → col 30 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl318 a4 hu
    let p2 := of_not_ne (fun hu => cl190 hu p1 p0)
    let p3 := fun hu => cl443 hu p2
    let p4 := of_not_ne (fun hu => cl114 p3 a2 hu)
    let p5 := fun hu => cl274 hu p4
    let p6 := fun hu => cl315 a4 hu
    let p7 := fun hu => cl306 a4 hu
    let p8 := fun hu => cl246 a0 hu
    let p9 := fun hu => cl252 a0 hu
    let p10 := of_not_ne (fun hu => cl122 a5 p9 hu)
    let p11 := fun hu => cl451 p10 hu
    let p12 := of_not_ne (fun hu => cl146 hu p7 p11)
    let p13 := fun hu => cl413 hu p12
    let p14 := of_not_ne (fun hu => cl94 p13 p8 hu)
    let p15 := fun hu => cl418 p14 hu
    let p16 := of_not_ne (fun hu => cl182 hu p6 p15)
    let p17 := of_not_ne (fun hu => cl637 a1 p8 a2 hu a3 p5 p15)
    cl446 p17 p16
  have cl718 : col 21 = 2 → col 15 ≠ 2 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl670 hu
    let p2 := fun hu => cl491 hu
    let p3 := fun hu => cl715 hu a1 a2
    let p4 := of_not_ne (fun hu => cl38 p3 hu p1)
    let p5 := fun hu => cl318 p4 hu
    let p6 := of_not_ne (fun hu => cl190 hu p5 p0)
    let p7 := fun hu => cl443 hu p6
    let p8 := fun hu => cl315 p4 hu
    let p9 := fun hu => cl312 p4 hu
    let p10 := fun hu => cl309 p4 hu
    let p11 := fun hu => cl291 p4 hu
    let p12 := of_not_ne (fun hu => cl714 hu a2)
    let p13 := fun hu => cl468 p12 hu
    let p14 := fun hu => cl435 hu p12
    let p15 := fun hu => cl693 hu a2
    let p16 := fun hu => cl238 hu a0
    let p17 := fun hu => cl397 hu a0
    let p18 := of_not_ne (fun hu => cl674 a0 hu p10 p11 a2)
    let p19 := of_not_ne (fun hu => cl82 a2 hu p17)
    let p20 := fun hu => cl202 p18 hu
    let p21 := fun hu => cl402 p19 hu
    let p22 := of_not_ne (fun hu => cl126 hu p21 p2)
    let p23 := fun hu => cl242 hu p22
    let p24 := of_not_ne (fun hu => cl18 p23 hu p16)
    let p25 := fun hu => cl240 p24 hu
    let p26 := of_not_ne (fun hu => cl114 p7 p25 hu)
    let p27 := fun hu => cl274 hu p26
    let p28 := fun hu => cl442 p26 hu
    let p29 := of_not_ne (fun hu => cl162 hu p9 p28)
    let p30 := fun hu => cl362 hu p29
    let p31 := of_not_ne (fun hu => cl62 p30 hu a1)
    let p32 := fun hu => cl270 hu p31
    let p33 := of_not_ne (fun hu => cl30 hu p32 p27)
    let p34 := fun hu => cl266 p33 hu
    let p35 := fun hu => cl623 hu p34 p25 p23 p27
    let p36 := fun hu => cl716 hu p35 p34 p8 p13
    let p37 := fun hu => cl717 hu p34 p25 p23 p4 p15
    let p38 := of_not_ne (fun hu => cl22 p36 p37 hu)
    let p39 := fun hu => cl250 p38 hu
    let p40 := fun hu => cl253 p38 hu
    let p41 := of_not_ne (fun hu => cl110 hu p14 p39)
    let p42 := of_not_ne (fun hu => cl122 p15 hu p40)
    let p43 := fun hu => cl368 hu p41
    let p44 := fun hu => cl372 hu p42
    cl66 p43 p44 p20
  have cl719 : col 15 ≠ 2 → col 20 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl492 hu
    let p3 := fun hu => cl562 hu
    let p4 := fun hu => cl560 hu
    let p5 := fun hu => cl693 hu a1
    let p6 := fun hu => cl715 hu a0 a1
    let p7 := of_not_ne (fun hu => cl38 p6 hu p0)
    let p8 := fun hu => cl216 hu p7
    let p9 := fun hu => cl285 p7 hu
    let p10 := fun hu => cl288 p7 hu
    let p11 := fun hu => cl291 p7 hu
    let p12 := fun hu => cl300 p7 hu
    let p13 := fun hu => cl303 p7 hu
    let p14 := fun hu => cl309 p7 hu
    let p15 := fun hu => cl318 p7 hu
    let p16 := of_not_ne (fun hu => cl10 hu p8 p1)
    let p17 := of_not_ne (fun hu => cl138 hu p13 p2)
    let p18 := of_not_ne (fun hu => cl190 hu p15 p3)
    let p19 := fun hu => cl221 p16 hu
    let p20 := fun hu => cl458 hu p17
    let p21 := fun hu => cl407 hu p18
    let p22 := fun hu => cl718 hu a0 a1
    let p23 := fun hu => cl554 hu p5 p20 p14 p12 p11 p10 p4 p22
    let p24 := of_not_ne (fun hu => cl694 p22 p7 a0 hu p5)
    let p25 := fun hu => cl254 hu p24
    let p26 := fun hu => cl359 hu p24
    let p27 := of_not_ne (fun hu => cl22 p25 p23 hu)
    let p28 := of_not_ne (fun hu => cl62 p26 hu a0)
    let p29 := fun hu => cl247 p27 hu
    let p30 := fun hu => cl270 hu p28
    let p31 := of_not_ne (fun hu => cl677 hu p22 p29 p7 a0)
    let p32 := fun hu => cl448 hu p31
    let p33 := fun hu => cl679 hu p32 p22 p21 p19 p9
    let p34 := of_not_ne (fun hu => cl30 p33 p30 hu)
    let p35 := of_not_ne (fun hu => cl510 p24 p33 hu a0)
    let p36 := fun hu => cl259 hu p34
    let p37 := fun hu => cl351 p35 hu
    let p38 := of_not_ne (fun hu => cl118 hu p37 p32)
    let p39 := fun hu => cl260 hu p38
    let p40 := of_not_ne (fun hu => cl26 p39 hu p36)
    let p41 := fun hu => cl678 hu p39 p32 p9
    let p42 := fun hu => cl264 p40 hu
    cl178 p19 p42 p41
  have cl720 : col 20 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl491 hu
    let p2 := fun hu => cl693 hu a0
    let p3 := of_not_ne (fun hu => cl714 hu a0)
    let p4 := fun hu => cl411 hu p3
    let p5 := fun hu => cl435 hu p3
    let p6 := of_not_ne (fun hu => cl719 hu a0)
    let p7 := fun hu => cl65 hu p6
    let p8 := fun hu => cl271 hu p6
    let p9 := fun hu => cl358 p6 hu
    let p10 := of_not_ne (fun hu => cl587 p3 p7 hu p9)
    let p11 := of_not_ne (fun hu => cl90 hu p4 p9)
    let p12 := fun hu => cl638 hu p3 p8 p9
    let p13 := fun hu => cl254 hu p10
    let p14 := fun hu => cl293 hu p11
    let p15 := of_not_ne (fun hu => cl38 p14 hu p0)
    let p16 := fun hu => cl291 p15 hu
    let p17 := fun hu => cl309 p15 hu
    let p18 := of_not_ne (fun hu => cl701 hu p15 p6)
    let p19 := fun hu => cl238 hu p18
    let p20 := fun hu => cl397 hu p18
    let p21 := of_not_ne (fun hu => cl674 p18 hu p17 p16 a0)
    let p22 := of_not_ne (fun hu => cl82 a0 hu p20)
    let p23 := fun hu => cl202 p21 hu
    let p24 := fun hu => cl402 p22 hu
    let p25 := of_not_ne (fun hu => cl126 hu p24 p1)
    let p26 := fun hu => cl242 hu p25
    let p27 := of_not_ne (fun hu => cl18 p26 hu p19)
    let p28 := fun hu => cl240 p27 hu
    let p29 := fun hu => cl717 hu p12 p28 p26 p15 p2
    let p30 := of_not_ne (fun hu => cl22 p13 p29 hu)
    let p31 := fun hu => cl250 p30 hu
    let p32 := fun hu => cl253 p30 hu
    let p33 := of_not_ne (fun hu => cl110 hu p5 p31)
    let p34 := of_not_ne (fun hu => cl122 p2 hu p32)
    let p35 := fun hu => cl368 hu p33
    let p36 := fun hu => cl372 hu p34
    cl66 p35 p36 p23
  have cl721 : col 20 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl720 hu)
    cl83 p0 a0
  have cl722 : col 20 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl720 hu)
    cl84 p0 a0
  have cl723 : col 21 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl720 hu)
    cl395 p0 a0
  have cl724 : col 25 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl720 hu)
    cl398 p0 a0
  have cl725 : col 31 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl720 hu)
    cl401 p0 a0
  have cl726 : col 42 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl720 hu)
    cl404 p0 a0
  have cl727 : col 31 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl725 hu
    let p1 := fun hu => cl491 hu
    cl126 p0 a0 p1
  have cl728 : col 42 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl726 hu
    let p1 := fun hu => cl560 hu
    cl170 p0 a0 p1
  have cl729 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl727 hu)
    cl243 a0 p0
  have cl730 : col 44 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl727 hu)
    cl456 p0 a0
  have cl731 : col 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl728 hu)
    cl282 a0 p0
  have cl732 : col 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl728 hu)
    cl462 a0 p0
  have cl733 : col 7 = 1 → col 9 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl730 hu
    let p1 := fun hu => cl483 hu
    let p2 := of_not_ne (fun hu => cl720 hu)
    let p3 := fun hu => cl216 hu a1
    let p4 := of_not_ne (fun hu => cl10 hu p3 p1)
    let p5 := fun hu => cl221 p4 hu
    let p6 := of_not_ne (fun hu => cl178 p5 p0 hu)
    let p7 := fun hu => cl325 hu p6
    let p8 := fun hu => cl285 a1 hu
    let p9 := of_not_ne (fun hu => cl42 hu p8 p7)
    let p10 := fun hu => cl320 p9 hu
    let p11 := fun hu => cl258 hu a0
    let p12 := fun hu => cl273 a0 hu
    cl610 p2 p10 p12 p11 p7
  have cl734 : col 7 = 0 → col 9 = 1 → col 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl730 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl216 hu a1
    let p3 := of_not_ne (fun hu => cl10 hu p2 p1)
    let p4 := fun hu => cl221 p3 hu
    let p5 := of_not_ne (fun hu => cl178 p4 p0 hu)
    let p6 := fun hu => cl315 a1 hu
    let p7 := fun hu => cl285 a1 hu
    let p8 := fun hu => cl257 hu a0
    let p9 := fun hu => cl266 a0 hu
    let p10 := of_not_ne (fun hu => cl678 p5 p8 hu p7)
    let p11 := fun hu => cl352 hu p10
    let p12 := fun hu => cl448 p10 hu
    let p13 := of_not_ne (fun hu => cl58 p9 hu p11)
    let p14 := of_not_ne (fun hu => cl182 hu p6 p12)
    let p15 := fun hu => cl348 p13 hu
    let p16 := fun hu => cl416 hu p14
    cl94 p16 p15 a2
  have cl735 : col 38 ≠ 0 → col 15 ≠ 2 → col 32 = 2 → col 26 ≠ 1 → col 24 ≠ 1 → col 22 ≠ 1 → col 38 ≠ 2 → col 27 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl530 hu a0 a1 a8 a5
    let p1 := of_not_ne (fun hu => cl154 a0 hu a6)
    let p2 := fun hu => cl531 hu a0 a1 a5
    let p3 := of_not_ne (fun hu => cl110 p0 hu a7)
    let p4 := fun hu => cl468 hu p1
    let p5 := of_not_ne (fun hu => cl142 hu p4 p2)
    let p6 := fun hu => cl369 hu p3
    let p7 := fun hu => cl419 hu p5
    let p8 := of_not_ne (fun hu => cl513 a2 p6 p0 a3 hu)
    let p9 := of_not_ne (fun hu => cl98 p7 a4 hu)
    cl424 p9 p8
  have cl736 : col 9 = 1 → col 38 ≠ 2 → col 27 ≠ 2 → col 23 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl492 hu
    let p2 := fun hu => cl730 hu
    let p3 := fun hu => cl732 hu
    let p4 := fun hu => cl216 hu a0
    let p5 := fun hu => cl285 a0 hu
    let p6 := fun hu => cl294 a0 hu
    let p7 := fun hu => cl297 a0 hu
    let p8 := fun hu => cl300 a0 hu
    let p9 := fun hu => cl303 a0 hu
    let p10 := fun hu => cl315 a0 hu
    let p11 := of_not_ne (fun hu => cl10 hu p4 p0)
    let p12 := of_not_ne (fun hu => cl138 hu p9 p1)
    let p13 := fun hu => cl221 p11 hu
    let p14 := fun hu => cl458 hu p12
    let p15 := of_not_ne (fun hu => cl178 p13 p2 hu)
    let p16 := of_not_ne (fun hu => cl130 p14 p3 hu)
    let p17 := fun hu => cl325 hu p15
    let p18 := of_not_ne (fun hu => cl42 hu p5 p17)
    let p19 := fun hu => cl320 p18 hu
    let p20 := fun hu => cl733 hu a0
    let p21 := fun hu => cl734 hu a0 a3
    let p22 := of_not_ne (fun hu => cl30 p21 p20 hu)
    let p23 := fun hu => cl271 p22 hu
    let p24 := of_not_ne (fun hu => cl735 hu p23 p16 p8 p7 p6 a1 a2 a4)
    let p25 := of_not_ne (fun hu => cl510 p24 p21 hu p23)
    let p26 := fun hu => cl348 p25 hu
    let p27 := fun hu => cl351 p25 hu
    let p28 := of_not_ne (fun hu => cl94 hu p26 a3)
    let p29 := of_not_ne (fun hu => cl118 p19 p27 hu)
    let p30 := fun hu => cl416 p28 hu
    let p31 := fun hu => cl448 p29 hu
    cl182 p30 p10 p31
  have cl737 : col 5 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl732 hu
    let p1 := fun hu => cl724 hu
    let p2 := of_not_ne (fun hu => cl720 hu)
    let p3 := fun hu => cl729 hu
    let p4 := fun hu => cl562 hu
    let p5 := fun hu => cl670 hu
    let p6 := of_not_ne (fun hu => cl22 a1 a0 hu)
    let p7 := fun hu => cl247 p6 hu
    let p8 := fun hu => cl250 p6 hu
    let p9 := fun hu => cl253 p6 hu
    let p10 := fun hu => cl256 p6 hu
    let p11 := fun hu => cl736 hu p10 p8 p7 a0
    let p12 := of_not_ne (fun hu => cl38 hu p11 p5)
    let p13 := fun hu => cl287 p12 hu
    let p14 := fun hu => cl290 p12 hu
    let p15 := fun hu => cl293 p12 hu
    let p16 := fun hu => cl296 p12 hu
    let p17 := fun hu => cl305 p12 hu
    let p18 := fun hu => cl308 p12 hu
    let p19 := fun hu => cl311 p12 hu
    let p20 := fun hu => cl317 p12 hu
    let p21 := of_not_ne (fun hu => cl570 p12 p17 p0 hu a0)
    let p22 := of_not_ne (fun hu => cl190 p20 hu p4)
    let p23 := fun hu => cl238 hu p21
    let p24 := fun hu => cl376 hu p21
    let p25 := fun hu => cl444 hu p22
    let p26 := of_not_ne (fun hu => cl18 hu p3 p23)
    let p27 := of_not_ne (fun hu => cl70 p14 hu p24)
    let p28 := fun hu => cl239 p26 hu
    let p29 := fun hu => cl378 p27 hu
    let p30 := of_not_ne (fun hu => cl114 p28 p25 hu)
    let p31 := of_not_ne (fun hu => cl619 p2 p29 hu)
    let p32 := of_not_ne (fun hu => cl102 p1 p29 hu)
    let p33 := fun hu => cl442 p30 hu
    let p34 := fun hu => cl194 hu p31
    let p35 := fun hu => cl275 p31 hu
    let p36 := fun hu => cl427 p32 hu
    let p37 := of_not_ne (fun hu => cl162 p19 hu p33)
    let p38 := of_not_ne (fun hu => cl150 p18 hu p36)
    let p39 := fun hu => cl363 hu p37
    let p40 := fun hu => cl204 hu p38
    let p41 := of_not_ne (fun hu => cl2 p34 p40 hu)
    let p42 := fun hu => cl199 p41 hu
    let p43 := fun hu => cl202 p41 hu
    let p44 := of_not_ne (fun hu => cl54 p13 hu p42)
    let p45 := fun hu => cl345 p44 hu
    let p46 := of_not_ne (fun hu => cl122 hu p45 p9)
    let p47 := fun hu => cl371 hu p46
    let p48 := of_not_ne (fun hu => cl66 p47 hu p43)
    let p49 := of_not_ne (fun hu => cl581 p43 p35 p47 p8 hu p0)
    let p50 := fun hu => cl369 p48 hu
    let p51 := fun hu => cl433 p49 hu
    let p52 := of_not_ne (fun hu => cl110 hu p50 p8)
    let p53 := fun hu => cl434 p52 hu
    let p54 := fun hu => cl437 p52 hu
    let p55 := of_not_ne (fun hu => cl174 p54 hu p51)
    let p56 := fun hu => cl423 hu p55
    let p57 := of_not_ne (fun hu => cl98 p16 p56 hu)
    let p58 := fun hu => cl421 p57 hu
    let p59 := of_not_ne (fun hu => cl142 p53 hu p58)
    let p60 := fun hu => cl411 hu p59
    let p61 := fun hu => cl468 p59 hu
    let p62 := of_not_ne (fun hu => cl90 p15 p60 hu)
    let p63 := of_not_ne (fun hu => cl154 hu p61 p10)
    let p64 := fun hu => cl358 hu p62
    let p65 := fun hu => cl359 hu p63
    cl62 p65 p39 p64
  have cl738 : col 5 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 =>
    cl737 a0 a1
  have cl739 : col 15 = 0 → col 9 = 0 → col 5 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl729 hu
    let p1 := fun hu => cl723 hu
    let p2 := fun hu => cl562 hu
    let p3 := fun hu => cl317 a1 hu
    let p4 := of_not_ne (fun hu => cl190 p3 hu p2)
    let p5 := fun hu => cl444 hu p4
    let p6 := fun hu => cl609 hu p1 p5
    let p7 := of_not_ne (fun hu => cl18 hu p0 p6)
    let p8 := fun hu => cl239 p7 hu
    let p9 := of_not_ne (fun hu => cl114 p8 p5 hu)
    let p10 := fun hu => cl274 hu p9
    let p11 := fun hu => cl233 p7 hu
    let p12 := fun hu => cl314 a1 hu
    let p13 := fun hu => cl255 a2 hu
    let p14 := fun hu => cl246 a2 hu
    let p15 := fun hu => cl269 hu a0
    let p16 := fun hu => cl359 a0 hu
    let p17 := of_not_ne (fun hu => cl30 p15 hu p10)
    let p18 := of_not_ne (fun hu => cl154 p16 p13 hu)
    let p19 := fun hu => cl258 hu p17
    let p20 := fun hu => cl267 p17 hu
    let p21 := fun hu => cl355 hu p18
    let p22 := of_not_ne (fun hu => cl26 p11 p19 hu)
    let p23 := of_not_ne (fun hu => cl58 hu p20 p21)
    let p24 := fun hu => cl262 p22 hu
    let p25 := fun hu => cl347 p23 hu
    let p26 := fun hu => cl350 p23 hu
    let p27 := of_not_ne (fun hu => cl118 p26 hu p24)
    let p28 := of_not_ne (fun hu => cl94 p25 p14 hu)
    let p29 := fun hu => cl447 p27 hu
    let p30 := fun hu => cl418 p28 hu
    cl182 p12 p29 p30
  have cl740 : col 9 = 0 → col 5 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl562 hu
    let p1 := fun hu => cl723 hu
    let p2 := fun hu => cl729 hu
    let p3 := of_not_ne (fun hu => cl720 hu)
    let p4 := fun hu => cl724 hu
    let p5 := fun hu => cl732 hu
    let p6 := fun hu => cl255 a1 hu
    let p7 := fun hu => cl249 a1 hu
    let p8 := fun hu => cl290 a0 hu
    let p9 := fun hu => cl293 a0 hu
    let p10 := fun hu => cl296 a0 hu
    let p11 := fun hu => cl308 a0 hu
    let p12 := fun hu => cl311 a0 hu
    let p13 := fun hu => cl317 a0 hu
    let p14 := of_not_ne (fun hu => cl190 p13 hu p0)
    let p15 := fun hu => cl408 hu p14
    let p16 := fun hu => cl444 hu p14
    let p17 := of_not_ne (fun hu => cl86 p1 p15 hu)
    let p18 := fun hu => cl609 hu p1 p16
    let p19 := fun hu => cl376 hu p17
    let p20 := of_not_ne (fun hu => cl18 hu p2 p18)
    let p21 := of_not_ne (fun hu => cl70 p8 hu p19)
    let p22 := fun hu => cl239 p20 hu
    let p23 := fun hu => cl378 p21 hu
    let p24 := of_not_ne (fun hu => cl114 p22 p16 hu)
    let p25 := of_not_ne (fun hu => cl619 p3 p23 hu)
    let p26 := of_not_ne (fun hu => cl102 p4 p23 hu)
    let p27 := fun hu => cl442 p24 hu
    let p28 := fun hu => cl194 hu p25
    let p29 := fun hu => cl275 p25 hu
    let p30 := fun hu => cl427 p26 hu
    let p31 := of_not_ne (fun hu => cl162 p12 hu p27)
    let p32 := of_not_ne (fun hu => cl150 p11 hu p30)
    let p33 := fun hu => cl363 hu p31
    let p34 := fun hu => cl204 hu p32
    let p35 := of_not_ne (fun hu => cl2 p28 p34 hu)
    let p36 := fun hu => cl202 p35 hu
    let p37 := fun hu => cl739 hu a0 a1
    let p38 := of_not_ne (fun hu => cl62 p37 p33 hu)
    let p39 := fun hu => cl358 p38 hu
    let p40 := fun hu => cl361 p38 hu
    let p41 := of_not_ne (fun hu => cl90 p9 hu p39)
    let p42 := of_not_ne (fun hu => cl154 hu p6 p40)
    let p43 := fun hu => cl411 p41 hu
    let p44 := fun hu => cl467 hu p42
    let p45 := of_not_ne (fun hu => cl142 p44 p43 hu)
    let p46 := fun hu => cl421 hu p45
    let p47 := fun hu => cl436 hu p45
    let p48 := of_not_ne (fun hu => cl98 p10 hu p46)
    let p49 := of_not_ne (fun hu => cl110 hu p7 p47)
    let p50 := fun hu => cl423 p48 hu
    let p51 := fun hu => cl437 p49 hu
    let p52 := of_not_ne (fun hu => cl579 p49 p36 p29 hu p5)
    let p53 := of_not_ne (fun hu => cl174 p51 p50 hu)
    cl433 p52 p53
  have cl741 : col 30 = 2 → col 5 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl670 hu
    let p2 := fun hu => cl732 hu
    let p3 := fun hu => cl731 hu
    let p4 := fun hu => cl740 hu a1
    let p5 := of_not_ne (fun hu => cl38 p4 hu p1)
    let p6 := fun hu => cl303 p5 hu
    let p7 := of_not_ne (fun hu => cl138 hu p6 p0)
    let p8 := fun hu => cl458 hu p7
    let p9 := of_not_ne (fun hu => cl130 p8 p2 hu)
    let p10 := fun hu => cl430 hu p9
    let p11 := fun hu => cl300 p5 hu
    let p12 := of_not_ne (fun hu => cl106 hu p11 p10)
    let p13 := fun hu => cl431 p12 hu
    let p14 := fun hu => cl288 p5 hu
    let p15 := fun hu => cl249 a1 hu
    let p16 := fun hu => cl346 hu a0
    let p17 := fun hu => cl373 hu a0
    let p18 := of_not_ne (fun hu => cl54 hu p14 p16)
    let p19 := of_not_ne (fun hu => cl635 hu p17 p2 p13 p15 p10)
    let p20 := fun hu => cl197 hu p18
    let p21 := fun hu => cl275 hu p19
    let p22 := fun hu => cl365 hu p19
    let p23 := of_not_ne (fun hu => cl34 p21 p3 hu)
    let p24 := of_not_ne (fun hu => cl66 p22 hu p17)
    let p25 := fun hu => cl196 hu p23
    let p26 := fun hu => cl201 hu p24
    cl2 p20 p26 p25
  have cl742 : col 5 = 1 → False := fun a0 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl730 hu
    let p3 := fun hu => cl246 a0 hu
    let p4 := fun hu => cl252 a0 hu
    let p5 := fun hu => cl740 hu a0
    let p6 := of_not_ne (fun hu => cl38 p5 hu p0)
    let p7 := fun hu => cl216 hu p6
    let p8 := fun hu => cl285 p6 hu
    let p9 := fun hu => cl306 p6 hu
    let p10 := fun hu => cl315 p6 hu
    let p11 := fun hu => cl733 hu p6
    let p12 := of_not_ne (fun hu => cl10 hu p7 p1)
    let p13 := fun hu => cl221 p12 hu
    let p14 := of_not_ne (fun hu => cl178 p13 p2 hu)
    let p15 := fun hu => cl325 hu p14
    let p16 := of_not_ne (fun hu => cl42 hu p8 p15)
    let p17 := fun hu => cl320 p16 hu
    let p18 := fun hu => cl741 hu a0
    let p19 := of_not_ne (fun hu => cl122 hu p4 p18)
    let p20 := fun hu => cl449 p19 hu
    let p21 := of_not_ne (fun hu => cl146 p20 p9 hu)
    let p22 := fun hu => cl415 hu p21
    let p23 := of_not_ne (fun hu => cl94 hu p3 p22)
    let p24 := fun hu => cl734 hu p6 p22
    let p25 := fun hu => cl347 hu p23
    let p26 := fun hu => cl416 p23 hu
    let p27 := of_not_ne (fun hu => cl30 p24 p11 hu)
    let p28 := of_not_ne (fun hu => cl182 p26 p10 hu)
    let p29 := fun hu => cl268 p27 hu
    let p30 := fun hu => cl448 hu p28
    let p31 := of_not_ne (fun hu => cl58 p25 hu p29)
    let p32 := of_not_ne (fun hu => cl118 p17 hu p30)
    cl351 p31 p32
  have cl743 : col 5 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl742 hu
    cl737 p0 a0
  have cl744 : col 5 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl743 hu)
    cl24 p0 a0
  have cl745 : col 23 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl743 hu)
    cl245 p0 a0
  have cl746 : col 27 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl743 hu)
    cl248 p0 a0
  have cl747 : col 30 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl743 hu)
    cl251 p0 a0
  have cl748 : col 38 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl743 hu)
    cl254 p0 a0
  have cl749 : col 9 = 0 → col 17 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl742 hu
    let p1 := fun hu => cl732 hu
    let p2 := fun hu => cl290 a0 hu
    let p3 := fun hu => cl305 a0 hu
    let p4 := of_not_ne (fun hu => cl70 p2 a1 hu)
    let p5 := of_not_ne (fun hu => cl570 a0 p3 p1 hu p0)
    cl376 p4 p5
  have cl750 : col 9 = 1 → col 0 ≠ 2 → col 43 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl732 hu
    let p2 := fun hu => cl746 hu
    let p3 := fun hu => cl747 hu
    let p4 := fun hu => cl300 a0 hu
    let p5 := fun hu => cl303 a0 hu
    let p6 := of_not_ne (fun hu => cl138 hu p5 p0)
    let p7 := fun hu => cl458 hu p6
    let p8 := fun hu => cl288 a0 hu
    let p9 := of_not_ne (fun hu => cl130 p7 p1 hu)
    let p10 := of_not_ne (fun hu => cl513 p9 hu p2 p4 a2)
    let p11 := fun hu => cl201 hu p10
    let p12 := fun hu => cl372 p10 hu
    let p13 := of_not_ne (fun hu => cl2 hu p11 a1)
    let p14 := of_not_ne (fun hu => cl122 p3 p12 hu)
    let p15 := fun hu => cl197 p13 hu
    let p16 := fun hu => cl346 hu p14
    cl54 p15 p8 p16
  have cl751 : col 0 ≠ 2 → col 43 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl724 hu
    let p1 := of_not_ne (fun hu => cl720 hu)
    let p2 := fun hu => cl670 hu
    let p3 := fun hu => cl750 hu a0 a1
    let p4 := of_not_ne (fun hu => cl38 hu p3 p2)
    let p5 := fun hu => cl308 p4 hu
    let p6 := of_not_ne (fun hu => cl749 p4 hu)
    let p7 := fun hu => cl378 p6 hu
    let p8 := of_not_ne (fun hu => cl619 p1 p7 hu)
    let p9 := of_not_ne (fun hu => cl102 p0 p7 hu)
    let p10 := fun hu => cl194 hu p8
    let p11 := fun hu => cl427 p9 hu
    let p12 := of_not_ne (fun hu => cl2 p10 hu a0)
    let p13 := of_not_ne (fun hu => cl150 p5 hu p11)
    cl204 p12 p13
  have cl752 : col 0 ≠ 2 → col 43 ≠ 2 → False := fun a0 a1 =>
    cl751 a0 a1
  have cl753 : col 7 = 1 → col 29 ≠ 1 → col 45 ≠ 2 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl745 hu
    let p1 := fun hu => cl258 hu a0
    let p2 := fun hu => cl267 a0 hu
    let p3 := of_not_ne (fun hu => cl26 a3 p1 hu)
    let p4 := fun hu => cl608 hu p2 p0 a2
    let p5 := fun hu => cl262 p3 hu
    cl118 p4 a1 p5
  have cl754 : col 9 = 0 → col 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl742 hu
    let p1 := fun hu => cl732 hu
    let p2 := fun hu => cl562 hu
    let p3 := fun hu => cl747 hu
    let p4 := fun hu => cl729 hu
    let p5 := fun hu => cl745 hu
    let p6 := fun hu => cl748 hu
    let p7 := fun hu => cl287 a0 hu
    let p8 := fun hu => cl305 a0 hu
    let p9 := fun hu => cl311 a0 hu
    let p10 := fun hu => cl314 a0 hu
    let p11 := fun hu => cl317 a0 hu
    let p12 := of_not_ne (fun hu => cl54 p7 hu a1)
    let p13 := of_not_ne (fun hu => cl570 a0 p8 p1 hu p0)
    let p14 := of_not_ne (fun hu => cl190 p11 hu p2)
    let p15 := fun hu => cl345 p12 hu
    let p16 := fun hu => cl238 hu p13
    let p17 := fun hu => cl444 hu p14
    let p18 := of_not_ne (fun hu => cl122 p3 p15 hu)
    let p19 := of_not_ne (fun hu => cl18 hu p4 p16)
    let p20 := fun hu => cl451 p18 hu
    let p21 := fun hu => cl233 p19 hu
    let p22 := fun hu => cl239 p19 hu
    let p23 := of_not_ne (fun hu => cl146 p8 hu p20)
    let p24 := of_not_ne (fun hu => cl114 p22 p17 hu)
    let p25 := fun hu => cl414 hu p23
    let p26 := fun hu => cl274 hu p24
    let p27 := fun hu => cl442 p24 hu
    let p28 := of_not_ne (fun hu => cl94 p5 p25 hu)
    let p29 := of_not_ne (fun hu => cl162 p9 hu p27)
    let p30 := fun hu => cl349 hu p28
    let p31 := fun hu => cl418 p28 hu
    let p32 := fun hu => cl363 hu p29
    let p33 := of_not_ne (fun hu => cl182 p10 hu p31)
    let p34 := fun hu => cl447 hu p33
    let p35 := fun hu => cl753 hu p34 p31 p21
    let p36 := of_not_ne (fun hu => cl30 hu p35 p26)
    let p37 := fun hu => cl266 p36 hu
    let p38 := fun hu => cl269 p36 hu
    let p39 := of_not_ne (fun hu => cl58 p37 hu p30)
    let p40 := of_not_ne (fun hu => cl62 p38 p32 hu)
    let p41 := fun hu => cl354 p39 hu
    let p42 := fun hu => cl361 p40 hu
    cl154 p6 p41 p42
  have cl755 : col 43 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl731 hu
    let p1 := fun hu => cl670 hu
    let p2 := fun hu => cl492 hu
    let p3 := fun hu => cl732 hu
    let p4 := fun hu => cl746 hu
    let p5 := of_not_ne (fun hu => cl752 hu a0)
    let p6 := fun hu => cl196 p5 hu
    let p7 := fun hu => cl199 p5 hu
    let p8 := of_not_ne (fun hu => cl34 hu p0 p6)
    let p9 := fun hu => cl275 p8 hu
    let p10 := fun hu => cl754 hu p7
    let p11 := of_not_ne (fun hu => cl38 p10 hu p1)
    let p12 := fun hu => cl300 p11 hu
    let p13 := fun hu => cl303 p11 hu
    let p14 := of_not_ne (fun hu => cl138 hu p13 p2)
    let p15 := fun hu => cl458 hu p14
    let p16 := of_not_ne (fun hu => cl130 p15 p3 hu)
    let p17 := fun hu => cl382 hu p16
    let p18 := of_not_ne (fun hu => cl513 p16 hu p4 p12 a0)
    let p19 := of_not_ne (fun hu => cl74 p9 hu p17)
    cl366 p18 p19
  have cl756 : col 43 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl755 hu)
    cl176 a0 p0
  have cl757 : col 43 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl755 hu)
    cl177 a0 p0
  have cl758 : col 18 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl755 hu)
    cl385 a0 p0
  have cl759 : col 24 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl755 hu)
    cl424 a0 p0
  have cl760 : col 26 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl755 hu)
    cl433 a0 p0
  have cl761 : col 27 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl755 hu)
    cl439 a0 p0
  have cl762 : col 27 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl761 hu
    let p1 := fun hu => cl746 hu
    cl110 p1 a0 p0
  have cl763 : col 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl762 hu)
    cl369 a0 p0
  have cl764 : col 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl762 hu)
    cl435 p0 a0
  have cl765 : col 9 = 0 → col 36 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl747 hu
    let p1 := fun hu => cl305 a0 hu
    let p2 := of_not_ne (fun hu => cl754 a0 hu)
    let p3 := of_not_ne (fun hu => cl146 p1 hu a1)
    let p4 := fun hu => cl346 p2 hu
    let p5 := fun hu => cl450 hu p3
    cl122 p0 p5 p4
  have cl766 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl670 hu
    let p1 := fun hu => cl759 hu
    let p2 := fun hu => cl764 hu
    let p3 := fun hu => cl748 hu
    let p4 := fun hu => cl349 hu a0
    let p5 := fun hu => cl415 a0 hu
    let p6 := fun hu => cl765 hu p5
    let p7 := of_not_ne (fun hu => cl38 p6 hu p0)
    let p8 := fun hu => cl294 p7 hu
    let p9 := fun hu => cl297 p7 hu
    let p10 := fun hu => cl733 hu p7
    let p11 := of_not_ne (fun hu => cl98 hu p9 p1)
    let p12 := fun hu => cl419 p11 hu
    let p13 := of_not_ne (fun hu => cl142 p12 p2 hu)
    let p14 := fun hu => cl469 p13 hu
    let p15 := of_not_ne (fun hu => cl531 p13 p3 hu p8)
    let p16 := of_not_ne (fun hu => cl154 p3 hu p14)
    let p17 := fun hu => cl271 hu p15
    let p18 := fun hu => cl354 hu p16
    let p19 := of_not_ne (fun hu => cl30 hu p10 p17)
    let p20 := of_not_ne (fun hu => cl58 hu p18 p4)
    cl266 p19 p20
  have cl767 : col 23 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl766 hu
    let p1 := fun hu => cl745 hu
    cl94 p1 a0 p0
  have cl768 : col 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl767 hu)
    cl348 a0 p0
  have cl769 : col 36 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl767 hu)
    cl414 p0 a0
  have cl770 : col 45 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl767 hu)
    cl417 p0 a0
  have cl771 : col 9 = 1 → False := fun a0 =>
    let p0 := fun hu => cl742 hu
    let p1 := fun hu => cl761 hu
    let p2 := fun hu => cl766 hu
    let p3 := fun hu => cl759 hu
    let p4 := fun hu => cl764 hu
    let p5 := fun hu => cl297 a0 hu
    let p6 := of_not_ne (fun hu => cl736 a0 hu p1 p2 p0)
    let p7 := of_not_ne (fun hu => cl98 hu p5 p3)
    let p8 := fun hu => cl469 hu p6
    let p9 := fun hu => cl419 p7 hu
    cl142 p9 p4 p8
  have cl772 : col 9 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl771 hu
    let p1 := fun hu => cl670 hu
    cl38 a0 p0 p1
  have cl773 : col 2 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl215 a0 p0
  have cl774 : col 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl284 p0 a0
  have cl775 : col 13 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl287 p0 a0
  have cl776 : col 17 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl290 p0 a0
  have cl777 : col 22 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl293 p0 a0
  have cl778 : col 24 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl296 p0 a0
  have cl779 : col 26 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl299 p0 a0
  have cl780 : col 34 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl302 p0 a0
  have cl781 : col 36 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl305 p0 a0
  have cl782 : col 37 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl308 p0 a0
  have cl783 : col 40 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl311 p0 a0
  have cl784 : col 45 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl314 p0 a0
  have cl785 : col 47 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl317 p0 a0
  have cl786 : col 17 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl749 p0 a0
  have cl787 : col 13 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl754 p0 a0
  have cl788 : col 36 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl772 hu)
    cl765 p0 a0
  have cl789 : col 2 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl773 hu
    let p1 := fun hu => cl483 hu
    cl10 p0 a0 p1
  have cl790 : col 24 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl778 hu
    let p1 := fun hu => cl759 hu
    cl98 p0 a0 p1
  have cl791 : col 26 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl779 hu
    let p1 := fun hu => cl760 hu
    cl106 p0 a0 p1
  have cl792 : col 34 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl780 hu
    let p1 := fun hu => cl492 hu
    cl138 p0 a0 p1
  have cl793 : col 21 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl781 hu
    let p1 := of_not_ne (fun hu => cl772 hu)
    let p2 := fun hu => cl732 hu
    let p3 := fun hu => cl742 hu
    cl570 p1 p0 p2 a0 p3
  have cl794 : col 45 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl784 hu
    let p1 := fun hu => cl770 hu
    cl182 p0 p1 a0
  have cl795 : col 47 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl785 hu
    let p1 := fun hu => cl562 hu
    cl190 p0 a0 p1
  have cl796 : col 17 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl786 hu)
    cl73 p0 a0
  have cl797 : col 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl786 hu)
    cl375 p0 a0
  have cl798 : col 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl786 hu)
    cl378 p0 a0
  have cl799 : col 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl787 hu)
    cl57 a0 p0
  have cl800 : col 0 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl787 hu)
    cl199 a0 p0
  have cl801 : col 30 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl787 hu)
    cl346 p0 a0
  have cl802 : col 29 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl794 hu)
    cl448 a0 p0
  have cl803 : col 28 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl795 hu)
    cl444 a0 p0
  have cl804 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl798 hu
    let p1 := of_not_ne (fun hu => cl720 hu)
    cl619 p1 p0 a0
  have cl805 : col 25 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl798 hu
    let p1 := fun hu => cl724 hu
    cl102 p1 p0 a0
  have cl806 : col 30 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl801 hu
    let p1 := fun hu => cl747 hu
    cl122 p1 a0 p0
  have cl807 : col 8 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl804 hu)
    cl36 p0 a0
  have cl808 : col 0 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl804 hu)
    cl194 a0 p0
  have cl809 : col 18 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl804 hu)
    cl275 p0 a0
  have cl810 : col 37 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl805 hu)
    cl427 p0 a0
  have cl811 : col 0 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl808 hu
    let p1 := fun hu => cl800 hu
    cl2 p0 a0 p1
  have cl812 : col 18 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl809 hu
    let p1 := fun hu => cl758 hu
    cl74 p0 a0 p1
  have cl813 : col 37 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl810 hu
    let p1 := fun hu => cl782 hu
    cl150 p1 a0 p0
  have cl814 : False := 
    let p0 := of_not_ne (fun hu => cl811 hu)
    let p1 := of_not_ne (fun hu => cl813 hu)
    cl204 p0 p1
  exact cl814
