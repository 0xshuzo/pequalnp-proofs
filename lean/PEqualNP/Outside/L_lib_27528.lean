import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27528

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

end PEqualNP.Outside.L_lib_27528

open PEqualNP.Outside.L_lib_27528 in
theorem PEqualNP.Outside.L_lib_27528 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 8), (0, 13), (0, 14), (1, 3), (1, 4), (1, 33), (2, 8), (2, 10), (2, 15), (2, 18), (3, 8), (3, 15), (3, 39), (4, 13), (4, 19), (4, 26), (5, 20), (5, 37), (5, 43), (6, 11), (6, 29), (6, 30), (7, 9), (7, 30), (7, 36), (8, 40), (9, 11), (9, 19), (9, 29), (10, 19), (10, 32), (10, 40), (11, 24), (11, 36), (12, 16), (12, 22), (12, 26), (12, 43), (13, 23), (13, 42), (14, 22), (14, 23), (14, 40), (15, 21), (15, 35), (16, 27), (16, 33), (16, 38), (17, 20), (17, 22), (17, 23), (17, 43), (18, 25), (18, 32), (18, 35), (19, 30), (19, 34), (19, 42), (20, 28), (20, 41), (21, 37), (21, 39), (22, 24), (23, 41), (24, 26), (24, 40), (25, 31), (25, 37), (26, 33), (27, 37), (27, 39), (28, 31), (28, 37), (29, 34), (30, 34), (31, 32), (31, 41), (32, 42), (33, 39), (34, 36), (35, 37), (37, 38), (38, 43), (41, 42)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 19) (col0 30) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 8), (0, 13), (0, 14), (1, 3), (1, 4), (1, 33), (2, 8), (2, 10), (2, 15), (2, 18), (3, 8), (3, 15), (3, 39), (4, 13), (4, 19), (4, 26), (5, 20), (5, 37), (5, 43), (6, 11), (6, 29), (6, 30), (7, 9), (7, 30), (7, 36), (8, 40), (9, 11), (9, 19), (9, 29), (10, 19), (10, 32), (10, 40), (11, 24), (11, 36), (12, 16), (12, 22), (12, 26), (12, 43), (13, 23), (13, 42), (14, 22), (14, 23), (14, 40), (15, 21), (15, 35), (16, 27), (16, 33), (16, 38), (17, 20), (17, 22), (17, 23), (17, 43), (18, 25), (18, 32), (18, 35), (19, 30), (19, 34), (19, 42), (20, 28), (20, 41), (21, 37), (21, 39), (22, 24), (23, 41), (24, 26), (24, 40), (25, 31), (25, 37), (26, 33), (27, 37), (27, 39), (28, 31), (28, 37), (29, 34), (30, 34), (31, 32), (31, 41), (32, 42), (33, 39), (34, 36), (35, 37), (37, 38), (38, 43), (41, 42)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 19) (col0 30) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 19 = 0 := perm_left (col0 19) (col0 30)
  have cv0 : col 30 = 1 := perm_right (col0 19) (col0 30) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have cl0 : col 19 ≠ 0 → False := fun h => h cu0
  have cl1 : col 30 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl3 : col 0 = 0 → col 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl9 : col 1 = 1 → col 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl13 : col 2 = 1 → col 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl15 : col 3 = 0 → col 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl35 : col 8 = 0 → col 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl36 : col 8 = 0 → col 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl37 : col 8 = 1 → col 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl57 : col 13 = 1 → col 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl64 : col 15 = 0 → col 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl65 : col 15 = 1 → col 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl67 : col 16 = 0 → col 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl69 : col 16 = 1 → col 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl72 : col 17 = 0 → col 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl73 : col 17 = 1 → col 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl75 : col 18 = 0 → col 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl76 : col 18 = 0 → col 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl83 : col 20 = 0 → col 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl84 : col 20 = 0 → col 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl89 : col 21 = 1 → col 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl93 : col 22 = 1 → col 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl95 : col 23 = 0 → col 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl96 : col 23 = 0 → col 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl97 : col 23 = 1 → col 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl127 : col 31 = 0 → col 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl129 : col 31 = 1 → col 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl133 : col 32 = 1 → col 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl135 : col 33 = 0 → col 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl136 : col 33 = 0 → col 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl151 : col 37 = 0 → col 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl152 : col 37 = 0 → col 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl153 : col 37 = 1 → col 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl155 : col 38 = 0 → col 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl156 : col 38 = 0 → col 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl160 : col 39 = 0 → col 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl161 : col 39 = 1 → col 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl169 : col 41 = 1 → col 41 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl174 : col 43 ≠ 0 → col 43 ≠ 1 → col 43 ≠ 2 → False := fun h0 h1 h2 => fc (col 43) h0 h1 h2
  have cl178 : col 0 = 0 → col 1 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl179 : col 0 = 1 → col 1 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl180 : col 0 = 2 → col 1 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl181 : col 0 = 0 → col 8 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl182 : col 0 = 1 → col 8 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl183 : col 0 = 2 → col 8 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl184 : col 0 = 0 → col 13 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl185 : col 0 = 1 → col 13 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl186 : col 0 = 2 → col 13 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl187 : col 0 = 0 → col 14 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl188 : col 0 = 1 → col 14 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl189 : col 0 = 2 → col 14 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl190 : col 1 = 0 → col 3 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl191 : col 1 = 1 → col 3 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl192 : col 1 = 2 → col 3 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl194 : col 1 = 1 → col 4 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl195 : col 1 = 2 → col 4 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl196 : col 1 = 0 → col 33 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl197 : col 1 = 1 → col 33 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl198 : col 1 = 2 → col 33 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl199 : col 2 = 0 → col 8 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl200 : col 2 = 1 → col 8 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl201 : col 2 = 2 → col 8 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl203 : col 2 = 1 → col 10 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl204 : col 2 = 2 → col 10 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl205 : col 2 = 0 → col 15 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl206 : col 2 = 1 → col 15 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl207 : col 2 = 2 → col 15 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl208 : col 2 = 0 → col 18 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl209 : col 2 = 1 → col 18 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl210 : col 2 = 2 → col 18 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl211 : col 3 = 0 → col 8 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl212 : col 3 = 1 → col 8 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl213 : col 3 = 2 → col 8 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl214 : col 3 = 0 → col 15 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl215 : col 3 = 1 → col 15 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl216 : col 3 = 2 → col 15 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl217 : col 3 = 0 → col 39 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl218 : col 3 = 1 → col 39 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl219 : col 3 = 2 → col 39 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl220 : col 4 = 0 → col 13 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl221 : col 4 = 1 → col 13 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl222 : col 4 = 2 → col 13 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl223 : col 4 = 0 → col 19 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl227 : col 4 = 1 → col 26 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl228 : col 4 = 2 → col 26 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl229 : col 5 = 0 → col 20 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl230 : col 5 = 1 → col 20 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl231 : col 5 = 2 → col 20 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl232 : col 5 = 0 → col 37 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl233 : col 5 = 1 → col 37 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl234 : col 5 = 2 → col 37 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl235 : col 5 = 0 → col 43 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl236 : col 5 = 1 → col 43 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl237 : col 5 = 2 → col 43 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl240 : col 6 = 2 → col 11 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl241 : col 6 = 0 → col 29 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl245 : col 6 = 1 → col 30 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl249 : col 7 = 2 → col 9 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl251 : col 7 = 1 → col 30 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl253 : col 7 = 0 → col 36 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl256 : col 8 = 0 → col 40 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl257 : col 8 = 1 → col 40 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl258 : col 8 = 2 → col 40 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl260 : col 9 = 1 → col 11 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl261 : col 9 = 2 → col 11 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl262 : col 9 = 0 → col 19 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl266 : col 9 = 1 → col 29 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl268 : col 10 = 0 → col 19 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl272 : col 10 = 1 → col 32 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl273 : col 10 = 2 → col 32 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl275 : col 10 = 1 → col 40 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl276 : col 10 = 2 → col 40 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl277 : col 11 = 0 → col 24 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl281 : col 11 = 1 → col 36 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl283 : col 12 = 0 → col 16 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl284 : col 12 = 1 → col 16 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl285 : col 12 = 2 → col 16 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl286 : col 12 = 0 → col 22 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl287 : col 12 = 1 → col 22 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl288 : col 12 = 2 → col 22 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl289 : col 12 = 0 → col 26 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl290 : col 12 = 1 → col 26 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl291 : col 12 = 2 → col 26 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl292 : col 12 = 0 → col 43 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl293 : col 12 = 1 → col 43 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl294 : col 12 = 2 → col 43 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl295 : col 13 = 0 → col 23 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl296 : col 13 = 1 → col 23 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl297 : col 13 = 2 → col 23 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl299 : col 13 = 1 → col 42 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl300 : col 13 = 2 → col 42 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl301 : col 14 = 0 → col 22 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl302 : col 14 = 1 → col 22 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl303 : col 14 = 2 → col 22 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl304 : col 14 = 0 → col 23 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl305 : col 14 = 1 → col 23 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl306 : col 14 = 2 → col 23 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl307 : col 14 = 0 → col 40 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl308 : col 14 = 1 → col 40 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl309 : col 14 = 2 → col 40 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl310 : col 15 = 0 → col 21 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl311 : col 15 = 1 → col 21 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl312 : col 15 = 2 → col 21 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl313 : col 15 = 0 → col 35 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl314 : col 15 = 1 → col 35 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl315 : col 15 = 2 → col 35 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl316 : col 16 = 0 → col 27 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl317 : col 16 = 1 → col 27 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl318 : col 16 = 2 → col 27 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl319 : col 16 = 0 → col 33 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl320 : col 16 = 1 → col 33 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl321 : col 16 = 2 → col 33 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl322 : col 16 = 0 → col 38 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl323 : col 16 = 1 → col 38 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl324 : col 16 = 2 → col 38 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl325 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl326 : col 17 = 1 → col 20 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl327 : col 17 = 2 → col 20 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl328 : col 17 = 0 → col 22 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl329 : col 17 = 1 → col 22 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl330 : col 17 = 2 → col 22 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl331 : col 17 = 0 → col 23 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl332 : col 17 = 1 → col 23 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl333 : col 17 = 2 → col 23 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl334 : col 17 = 0 → col 43 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl335 : col 17 = 1 → col 43 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl336 : col 17 = 2 → col 43 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl337 : col 18 = 0 → col 25 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl338 : col 18 = 1 → col 25 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl339 : col 18 = 2 → col 25 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl340 : col 18 = 0 → col 32 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl341 : col 18 = 1 → col 32 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl342 : col 18 = 2 → col 32 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl343 : col 18 = 0 → col 35 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl344 : col 18 = 1 → col 35 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl345 : col 18 = 2 → col 35 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl349 : col 19 = 0 → col 34 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl352 : col 19 = 0 → col 42 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl355 : col 20 = 0 → col 28 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl356 : col 20 = 1 → col 28 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl357 : col 20 = 2 → col 28 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl358 : col 20 = 0 → col 41 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl359 : col 20 = 1 → col 41 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl360 : col 20 = 2 → col 41 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl361 : col 21 = 0 → col 37 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl362 : col 21 = 1 → col 37 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl363 : col 21 = 2 → col 37 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl364 : col 21 = 0 → col 39 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl365 : col 21 = 1 → col 39 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl366 : col 21 = 2 → col 39 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl368 : col 22 = 1 → col 24 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl369 : col 22 = 2 → col 24 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl370 : col 23 = 0 → col 41 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl371 : col 23 = 1 → col 41 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl372 : col 23 = 2 → col 41 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl374 : col 24 = 1 → col 26 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl375 : col 24 = 2 → col 26 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl377 : col 24 = 1 → col 40 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl378 : col 24 = 2 → col 40 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl379 : col 25 = 0 → col 31 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl380 : col 25 = 1 → col 31 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl381 : col 25 = 2 → col 31 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl382 : col 25 = 0 → col 37 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl383 : col 25 = 1 → col 37 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl384 : col 25 = 2 → col 37 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl385 : col 26 = 0 → col 33 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl386 : col 26 = 1 → col 33 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl387 : col 26 = 2 → col 33 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl388 : col 27 = 0 → col 37 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl389 : col 27 = 1 → col 37 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl390 : col 27 = 2 → col 37 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl391 : col 27 = 0 → col 39 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl392 : col 27 = 1 → col 39 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl393 : col 27 = 2 → col 39 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl394 : col 28 = 0 → col 31 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl395 : col 28 = 1 → col 31 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl396 : col 28 = 2 → col 31 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl397 : col 28 = 0 → col 37 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl398 : col 28 = 1 → col 37 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl399 : col 28 = 2 → col 37 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl402 : col 29 = 2 → col 34 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl404 : col 30 = 1 → col 34 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl406 : col 31 = 0 → col 32 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl407 : col 31 = 1 → col 32 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl408 : col 31 = 2 → col 32 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl409 : col 31 = 0 → col 41 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl410 : col 31 = 1 → col 41 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl411 : col 31 = 2 → col 41 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl413 : col 32 = 1 → col 42 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl414 : col 32 = 2 → col 42 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl415 : col 33 = 0 → col 39 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl416 : col 33 = 1 → col 39 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl417 : col 33 = 2 → col 39 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl420 : col 34 = 2 → col 36 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl421 : col 35 = 0 → col 37 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl422 : col 35 = 1 → col 37 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl423 : col 35 = 2 → col 37 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl424 : col 37 = 0 → col 38 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl425 : col 37 = 1 → col 38 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl426 : col 37 = 2 → col 38 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl427 : col 38 = 0 → col 43 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl428 : col 38 = 1 → col 43 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl429 : col 38 = 2 → col 43 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl431 : col 41 = 1 → col 42 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl432 : col 41 = 2 → col 42 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl437 : col 4 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl223 a0 p0
  have cl438 : col 6 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl245 a0 p0
  have cl439 : col 7 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl251 a0 p0
  have cl440 : col 9 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl262 a0 p0
  have cl441 : col 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl268 a0 p0
  have cl442 : col 34 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl349 p0 a0
  have cl443 : col 42 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl352 p0 a0
  have cl444 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl404 p0 a0
  have cl445 : col 34 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl442 hu
    let p1 := fun hu => cl444 hu
    cl138 p0 p1 a0
  have cl446 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl402 a0 hu
    cl445 p0
  have cl447 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl420 hu a0
    cl445 p0
  have cl448 : col 1 = 2 → col 0 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl180 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a1 p0)
    let p2 := fun hu => cl184 p1 hu
    let p3 := fun hu => cl437 hu
    let p4 := fun hu => cl195 a0 hu
    let p5 := of_not_ne (fun hu => cl18 p3 hu p4)
    let p6 := fun hu => cl221 p5 hu
    cl54 p2 p6 a2
  have cl449 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl240 hu a0
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl241 p2 hu
    let p4 := fun hu => cl440 hu
    let p5 := fun hu => cl261 hu a0
    let p6 := of_not_ne (fun hu => cl38 p4 hu p5)
    let p7 := fun hu => cl266 p6 hu
    let p8 := fun hu => cl446 hu
    cl118 p3 p7 p8
  have cl450 : col 11 = 1 → False := fun a0 =>
    let p0 := fun hu => cl281 a0 hu
    let p1 := fun hu => cl447 hu
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl253 hu p2
    let p4 := fun hu => cl439 hu
    let p5 := fun hu => cl440 hu
    let p6 := fun hu => cl260 hu a0
    let p7 := of_not_ne (fun hu => cl38 p5 p6 hu)
    let p8 := fun hu => cl249 hu p7
    cl30 p3 p4 p8
  have cl451 : col 11 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl450 hu
    let p1 := fun hu => cl449 hu
    cl46 a0 p0 p1
  have cl453 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl277 hu a0
    cl451 p0
  have cl457 : col 37 = 2 → col 15 ≠ 2 → col 21 ≠ 0 → col 18 ≠ 0 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl363 hu a0
    let p1 := of_not_ne (fun hu => cl86 a2 hu p0)
    let p2 := fun hu => cl311 hu p1
    let p3 := of_not_ne (fun hu => cl62 hu p2 a1)
    let p4 := fun hu => cl313 p3 hu
    let p5 := fun hu => cl423 hu a0
    let p6 := of_not_ne (fun hu => cl142 p4 hu p5)
    let p7 := fun hu => cl344 hu p6
    let p8 := fun hu => cl205 hu p3
    let p9 := of_not_ne (fun hu => cl10 p8 a4 hu)
    let p10 := fun hu => cl210 p9 hu
    cl74 a3 p7 p10
  have cl458 : col 39 = 0 → col 37 ≠ 1 → col 25 ≠ 2 → col 18 ≠ 0 → col 8 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl200 hu a4
    let p1 := fun hu => cl217 hu a0
    let p2 := fun hu => cl212 hu a4
    let p3 := of_not_ne (fun hu => cl14 p1 p2 hu)
    let p4 := fun hu => cl216 p3 hu
    let p5 := fun hu => cl364 hu a0
    let p6 := fun hu => cl457 hu p4 p5 a3 p0
    let p7 := of_not_ne (fun hu => cl150 hu a1 p6)
    let p8 := fun hu => cl382 hu p7
    let p9 := of_not_ne (fun hu => cl102 p8 hu a2)
    let p10 := fun hu => cl338 hu p9
    let p11 := of_not_ne (fun hu => cl74 a3 p10 hu)
    let p12 := fun hu => cl210 hu p11
    let p13 := of_not_ne (fun hu => cl10 hu p0 p12)
    let p14 := fun hu => cl205 p13 hu
    let p15 := fun hu => cl421 hu p7
    let p16 := fun hu => cl345 p11 hu
    let p17 := of_not_ne (fun hu => cl142 p15 hu p16)
    let p18 := fun hu => cl314 hu p17
    cl62 p14 p18 p4
  have cl460 : col 26 = 1 → col 22 ≠ 1 → col 12 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl290 hu a0
    let p1 := of_not_ne (fun hu => cl50 hu p0 a2)
    let p2 := fun hu => cl286 p1 hu
    let p3 := fun hu => cl453 hu
    let p4 := fun hu => cl374 hu a0
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl369 hu p5
    cl90 p2 a1 p6
  have cl461 : col 35 = 1 → col 37 ≠ 2 → col 21 ≠ 1 → col 2 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl344 hu a0
    let p1 := fun hu => cl314 hu a0
    let p2 := fun hu => cl422 a0 hu
    let p3 := of_not_ne (fun hu => cl150 hu p2 a1)
    let p4 := fun hu => cl361 hu p3
    let p5 := of_not_ne (fun hu => cl86 p4 a2 hu)
    let p6 := fun hu => cl312 hu p5
    let p7 := of_not_ne (fun hu => cl62 hu p1 p6)
    let p8 := fun hu => cl205 hu p7
    let p9 := of_not_ne (fun hu => cl10 p8 a3 hu)
    let p10 := fun hu => cl210 p9 hu
    let p11 := of_not_ne (fun hu => cl74 hu p0 p10)
    let p12 := fun hu => cl340 p11 hu
    let p13 := fun hu => cl441 hu
    let p14 := fun hu => cl204 p9 hu
    let p15 := of_not_ne (fun hu => cl42 p13 hu p14)
    let p16 := fun hu => cl272 p15 hu
    cl130 p12 p16 a4
  have cl462 : col 32 = 1 → col 18 ≠ 2 → col 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl341 hu a0
    let p1 := of_not_ne (fun hu => cl74 hu p0 a1)
    let p2 := fun hu => cl208 hu p1
    let p3 := fun hu => cl441 hu
    let p4 := fun hu => cl272 hu a0
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl204 hu p5
    cl10 p2 a2 p6
  have cl463 : col 37 ≠ 2 → col 21 ≠ 1 → col 37 ≠ 1 → col 31 ≠ 1 → col 2 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl150 hu a2 a0)
    let p1 := fun hu => cl382 hu p0
    let p2 := fun hu => cl421 hu p0
    let p3 := fun hu => cl461 hu a0 a1 a4 a5
    let p4 := of_not_ne (fun hu => cl142 p2 p3 hu)
    let p5 := fun hu => cl345 hu p4
    let p6 := fun hu => cl462 hu p5 a4
    let p7 := of_not_ne (fun hu => cl130 hu p6 a5)
    let p8 := fun hu => cl340 hu p7
    let p9 := of_not_ne (fun hu => cl74 p8 hu p5)
    let p10 := fun hu => cl338 p9 hu
    let p11 := fun hu => cl406 hu p7
    let p12 := of_not_ne (fun hu => cl126 p11 a3 hu)
    let p13 := fun hu => cl381 hu p12
    cl102 p1 p10 p13
  have cl464 : col 39 = 1 → col 37 ≠ 1 → col 27 ≠ 0 → col 31 ≠ 1 → col 2 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl392 hu a0
    let p1 := of_not_ne (fun hu => cl110 a2 p0 hu)
    let p2 := fun hu => cl365 hu a0
    let p3 := of_not_ne (fun hu => cl463 hu p2 a1 a3 a4 a5)
    cl390 p1 p3
  have cl465 : col 18 = 0 → col 2 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl340 a0 hu
    let p1 := fun hu => cl76 a0 hu
    let p2 := fun hu => cl462 hu p1 a1
    cl130 p0 p2 a2
  have cl467 : col 37 = 0 → col 20 ≠ 0 → col 28 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := of_not_ne (fun hu => cl22 p0 hu a3)
    let p2 := fun hu => cl230 p1 hu
    let p3 := fun hu => cl397 hu a0
    let p4 := of_not_ne (fun hu => cl114 p3 a2 hu)
    let p5 := fun hu => cl357 hu p4
    cl82 a1 p2 p5
  have cl468 : col 26 = 1 → col 14 ≠ 2 → col 40 ≠ 1 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl460 a0 hu a3)
    let p1 := fun hu => cl302 hu p0
    let p2 := of_not_ne (fun hu => cl58 hu p1 a1)
    let p3 := fun hu => cl453 hu
    let p4 := fun hu => cl374 hu a0
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl378 p5 hu
    let p7 := of_not_ne (fun hu => cl162 hu a2 p6)
    cl307 p2 p7
  have cl469 : col 39 = 2 → col 33 ≠ 0 → col 1 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl219 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu a3 p0)
    let p2 := fun hu => cl190 hu p1
    let p3 := fun hu => cl417 hu a0
    let p4 := of_not_ne (fun hu => cl134 a1 hu p3)
    let p5 := fun hu => cl197 hu p4
    cl6 p2 p5 a2
  have cl470 : col 37 = 2 → col 37 ≠ 1 → col 39 ≠ 2 → col 16 ≠ 1 → col 33 ≠ 0 → col 18 ≠ 0 → col 8 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl384 hu a0
    let p1 := fun hu => cl458 hu a1 p0 a5 a6
    let p2 := of_not_ne (fun hu => cl158 p1 hu a2)
    let p3 := fun hu => cl392 hu p2
    let p4 := fun hu => cl390 hu a0
    let p5 := of_not_ne (fun hu => cl110 hu p3 p4)
    let p6 := fun hu => cl316 hu p5
    let p7 := fun hu => cl416 hu p2
    let p8 := of_not_ne (fun hu => cl134 a4 p7 hu)
    let p9 := fun hu => cl321 hu p8
    cl66 p6 a3 p9
  have cl471 : col 31 = 1 → col 37 = 0 → col 41 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl395 hu a0
    let p1 := of_not_ne (fun hu => cl467 a1 hu p0 a3)
    let p2 := fun hu => cl410 a0 hu
    let p3 := of_not_ne (fun hu => cl166 hu p2 a2)
    cl358 p1 p3
  have cl472 : col 37 ≠ 1 → col 31 ≠ 0 → col 16 ≠ 1 → col 33 ≠ 0 → col 8 = 1 → col 42 = 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl182 hu a4
    let p1 := fun hu => cl300 hu a5
    let p2 := fun hu => cl448 hu p0 p1
    let p3 := fun hu => cl212 hu a4
    let p4 := fun hu => cl469 hu a3 p2 p3
    let p5 := fun hu => cl200 hu a4
    let p6 := fun hu => cl414 hu a5
    let p7 := fun hu => cl465 hu p5 p6
    let p8 := fun hu => cl470 hu a0 p4 a2 a3 p7 a4
    let p9 := of_not_ne (fun hu => cl150 hu a0 p8)
    let p10 := fun hu => cl432 hu a5
    let p11 := fun hu => cl471 hu p9 p10 a6
    let p12 := of_not_ne (fun hu => cl126 a1 p11 hu)
    let p13 := fun hu => cl381 hu p12
    let p14 := fun hu => cl458 hu a0 p13 p7 a4
    let p15 := fun hu => cl388 hu p9
    let p16 := fun hu => cl464 hu a0 p15 p11 p5 p6
    cl158 p14 p16 p4
  have cl473 : col 37 = 1 → col 39 ≠ 2 → col 16 ≠ 1 → col 33 ≠ 0 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl389 hu a0
    let p1 := fun hu => cl425 a0 hu
    let p2 := of_not_ne (fun hu => cl154 hu p1 a4)
    let p3 := fun hu => cl322 hu p2
    let p4 := of_not_ne (fun hu => cl66 p3 a2 hu)
    let p5 := fun hu => cl318 p4 hu
    let p6 := of_not_ne (fun hu => cl110 hu p0 p5)
    let p7 := fun hu => cl391 p6 hu
    let p8 := fun hu => cl321 p4 hu
    let p9 := of_not_ne (fun hu => cl134 a3 hu p8)
    let p10 := fun hu => cl416 p9 hu
    cl158 p7 p10 a1
  have cl474 : col 26 = 0 → col 8 = 1 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl385 a0 hu
    let p1 := fun hu => cl182 hu a1
    let p2 := fun hu => cl300 hu a2
    let p3 := fun hu => cl448 hu p1 p2
    let p4 := fun hu => cl212 hu a1
    let p5 := fun hu => cl469 hu p0 p3 p4
    let p6 := fun hu => cl289 hu a0
    let p7 := fun hu => cl294 hu a3
    let p8 := of_not_ne (fun hu => cl50 p6 hu p7)
    let p9 := fun hu => cl284 p8 hu
    let p10 := fun hu => cl429 hu a3
    let p11 := fun hu => cl473 hu p5 p9 p0 p10
    let p12 := fun hu => cl237 hu a3
    let p13 := of_not_ne (fun hu => cl472 p11 hu p9 p0 a1 a2 p12)
    let p14 := fun hu => cl406 p13 hu
    let p15 := fun hu => cl414 hu a2
    let p16 := of_not_ne (fun hu => cl130 p14 hu p15)
    let p17 := fun hu => cl200 hu a1
    let p18 := of_not_ne (fun hu => cl462 p16 hu p17)
    let p19 := fun hu => cl465 hu p17 p15
    let p20 := fun hu => cl470 hu p11 p5 p9 p0 p19 a1
    let p21 := of_not_ne (fun hu => cl150 hu p11 p20)
    let p22 := fun hu => cl388 hu p21
    let p23 := fun hu => cl127 p13 hu
    let p24 := fun hu => cl464 hu p11 p22 p23 p17 p15
    let p25 := of_not_ne (fun hu => cl158 hu p24 p5)
    let p26 := of_not_ne (fun hu => cl458 p25 p11 hu p19 a1)
    cl339 p18 p26
  have cl475 : col 8 = 1 → col 0 ≠ 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl474 hu a0 a2 a3
    let p2 := fun hu => cl182 hu a0
    let p3 := of_not_ne (fun hu => cl2 a1 p2 hu)
    let p4 := fun hu => cl189 p3 hu
    let p5 := fun hu => cl257 a0 hu
    let p6 := fun hu => cl294 hu a3
    let p7 := fun hu => cl468 hu p4 p5 p6
    let p8 := of_not_ne (fun hu => cl106 p1 p7 hu)
    let p9 := fun hu => cl228 hu p8
    let p10 := of_not_ne (fun hu => cl18 p0 hu p9)
    let p11 := fun hu => cl194 hu p10
    let p12 := fun hu => cl300 hu a2
    let p13 := fun hu => cl448 hu p2 p12
    let p14 := of_not_ne (fun hu => cl6 hu p11 p13)
    let p15 := fun hu => cl196 p14 hu
    let p16 := fun hu => cl212 hu a0
    let p17 := fun hu => cl469 hu p15 p13 p16
    let p18 := fun hu => cl387 p8 hu
    let p19 := of_not_ne (fun hu => cl134 p15 hu p18)
    let p20 := fun hu => cl320 hu p19
    let p21 := fun hu => cl429 hu a3
    let p22 := fun hu => cl473 hu p17 p20 p15 p21
    let p23 := fun hu => cl237 hu a3
    let p24 := of_not_ne (fun hu => cl472 p22 hu p20 p15 a0 a2 p23)
    let p25 := fun hu => cl406 p24 hu
    let p26 := fun hu => cl416 p19 hu
    let p27 := of_not_ne (fun hu => cl158 hu p26 p17)
    let p28 := fun hu => cl200 hu a0
    let p29 := fun hu => cl414 hu a2
    let p30 := fun hu => cl465 hu p28 p29
    let p31 := of_not_ne (fun hu => cl458 p27 p22 hu p30 a0)
    let p32 := fun hu => cl339 hu p31
    let p33 := fun hu => cl462 hu p32 p28
    cl130 p25 p33 p29
  have cl476 : col 40 = 1 → col 14 ≠ 2 → col 16 ≠ 1 → col 33 ≠ 0 → col 26 ≠ 0 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl308 hu a0
    let p1 := of_not_ne (fun hu => cl58 hu p0 a1)
    let p2 := fun hu => cl301 p1 hu
    let p3 := fun hu => cl453 hu
    let p4 := fun hu => cl377 hu a0
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl369 hu p5
    let p7 := of_not_ne (fun hu => cl90 p2 hu p6)
    let p8 := fun hu => cl287 hu p7
    let p9 := of_not_ne (fun hu => cl50 hu p8 a5)
    let p10 := fun hu => cl283 p9 hu
    let p11 := fun hu => cl375 p5 hu
    let p12 := of_not_ne (fun hu => cl106 a4 hu p11)
    let p13 := fun hu => cl386 p12 hu
    let p14 := of_not_ne (fun hu => cl134 a3 p13 hu)
    let p15 := fun hu => cl321 hu p14
    cl66 p10 a2 p15
  have cl477 : col 31 = 0 → col 16 ≠ 1 → col 33 ≠ 0 → col 26 ≠ 0 → col 8 ≠ 1 → col 23 ≠ 0 → col 0 ≠ 0 → col 42 = 2 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl409 a0 hu
    let p1 := fun hu => cl432 hu a7
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl371 hu p2
    let p4 := of_not_ne (fun hu => cl94 a5 p3 hu)
    let p5 := fun hu => cl306 hu p4
    let p6 := fun hu => cl476 hu p5 a1 a2 a3 a8
    let p7 := fun hu => cl441 hu
    let p8 := fun hu => cl406 a0 hu
    let p9 := fun hu => cl414 hu a7
    let p10 := of_not_ne (fun hu => cl130 p8 hu p9)
    let p11 := fun hu => cl272 hu p10
    let p12 := of_not_ne (fun hu => cl42 p7 p11 hu)
    let p13 := fun hu => cl276 p12 hu
    let p14 := of_not_ne (fun hu => cl162 hu p6 p13)
    let p15 := fun hu => cl307 hu p14
    let p16 := of_not_ne (fun hu => cl58 p15 hu p5)
    let p17 := fun hu => cl188 hu p16
    let p18 := fun hu => cl256 hu p14
    let p19 := of_not_ne (fun hu => cl34 p18 a4 hu)
    let p20 := fun hu => cl183 hu p19
    cl2 a6 p17 p20
  have cl478 : col 8 = 0 → col 40 ≠ 1 → col 31 ≠ 0 → col 21 ≠ 0 → col 37 ≠ 1 → col 42 = 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl199 hu a0
    let p1 := fun hu => cl441 hu
    let p2 := fun hu => cl256 a0 hu
    let p3 := of_not_ne (fun hu => cl162 p2 a1 hu)
    let p4 := fun hu => cl276 hu p3
    let p5 := of_not_ne (fun hu => cl42 p1 hu p4)
    let p6 := fun hu => cl203 hu p5
    let p7 := of_not_ne (fun hu => cl10 p0 p6 hu)
    let p8 := fun hu => cl207 p7 hu
    let p9 := fun hu => cl414 hu a5
    let p10 := fun hu => cl465 hu p6 p9
    let p11 := fun hu => cl457 hu p8 a3 p10 p6
    let p12 := of_not_ne (fun hu => cl150 hu a4 p11)
    let p13 := fun hu => cl382 hu p12
    let p14 := fun hu => cl210 p7 hu
    let p15 := of_not_ne (fun hu => cl74 p10 hu p14)
    let p16 := fun hu => cl338 p15 hu
    let p17 := of_not_ne (fun hu => cl102 p13 p16 hu)
    let p18 := fun hu => cl432 hu a5
    let p19 := fun hu => cl471 hu p12 p18 a6
    let p20 := of_not_ne (fun hu => cl126 a2 p19 hu)
    cl381 p17 p20
  have cl479 : col 22 = 1 → col 16 ≠ 1 → col 33 ≠ 0 → col 26 ≠ 0 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl453 hu
    let p1 := fun hu => cl368 a0 hu
    let p2 := of_not_ne (fun hu => cl98 p0 p1 hu)
    let p3 := fun hu => cl375 p2 hu
    let p4 := of_not_ne (fun hu => cl106 a3 hu p3)
    let p5 := fun hu => cl386 p4 hu
    let p6 := fun hu => cl287 hu a0
    let p7 := of_not_ne (fun hu => cl50 hu p6 a4)
    let p8 := fun hu => cl283 p7 hu
    let p9 := of_not_ne (fun hu => cl66 p8 a1 hu)
    let p10 := fun hu => cl321 p9 hu
    cl134 a2 p5 p10
  have cl480 : col 16 ≠ 1 → col 39 = 0 → col 26 ≠ 0 → col 37 ≠ 1 → col 13 = 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl415 hu a1
    let p1 := fun hu => cl294 hu a6
    let p2 := fun hu => cl479 hu a0 p0 a2 p1
    let p3 := fun hu => cl453 hu
    let p4 := fun hu => cl460 hu p2 p1
    let p5 := of_not_ne (fun hu => cl106 a2 p4 hu)
    let p6 := fun hu => cl375 hu p5
    let p7 := of_not_ne (fun hu => cl98 p3 hu p6)
    let p8 := fun hu => cl377 p7 hu
    let p9 := fun hu => cl184 hu a4
    let p10 := fun hu => cl475 hu p9 a5 a6
    let p11 := fun hu => cl295 a4 hu
    let p12 := fun hu => cl477 hu a0 p0 a2 p10 p11 p9 a5 p1
    let p13 := fun hu => cl364 hu a1
    let p14 := fun hu => cl237 hu a6
    let p15 := fun hu => cl478 hu p8 p12 p13 a3 a5 p14
    let p16 := of_not_ne (fun hu => cl34 p15 p10 hu)
    let p17 := fun hu => cl258 p16 hu
    let p18 := of_not_ne (fun hu => cl162 hu p8 p17)
    let p19 := fun hu => cl307 hu p18
    let p20 := fun hu => cl183 hu p16
    let p21 := of_not_ne (fun hu => cl2 p9 hu p20)
    let p22 := fun hu => cl188 p21 hu
    let p23 := of_not_ne (fun hu => cl58 p19 p22 hu)
    let p24 := fun hu => cl303 p23 hu
    let p25 := of_not_ne (fun hu => cl90 hu p2 p24)
    let p26 := fun hu => cl328 hu p25
    let p27 := fun hu => cl306 p23 hu
    let p28 := of_not_ne (fun hu => cl94 p11 hu p27)
    let p29 := fun hu => cl332 hu p28
    let p30 := fun hu => cl336 hu a6
    cl70 p26 p29 p30
  have cl481 : col 39 = 0 → col 26 ≠ 0 → col 37 ≠ 1 → col 13 = 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl480 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl323 p0 hu
    let p2 := fun hu => cl429 hu a5
    let p3 := of_not_ne (fun hu => cl154 hu p1 p2)
    let p4 := fun hu => cl424 hu p3
    let p5 := fun hu => cl391 hu a0
    let p6 := fun hu => cl317 p0 hu
    let p7 := of_not_ne (fun hu => cl110 p5 p6 hu)
    let p8 := fun hu => cl390 p7 hu
    cl150 p4 a2 p8
  have cl482 : col 1 = 1 → col 3 ≠ 2 → col 8 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl191 a0 hu
    let p1 := of_not_ne (fun hu => cl14 hu p0 a1)
    let p2 := fun hu => cl211 p1 hu
    let p3 := fun hu => cl179 hu a0
    let p4 := of_not_ne (fun hu => cl2 a3 p3 hu)
    let p5 := fun hu => cl183 p4 hu
    cl34 p2 a2 p5
  have cl483 : col 16 = 1 → col 1 ≠ 1 → col 33 ≠ 2 → col 27 ≠ 2 → col 3 ≠ 2 → col 26 ≠ 0 → col 37 ≠ 1 → col 8 ≠ 1 → col 42 = 2 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl320 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu p0 a2)
    let p2 := fun hu => cl196 hu p1
    let p3 := of_not_ne (fun hu => cl6 p2 a1 hu)
    let p4 := fun hu => cl300 hu a8
    let p5 := of_not_ne (fun hu => cl448 p3 hu p4)
    let p6 := fun hu => cl188 p5 hu
    let p7 := fun hu => cl284 hu a0
    let p8 := of_not_ne (fun hu => cl50 hu p7 a9)
    let p9 := fun hu => cl286 p8 hu
    let p10 := fun hu => cl453 hu
    let p11 := fun hu => cl437 hu
    let p12 := fun hu => cl195 p3 hu
    let p13 := of_not_ne (fun hu => cl18 p11 hu p12)
    let p14 := fun hu => cl227 p13 hu
    let p15 := of_not_ne (fun hu => cl106 a5 p14 hu)
    let p16 := fun hu => cl375 hu p15
    let p17 := of_not_ne (fun hu => cl98 p10 hu p16)
    let p18 := fun hu => cl368 hu p17
    let p19 := of_not_ne (fun hu => cl90 p9 p18 hu)
    let p20 := fun hu => cl303 hu p19
    let p21 := of_not_ne (fun hu => cl58 hu p6 p20)
    let p22 := fun hu => cl307 p21 hu
    let p23 := fun hu => cl377 p17 hu
    let p24 := of_not_ne (fun hu => cl162 p22 p23 hu)
    let p25 := fun hu => cl258 hu p24
    let p26 := of_not_ne (fun hu => cl34 hu a7 p25)
    let p27 := fun hu => cl211 hu p26
    let p28 := of_not_ne (fun hu => cl14 p27 hu a4)
    let p29 := fun hu => cl215 p28 hu
    let p30 := fun hu => cl199 hu p26
    let p31 := fun hu => cl441 hu
    let p32 := fun hu => cl276 hu p24
    let p33 := of_not_ne (fun hu => cl42 p31 hu p32)
    let p34 := fun hu => cl203 hu p33
    let p35 := of_not_ne (fun hu => cl10 p30 p34 hu)
    let p36 := fun hu => cl207 p35 hu
    let p37 := of_not_ne (fun hu => cl62 hu p29 p36)
    let p38 := fun hu => cl317 a0 hu
    let p39 := of_not_ne (fun hu => cl110 hu p38 a3)
    let p40 := fun hu => cl388 p39 hu
    let p41 := of_not_ne (fun hu => cl150 p40 a6 hu)
    let p42 := fun hu => cl414 hu a8
    let p43 := fun hu => cl465 hu p34 p42
    let p44 := of_not_ne (fun hu => cl457 p41 p36 hu p43 p34)
    cl310 p37 p44
  have cl484 : col 40 ≠ 1 → col 15 ≠ 1 → col 8 = 0 → col 37 ≠ 1 → col 42 = 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl199 hu a2
    let p1 := fun hu => cl441 hu
    let p2 := fun hu => cl256 a2 hu
    let p3 := of_not_ne (fun hu => cl162 p2 a0 hu)
    let p4 := fun hu => cl276 hu p3
    let p5 := of_not_ne (fun hu => cl42 p1 hu p4)
    let p6 := fun hu => cl203 hu p5
    let p7 := of_not_ne (fun hu => cl10 p0 p6 hu)
    let p8 := fun hu => cl207 p7 hu
    let p9 := of_not_ne (fun hu => cl62 hu a1 p8)
    let p10 := fun hu => cl272 p5 hu
    let p11 := fun hu => cl414 hu a4
    let p12 := of_not_ne (fun hu => cl130 hu p10 p11)
    let p13 := fun hu => cl406 hu p12
    let p14 := of_not_ne (fun hu => cl478 a2 a0 p13 hu a3 a4 a5)
    cl310 p9 p14
  have cl485 : col 26 = 1 → col 1 ≠ 1 → col 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl386 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu p0 a2)
    let p2 := fun hu => cl196 hu p1
    let p3 := fun hu => cl437 hu
    let p4 := fun hu => cl227 hu a0
    let p5 := of_not_ne (fun hu => cl18 p3 p4 hu)
    let p6 := fun hu => cl195 hu p5
    cl6 p2 a1 p6
  have cl486 : col 14 = 2 → col 22 ≠ 1 → col 23 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl303 a0 hu
    let p1 := of_not_ne (fun hu => cl90 hu a1 p0)
    let p2 := fun hu => cl328 hu p1
    let p3 := fun hu => cl306 a0 hu
    let p4 := of_not_ne (fun hu => cl94 a2 hu p3)
    let p5 := fun hu => cl332 hu p4
    cl70 p2 p5 a3
  have cl487 : col 0 ≠ 1 → col 40 ≠ 1 → col 3 ≠ 2 → col 37 ≠ 1 → col 8 ≠ 1 → col 0 ≠ 0 → col 42 = 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl482 hu a2 a4 a5
    let p1 := of_not_ne (fun hu => cl2 a5 a0 hu)
    let p2 := fun hu => cl180 p1 hu
    let p3 := of_not_ne (fun hu => cl6 hu p0 p2)
    let p4 := fun hu => cl190 p3 hu
    let p5 := of_not_ne (fun hu => cl14 p4 hu a2)
    let p6 := fun hu => cl183 p1 hu
    let p7 := of_not_ne (fun hu => cl34 hu a4 p6)
    let p8 := of_not_ne (fun hu => cl484 a1 hu p7 a3 a6 a7)
    cl215 p5 p8
  have cl488 : col 26 ≠ 0 → col 37 ≠ 1 → col 39 ≠ 1 → col 13 = 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl184 hu a3
    let p1 := fun hu => cl475 hu p0 a4 a5
    let p2 := fun hu => cl453 hu
    let p3 := fun hu => cl481 hu a0 a1 a3 a4 a5
    let p4 := of_not_ne (fun hu => cl158 p3 a2 hu)
    let p5 := fun hu => cl219 hu p4
    let p6 := fun hu => cl482 hu p5 p1 p0
    let p7 := fun hu => cl417 hu p4
    let p8 := fun hu => cl485 hu p6 p7
    let p9 := of_not_ne (fun hu => cl106 a0 p8 hu)
    let p10 := fun hu => cl375 hu p9
    let p11 := of_not_ne (fun hu => cl98 p2 hu p10)
    let p12 := fun hu => cl377 p11 hu
    let p13 := fun hu => cl237 hu a5
    let p14 := of_not_ne (fun hu => cl487 hu p12 p5 a1 p1 p0 a4 p13)
    let p15 := fun hu => cl188 p14 hu
    let p16 := fun hu => cl368 hu p11
    let p17 := fun hu => cl295 a3 hu
    let p18 := fun hu => cl336 hu a5
    let p19 := fun hu => cl486 hu p16 p17 p18
    let p20 := of_not_ne (fun hu => cl58 hu p15 p19)
    let p21 := fun hu => cl307 p20 hu
    let p22 := of_not_ne (fun hu => cl162 p21 p12 hu)
    let p23 := fun hu => cl258 hu p22
    let p24 := of_not_ne (fun hu => cl34 hu p1 p23)
    let p25 := fun hu => cl211 hu p24
    let p26 := of_not_ne (fun hu => cl14 p25 hu p5)
    let p27 := of_not_ne (fun hu => cl484 p12 hu p24 a1 a4 p13)
    cl215 p26 p27
  have cl489 : col 40 = 2 → col 40 ≠ 1 → col 37 ≠ 1 → col 39 ≠ 1 → col 8 ≠ 1 → col 42 = 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl258 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu a4 p0)
    let p2 := fun hu => cl441 hu
    let p3 := fun hu => cl276 hu a0
    let p4 := of_not_ne (fun hu => cl42 p2 hu p3)
    let p5 := fun hu => cl272 p4 hu
    let p6 := fun hu => cl414 hu a5
    let p7 := of_not_ne (fun hu => cl130 hu p5 p6)
    let p8 := fun hu => cl406 hu p7
    let p9 := of_not_ne (fun hu => cl478 p1 a1 p8 hu a2 a5 a6)
    let p10 := fun hu => cl364 p9 hu
    let p11 := fun hu => cl211 hu p1
    let p12 := of_not_ne (fun hu => cl484 a1 hu p1 a2 a5 a6)
    let p13 := fun hu => cl215 hu p12
    let p14 := of_not_ne (fun hu => cl14 p11 p13 hu)
    let p15 := fun hu => cl219 p14 hu
    cl158 p10 a3 p15
  have cl490 : col 40 = 0 → col 14 ≠ 2 → col 8 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl307 hu a0
    let p1 := of_not_ne (fun hu => cl58 p0 hu a1)
    let p2 := fun hu => cl188 hu p1
    let p3 := fun hu => cl256 hu a0
    let p4 := of_not_ne (fun hu => cl34 p3 a2 hu)
    let p5 := fun hu => cl183 hu p4
    cl2 a3 p2 p5
  have cl491 : col 8 = 2 → col 40 ≠ 0 → col 14 ≠ 2 → col 22 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl183 hu a0
    let p1 := of_not_ne (fun hu => cl2 a4 hu p0)
    let p2 := fun hu => cl188 p1 hu
    let p3 := of_not_ne (fun hu => cl58 hu p2 a2)
    let p4 := fun hu => cl301 p3 hu
    let p5 := fun hu => cl453 hu
    let p6 := fun hu => cl258 a0 hu
    let p7 := of_not_ne (fun hu => cl162 a1 hu p6)
    let p8 := fun hu => cl377 hu p7
    let p9 := of_not_ne (fun hu => cl98 p5 p8 hu)
    let p10 := fun hu => cl369 hu p9
    cl90 p4 a3 p10
  have cl492 : col 40 = 1 → col 14 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl308 hu a0
    let p1 := of_not_ne (fun hu => cl58 hu p0 a1)
    let p2 := fun hu => cl301 p1 hu
    let p3 := fun hu => cl453 hu
    let p4 := fun hu => cl377 hu a0
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl369 hu p5
    cl90 p2 a2 p6
  have cl493 : col 37 ≠ 1 → col 39 ≠ 1 → col 13 = 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl488 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl289 hu p0
    let p2 := fun hu => cl294 hu a4
    let p3 := of_not_ne (fun hu => cl50 p1 hu p2)
    let p4 := fun hu => cl287 p3 hu
    let p5 := fun hu => cl295 a2 hu
    let p6 := fun hu => cl336 hu a4
    let p7 := fun hu => cl486 hu p4 p5 p6
    let p8 := fun hu => cl184 hu a2
    let p9 := fun hu => cl475 hu p8 a3 a4
    let p10 := fun hu => cl490 hu p7 p9 p8
    let p11 := fun hu => cl492 hu p7 p4
    let p12 := of_not_ne (fun hu => cl162 p10 p11 hu)
    let p13 := fun hu => cl237 hu a4
    cl489 p12 p11 a0 a1 p9 a3 p13
  have cl494 : col 39 = 2 → col 15 ≠ 2 → col 3 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl366 hu a0
    let p1 := of_not_ne (fun hu => cl86 hu a3 p0)
    let p2 := fun hu => cl310 hu p1
    let p3 := fun hu => cl219 hu a0
    let p4 := of_not_ne (fun hu => cl14 a2 hu p3)
    let p5 := fun hu => cl215 p4 hu
    cl62 p2 p5 a1
  have cl495 : col 22 ≠ 1 → col 40 ≠ 1 → col 37 = 1 → col 39 ≠ 1 → col 8 ≠ 1 → col 23 ≠ 0 → col 0 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl336 hu a7
    let p1 := fun hu => cl486 hu a0 a5 p0
    let p2 := fun hu => cl490 hu p1 a4 a6
    let p3 := fun hu => cl491 hu p2 p1 a0 a6
    let p4 := of_not_ne (fun hu => cl34 hu a4 p3)
    let p5 := fun hu => cl199 hu p4
    let p6 := fun hu => cl441 hu
    let p7 := of_not_ne (fun hu => cl162 p2 a1 hu)
    let p8 := fun hu => cl276 hu p7
    let p9 := of_not_ne (fun hu => cl42 p6 hu p8)
    let p10 := fun hu => cl203 hu p9
    let p11 := of_not_ne (fun hu => cl10 p5 p10 hu)
    let p12 := fun hu => cl207 p11 hu
    let p13 := fun hu => cl211 hu p4
    let p14 := fun hu => cl362 hu a2
    let p15 := fun hu => cl494 hu p12 p13 p14
    let p16 := of_not_ne (fun hu => cl158 hu a3 p15)
    let p17 := fun hu => cl415 hu p16
    let p18 := fun hu => cl429 hu a7
    let p19 := of_not_ne (fun hu => cl473 a2 p15 hu p17 p18)
    let p20 := fun hu => cl284 hu p19
    let p21 := fun hu => cl294 hu a7
    let p22 := of_not_ne (fun hu => cl50 hu p20 p21)
    let p23 := fun hu => cl289 p22 hu
    let p24 := fun hu => cl460 hu a0 p21
    let p25 := fun hu => cl320 p19 hu
    let p26 := of_not_ne (fun hu => cl134 p17 p25 hu)
    let p27 := fun hu => cl387 hu p26
    cl106 p23 p24 p27
  have cl496 : col 40 ≠ 1 → col 39 ≠ 1 → col 13 = 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl295 a2 hu
    let p1 := of_not_ne (fun hu => cl493 hu a1 a2 a3 a4)
    let p2 := fun hu => cl184 hu a2
    let p3 := fun hu => cl475 hu p2 a3 a4
    let p4 := of_not_ne (fun hu => cl495 hu a0 p1 a1 p3 p0 p2 a4)
    let p5 := fun hu => cl287 hu p4
    let p6 := fun hu => cl294 hu a4
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl289 p7 hu
    let p9 := fun hu => cl453 hu
    let p10 := fun hu => cl368 p4 hu
    let p11 := of_not_ne (fun hu => cl98 p9 p10 hu)
    let p12 := fun hu => cl375 p11 hu
    let p13 := of_not_ne (fun hu => cl106 p8 hu p12)
    let p14 := of_not_ne (fun hu => cl468 p13 hu a0 p6)
    let p15 := fun hu => cl306 p14 hu
    let p16 := of_not_ne (fun hu => cl94 p0 hu p15)
    let p17 := fun hu => cl371 p16 hu
    let p18 := fun hu => cl432 hu a3
    let p19 := of_not_ne (fun hu => cl166 hu p17 p18)
    let p20 := fun hu => cl409 hu p19
    let p21 := fun hu => cl378 p11 hu
    let p22 := of_not_ne (fun hu => cl162 hu a0 p21)
    let p23 := fun hu => cl256 hu p22
    let p24 := of_not_ne (fun hu => cl34 p23 p3 hu)
    let p25 := fun hu => cl213 hu p24
    let p26 := fun hu => cl482 hu p25 p3 p2
    let p27 := fun hu => cl220 hu a2
    let p28 := fun hu => cl227 hu p13
    let p29 := of_not_ne (fun hu => cl18 p27 p28 hu)
    let p30 := fun hu => cl195 hu p29
    let p31 := of_not_ne (fun hu => cl6 hu p26 p30)
    let p32 := fun hu => cl190 p31 hu
    let p33 := of_not_ne (fun hu => cl14 p32 hu p25)
    let p34 := fun hu => cl215 p33 hu
    let p35 := of_not_ne (fun hu => cl485 p13 p26 hu)
    let p36 := fun hu => cl417 p35 hu
    let p37 := of_not_ne (fun hu => cl158 hu a1 p36)
    let p38 := fun hu => cl364 hu p37
    let p39 := fun hu => cl362 hu p1
    let p40 := of_not_ne (fun hu => cl86 p38 p39 hu)
    let p41 := fun hu => cl312 hu p40
    let p42 := of_not_ne (fun hu => cl62 hu p34 p41)
    let p43 := fun hu => cl205 hu p42
    let p44 := fun hu => cl201 hu p24
    let p45 := of_not_ne (fun hu => cl10 p43 hu p44)
    let p46 := fun hu => cl209 p45 hu
    let p47 := fun hu => cl313 p42 hu
    let p48 := fun hu => cl422 hu p1
    let p49 := of_not_ne (fun hu => cl142 p47 p48 hu)
    let p50 := fun hu => cl345 hu p49
    let p51 := of_not_ne (fun hu => cl74 hu p46 p50)
    let p52 := fun hu => cl340 p51 hu
    let p53 := fun hu => cl414 hu a3
    let p54 := of_not_ne (fun hu => cl130 p52 hu p53)
    let p55 := fun hu => cl407 hu p54
    let p56 := fun hu => cl337 p51 hu
    let p57 := fun hu => cl383 hu p1
    let p58 := of_not_ne (fun hu => cl102 p56 p57 hu)
    let p59 := fun hu => cl381 p58 hu
    cl126 p20 p55 p59
  have cl497 : col 31 = 0 → col 20 ≠ 0 → col 28 ≠ 1 → col 41 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl409 a0 hu
    let p1 := of_not_ne (fun hu => cl166 p0 hu a3)
    let p2 := fun hu => cl359 hu p1
    let p3 := fun hu => cl394 hu a0
    let p4 := of_not_ne (fun hu => cl114 p3 a2 hu)
    let p5 := fun hu => cl357 hu p4
    cl82 a1 p2 p5
  have cl498 : col 15 = 0 → col 18 ≠ 0 → col 2 ≠ 2 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl205 hu a0
    let p1 := of_not_ne (fun hu => cl10 p0 hu a2)
    let p2 := fun hu => cl209 p1 hu
    let p3 := fun hu => cl313 a0 hu
    let p4 := of_not_ne (fun hu => cl142 p3 a3 hu)
    let p5 := fun hu => cl345 hu p4
    cl74 a1 p2 p5
  have cl499 : col 22 ≠ 1 → col 40 = 1 → col 23 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl486 hu a0 a2 a3
    cl492 a1 p0 a0
  have cl500 : col 18 = 0 → col 31 ≠ 0 → col 25 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl340 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a3)
    let p2 := fun hu => cl407 hu p1
    let p3 := fun hu => cl337 a0 hu
    let p4 := of_not_ne (fun hu => cl102 p3 a2 hu)
    let p5 := fun hu => cl381 p4 hu
    cl126 a1 p2 p5
  have cl501 : col 3 ≠ 2 → col 15 ≠ 0 → col 26 = 1 → col 21 ≠ 1 → col 39 ≠ 1 → col 8 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl482 hu a0 a5 a6
    let p1 := fun hu => cl437 hu
    let p2 := fun hu => cl227 hu a2
    let p3 := of_not_ne (fun hu => cl18 p1 p2 hu)
    let p4 := fun hu => cl195 hu p3
    let p5 := of_not_ne (fun hu => cl6 hu p0 p4)
    let p6 := fun hu => cl190 p5 hu
    let p7 := of_not_ne (fun hu => cl14 p6 hu a0)
    let p8 := fun hu => cl215 p7 hu
    let p9 := of_not_ne (fun hu => cl485 a2 p0 hu)
    let p10 := fun hu => cl417 p9 hu
    let p11 := of_not_ne (fun hu => cl158 hu a4 p10)
    let p12 := fun hu => cl364 hu p11
    let p13 := of_not_ne (fun hu => cl86 p12 a3 hu)
    let p14 := fun hu => cl312 hu p13
    cl62 a1 p8 p14
  have cl502 : col 39 ≠ 1 → col 13 = 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl184 hu a1
    let p1 := fun hu => cl475 hu p0 a2 a3
    let p2 := of_not_ne (fun hu => cl493 hu a0 a1 a2 a3)
    let p3 := fun hu => cl233 hu p2
    let p4 := fun hu => cl237 hu a3
    let p5 := of_not_ne (fun hu => cl22 hu p3 p4)
    let p6 := fun hu => cl229 p5 hu
    let p7 := fun hu => cl398 hu p2
    let p8 := fun hu => cl432 hu a2
    let p9 := fun hu => cl497 hu p6 p7 p8
    let p10 := fun hu => cl383 hu p2
    let p11 := fun hu => cl414 hu a2
    let p12 := fun hu => cl500 hu p9 p10 p11
    let p13 := fun hu => cl441 hu
    let p14 := of_not_ne (fun hu => cl496 hu a0 a1 a2 a3)
    let p15 := fun hu => cl275 hu p14
    let p16 := of_not_ne (fun hu => cl42 p13 p15 hu)
    let p17 := fun hu => cl204 hu p16
    let p18 := fun hu => cl422 hu p2
    let p19 := fun hu => cl498 hu p12 p17 p18
    let p20 := fun hu => cl295 a1 hu
    let p21 := fun hu => cl336 hu a3
    let p22 := of_not_ne (fun hu => cl499 hu p14 p20 p21)
    let p23 := fun hu => cl287 hu p22
    let p24 := fun hu => cl294 hu a3
    let p25 := of_not_ne (fun hu => cl50 hu p23 p24)
    let p26 := fun hu => cl289 p25 hu
    let p27 := fun hu => cl453 hu
    let p28 := fun hu => cl368 p22 hu
    let p29 := of_not_ne (fun hu => cl98 p27 p28 hu)
    let p30 := fun hu => cl375 p29 hu
    let p31 := of_not_ne (fun hu => cl106 p26 hu p30)
    let p32 := fun hu => cl362 hu p2
    let p33 := of_not_ne (fun hu => cl501 hu p19 p31 p32 a0 p1 p0)
    let p34 := fun hu => cl213 p33 hu
    let p35 := of_not_ne (fun hu => cl34 hu p1 p34)
    let p36 := fun hu => cl199 hu p35
    let p37 := fun hu => cl216 p33 hu
    let p38 := of_not_ne (fun hu => cl62 p19 hu p37)
    let p39 := fun hu => cl206 hu p38
    cl10 p36 p39 p17
  have cl503 : col 8 = 2 → col 33 ≠ 1 → col 3 ≠ 1 → col 8 ≠ 1 → col 23 ≠ 0 → col 0 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl453 hu
    let p1 := fun hu => cl213 hu a0
    let p2 := of_not_ne (fun hu => cl14 hu a2 p1)
    let p3 := fun hu => cl190 hu p2
    let p4 := fun hu => cl482 hu p1 a3 a5
    let p5 := of_not_ne (fun hu => cl6 p3 p4 hu)
    let p6 := fun hu => cl198 p5 hu
    let p7 := of_not_ne (fun hu => cl134 hu a1 p6)
    let p8 := fun hu => cl385 hu p7
    let p9 := fun hu => cl485 hu p4 p6
    let p10 := of_not_ne (fun hu => cl106 p8 p9 hu)
    let p11 := fun hu => cl375 hu p10
    let p12 := of_not_ne (fun hu => cl98 p0 hu p11)
    let p13 := fun hu => cl368 hu p12
    let p14 := fun hu => cl486 hu p13 a4 a6
    let p15 := fun hu => cl490 hu p14 a3 a5
    cl491 a0 p15 p14 p13 a5
  have cl504 : col 2 ≠ 2 → col 18 ≠ 0 → col 35 ≠ 1 → col 15 ≠ 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl498 hu a1 a0 a2
    let p1 := of_not_ne (fun hu => cl10 a4 hu a0)
    let p2 := fun hu => cl206 p1 hu
    cl62 p0 p2 a3
  have cl505 : col 26 = 2 → col 1 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl387 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu a2 p0)
    let p2 := fun hu => cl196 hu p1
    let p3 := fun hu => cl437 hu
    let p4 := fun hu => cl228 hu a0
    let p5 := of_not_ne (fun hu => cl18 p3 hu p4)
    let p6 := fun hu => cl194 hu p5
    cl6 p2 p6 a1
  have cl506 : col 37 = 1 → col 13 = 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl184 hu a1
    let p1 := fun hu => cl475 hu p0 a2 a3
    let p2 := of_not_ne (fun hu => cl502 hu a1 a2 a3)
    let p3 := fun hu => cl416 hu p2
    let p4 := fun hu => cl218 hu p2
    let p5 := fun hu => cl295 a1 hu
    let p6 := fun hu => cl336 hu a3
    let p7 := fun hu => cl503 hu p3 p4 p1 p5 p0 p6
    let p8 := of_not_ne (fun hu => cl34 hu p1 p7)
    let p9 := fun hu => cl256 p8 hu
    let p10 := fun hu => cl441 hu
    let p11 := fun hu => cl233 hu a0
    let p12 := fun hu => cl237 hu a3
    let p13 := of_not_ne (fun hu => cl22 hu p11 p12)
    let p14 := fun hu => cl229 p13 hu
    let p15 := fun hu => cl398 hu a0
    let p16 := fun hu => cl432 hu a2
    let p17 := fun hu => cl497 hu p14 p15 p16
    let p18 := fun hu => cl383 hu a0
    let p19 := fun hu => cl414 hu a2
    let p20 := fun hu => cl500 hu p17 p18 p19
    let p21 := fun hu => cl422 hu a0
    let p22 := fun hu => cl211 hu p8
    let p23 := of_not_ne (fun hu => cl14 p22 p4 hu)
    let p24 := fun hu => cl216 p23 hu
    let p25 := fun hu => cl199 hu p8
    let p26 := of_not_ne (fun hu => cl504 hu p20 p21 p24 p25)
    let p27 := fun hu => cl204 p26 hu
    let p28 := of_not_ne (fun hu => cl42 p10 hu p27)
    let p29 := fun hu => cl275 p28 hu
    let p30 := of_not_ne (fun hu => cl162 p9 p29 hu)
    let p31 := fun hu => cl309 hu p30
    let p32 := fun hu => cl294 hu a3
    let p33 := fun hu => cl468 hu p31 p29 p32
    let p34 := fun hu => cl192 hu p23
    let p35 := fun hu => cl505 hu p34 p3
    let p36 := of_not_ne (fun hu => cl106 hu p33 p35)
    let p37 := fun hu => cl289 hu p36
    let p38 := of_not_ne (fun hu => cl50 p37 hu p32)
    let p39 := fun hu => cl161 p2 hu
    let p40 := fun hu => cl385 p36 hu
    let p41 := fun hu => cl429 hu a3
    let p42 := of_not_ne (fun hu => cl473 a0 p39 hu p40 p41)
    cl284 p38 p42
  have cl507 : col 26 = 0 → col 13 = 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl289 hu a0
    let p1 := fun hu => cl294 hu a3
    let p2 := of_not_ne (fun hu => cl50 p0 hu p1)
    let p3 := fun hu => cl284 p2 hu
    let p4 := fun hu => cl385 a0 hu
    let p5 := of_not_ne (fun hu => cl502 hu a1 a2 a3)
    let p6 := fun hu => cl416 hu p5
    let p7 := of_not_ne (fun hu => cl134 p4 p6 hu)
    let p8 := fun hu => cl321 hu p7
    let p9 := of_not_ne (fun hu => cl66 hu p3 p8)
    let p10 := fun hu => cl316 p9 hu
    let p11 := fun hu => cl392 hu p5
    let p12 := of_not_ne (fun hu => cl110 p10 p11 hu)
    let p13 := fun hu => cl506 hu a1 a2 a3
    let p14 := fun hu => cl441 hu
    let p15 := fun hu => cl287 p2 hu
    let p16 := fun hu => cl295 a1 hu
    let p17 := fun hu => cl336 hu a3
    let p18 := fun hu => cl486 hu p15 p16 p17
    let p19 := fun hu => cl474 a0 hu a2 a3
    let p20 := fun hu => cl184 hu a1
    let p21 := fun hu => cl490 hu p18 p19 p20
    let p22 := fun hu => cl492 hu p18 p15
    let p23 := of_not_ne (fun hu => cl162 p21 p22 hu)
    let p24 := fun hu => cl276 hu p23
    let p25 := of_not_ne (fun hu => cl42 p14 hu p24)
    let p26 := fun hu => cl203 hu p25
    let p27 := fun hu => cl414 hu a2
    let p28 := of_not_ne (fun hu => cl464 p5 p13 p10 hu p26 p27)
    let p29 := fun hu => cl432 hu a2
    let p30 := fun hu => cl237 hu a3
    let p31 := fun hu => cl471 p28 hu p29 p30
    let p32 := of_not_ne (fun hu => cl150 p31 p13 hu)
    cl390 p12 p32
  have cl508 : col 13 = 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl507 hu a0 a1 a2
    let p1 := fun hu => cl184 hu a0
    let p2 := fun hu => cl475 hu p1 a1 a2
    let p3 := of_not_ne (fun hu => cl502 hu a0 a1 a2)
    let p4 := fun hu => cl416 hu p3
    let p5 := fun hu => cl218 hu p3
    let p6 := fun hu => cl295 a0 hu
    let p7 := fun hu => cl336 hu a2
    let p8 := fun hu => cl503 hu p4 p5 p2 p6 p1 p7
    let p9 := of_not_ne (fun hu => cl34 hu p2 p8)
    let p10 := fun hu => cl211 hu p9
    let p11 := of_not_ne (fun hu => cl14 p10 p5 hu)
    let p12 := fun hu => cl192 hu p11
    let p13 := fun hu => cl505 hu p12 p4
    let p14 := of_not_ne (fun hu => cl106 p0 hu p13)
    let p15 := fun hu => cl290 hu p14
    let p16 := fun hu => cl294 hu a2
    let p17 := of_not_ne (fun hu => cl50 hu p15 p16)
    let p18 := fun hu => cl283 p17 hu
    let p19 := fun hu => cl506 hu a0 a1 a2
    let p20 := fun hu => cl199 hu p9
    let p21 := fun hu => cl441 hu
    let p22 := fun hu => cl256 p9 hu
    let p23 := fun hu => cl453 hu
    let p24 := fun hu => cl374 hu p14
    let p25 := of_not_ne (fun hu => cl98 p23 p24 hu)
    let p26 := fun hu => cl378 p25 hu
    let p27 := of_not_ne (fun hu => cl162 p22 hu p26)
    let p28 := fun hu => cl275 hu p27
    let p29 := of_not_ne (fun hu => cl42 p21 p28 hu)
    let p30 := fun hu => cl204 hu p29
    let p31 := of_not_ne (fun hu => cl10 p20 hu p30)
    let p32 := fun hu => cl206 p31 hu
    let p33 := fun hu => cl216 p11 hu
    let p34 := of_not_ne (fun hu => cl62 hu p32 p33)
    let p35 := fun hu => cl310 p34 hu
    let p36 := fun hu => cl365 hu p3
    let p37 := of_not_ne (fun hu => cl86 p35 p36 hu)
    let p38 := fun hu => cl363 p37 hu
    let p39 := of_not_ne (fun hu => cl150 hu p19 p38)
    let p40 := fun hu => cl424 p39 hu
    let p41 := fun hu => cl429 hu a2
    let p42 := of_not_ne (fun hu => cl154 p40 hu p41)
    let p43 := fun hu => cl323 hu p42
    let p44 := fun hu => cl388 hu p39
    let p45 := fun hu => cl392 hu p3
    let p46 := of_not_ne (fun hu => cl110 p44 p45 hu)
    let p47 := fun hu => cl318 hu p46
    cl66 p18 p43 p47
  have cl509 : col 16 ≠ 1 → col 37 ≠ 1 → col 15 ≠ 1 → col 0 ≠ 0 → col 8 ≠ 1 → col 26 = 1 → col 26 ≠ 0 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl460 a5 hu a7)
    let p1 := of_not_ne (fun hu => cl479 p0 a0 hu a6 a7)
    let p2 := fun hu => cl415 p1 hu
    let p3 := fun hu => cl136 p1 hu
    let p4 := of_not_ne (fun hu => cl485 a5 hu p3)
    let p5 := of_not_ne (fun hu => cl482 p4 hu a4 a3)
    let p6 := fun hu => cl219 p5 hu
    let p7 := of_not_ne (fun hu => cl158 p2 hu p6)
    let p8 := fun hu => cl392 hu p7
    let p9 := fun hu => cl290 hu a5
    let p10 := of_not_ne (fun hu => cl50 hu p9 a7)
    let p11 := fun hu => cl283 p10 hu
    let p12 := of_not_ne (fun hu => cl66 p11 a0 hu)
    let p13 := fun hu => cl318 p12 hu
    let p14 := of_not_ne (fun hu => cl110 hu p8 p13)
    let p15 := fun hu => cl388 p14 hu
    let p16 := fun hu => cl216 p5 hu
    let p17 := of_not_ne (fun hu => cl62 hu a2 p16)
    let p18 := fun hu => cl310 p17 hu
    let p19 := fun hu => cl365 hu p7
    let p20 := of_not_ne (fun hu => cl86 p18 p19 hu)
    let p21 := fun hu => cl363 p20 hu
    cl150 p15 a1 p21
  have cl510 : col 39 = 1 → col 21 ≠ 2 → col 15 ≠ 1 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl365 hu a0
    let p1 := of_not_ne (fun hu => cl86 hu p0 a1)
    let p2 := fun hu => cl310 hu p1
    let p3 := fun hu => cl218 hu a0
    let p4 := of_not_ne (fun hu => cl14 a3 p3 hu)
    let p5 := fun hu => cl216 p4 hu
    cl62 p2 a2 p5
  have cl511 : col 37 ≠ 1 → col 26 ≠ 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl508 hu a2 a3
    let p2 := fun hu => cl300 hu a2
    let p3 := of_not_ne (fun hu => cl54 p1 hu p2)
    let p4 := fun hu => cl221 hu p3
    let p5 := of_not_ne (fun hu => cl18 p0 p4 hu)
    let p6 := fun hu => cl228 p5 hu
    let p7 := of_not_ne (fun hu => cl106 a1 hu p6)
    let p8 := fun hu => cl294 hu a3
    let p9 := of_not_ne (fun hu => cl460 p7 hu p8)
    let p10 := fun hu => cl329 hu p9
    let p11 := fun hu => cl336 hu a3
    let p12 := of_not_ne (fun hu => cl70 hu p10 p11)
    let p13 := fun hu => cl331 p12 hu
    let p14 := fun hu => cl296 p3 hu
    let p15 := of_not_ne (fun hu => cl94 p13 p14 hu)
    let p16 := fun hu => cl306 hu p15
    let p17 := of_not_ne (fun hu => cl468 p7 p16 hu p8)
    let p18 := fun hu => cl257 hu p17
    let p19 := fun hu => cl302 hu p9
    let p20 := of_not_ne (fun hu => cl58 hu p19 p16)
    let p21 := fun hu => cl187 hu p20
    let p22 := fun hu => cl185 hu p3
    let p23 := of_not_ne (fun hu => cl2 p21 p22 hu)
    let p24 := fun hu => cl183 p23 hu
    let p25 := of_not_ne (fun hu => cl34 hu p18 p24)
    let p26 := fun hu => cl199 hu p25
    let p27 := fun hu => cl441 hu
    let p28 := fun hu => cl275 hu p17
    let p29 := of_not_ne (fun hu => cl42 p27 p28 hu)
    let p30 := fun hu => cl204 hu p29
    let p31 := of_not_ne (fun hu => cl10 p26 hu p30)
    let p32 := fun hu => cl206 p31 hu
    let p33 := of_not_ne (fun hu => cl509 hu a0 p32 p21 p18 p7 a1 p8)
    let p34 := fun hu => cl317 p33 hu
    let p35 := fun hu => cl323 p33 hu
    let p36 := fun hu => cl429 hu a3
    let p37 := of_not_ne (fun hu => cl154 hu p35 p36)
    let p38 := fun hu => cl424 hu p37
    let p39 := of_not_ne (fun hu => cl150 p38 a0 hu)
    let p40 := fun hu => cl390 hu p39
    let p41 := of_not_ne (fun hu => cl110 hu p34 p40)
    let p42 := fun hu => cl391 p41 hu
    let p43 := fun hu => cl363 hu p39
    let p44 := fun hu => cl211 hu p25
    let p45 := fun hu => cl510 hu p43 p32 p44
    let p46 := of_not_ne (fun hu => cl158 p42 p45 hu)
    let p47 := fun hu => cl219 hu p46
    let p48 := fun hu => cl482 hu p47 p18 p21
    let p49 := fun hu => cl417 hu p46
    cl483 p33 p48 p49 p40 p47 a1 a0 p18 a2 p8
  have cl512 : col 26 ≠ 0 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl437 hu
    let p2 := fun hu => cl508 hu a1 a2
    let p3 := fun hu => cl300 hu a1
    let p4 := of_not_ne (fun hu => cl54 p2 hu p3)
    let p5 := fun hu => cl221 hu p4
    let p6 := of_not_ne (fun hu => cl18 p1 p5 hu)
    let p7 := fun hu => cl228 p6 hu
    let p8 := of_not_ne (fun hu => cl106 a0 hu p7)
    let p9 := fun hu => cl294 hu a2
    let p10 := of_not_ne (fun hu => cl460 p8 hu p9)
    let p11 := fun hu => cl329 hu p10
    let p12 := fun hu => cl336 hu a2
    let p13 := of_not_ne (fun hu => cl70 hu p11 p12)
    let p14 := fun hu => cl331 p13 hu
    let p15 := fun hu => cl296 p4 hu
    let p16 := of_not_ne (fun hu => cl94 p14 p15 hu)
    let p17 := fun hu => cl306 hu p16
    let p18 := of_not_ne (fun hu => cl468 p8 p17 hu p9)
    let p19 := fun hu => cl275 hu p18
    let p20 := of_not_ne (fun hu => cl42 p0 p19 hu)
    let p21 := fun hu => cl204 hu p20
    let p22 := of_not_ne (fun hu => cl511 hu a0 a1 a2)
    let p23 := fun hu => cl233 hu p22
    let p24 := fun hu => cl237 hu a2
    let p25 := of_not_ne (fun hu => cl22 hu p23 p24)
    let p26 := fun hu => cl229 p25 hu
    let p27 := fun hu => cl398 hu p22
    let p28 := fun hu => cl432 hu a1
    let p29 := fun hu => cl497 hu p26 p27 p28
    let p30 := fun hu => cl383 hu p22
    let p31 := fun hu => cl414 hu a1
    let p32 := fun hu => cl500 hu p29 p30 p31
    let p33 := fun hu => cl422 hu p22
    let p34 := fun hu => cl257 hu p18
    let p35 := fun hu => cl302 hu p10
    let p36 := of_not_ne (fun hu => cl58 hu p35 p17)
    let p37 := fun hu => cl187 hu p36
    let p38 := fun hu => cl185 hu p4
    let p39 := of_not_ne (fun hu => cl2 p37 p38 hu)
    let p40 := fun hu => cl183 p39 hu
    let p41 := of_not_ne (fun hu => cl34 hu p34 p40)
    let p42 := fun hu => cl199 hu p41
    let p43 := of_not_ne (fun hu => cl504 p21 p32 p33 hu p42)
    let p44 := fun hu => cl216 hu p43
    let p45 := fun hu => cl498 hu p32 p21 p33
    let p46 := fun hu => cl362 hu p22
    let p47 := of_not_ne (fun hu => cl501 p44 p45 p8 p46 hu p34 p37)
    let p48 := fun hu => cl312 p43 hu
    let p49 := fun hu => cl65 hu p43
    let p50 := fun hu => cl211 hu p41
    cl510 p47 p48 p49 p50
  have cl513 : col 39 = 1 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl512 hu a1 a2)
    let p1 := fun hu => cl474 p0 hu a1 a2
    let p2 := fun hu => cl289 hu p0
    let p3 := fun hu => cl294 hu a2
    let p4 := of_not_ne (fun hu => cl50 p2 hu p3)
    let p5 := fun hu => cl284 p4 hu
    let p6 := fun hu => cl385 p0 hu
    let p7 := fun hu => cl416 hu a0
    let p8 := of_not_ne (fun hu => cl134 p6 p7 hu)
    let p9 := fun hu => cl321 hu p8
    let p10 := of_not_ne (fun hu => cl66 hu p5 p9)
    let p11 := fun hu => cl316 p10 hu
    let p12 := fun hu => cl392 hu a0
    let p13 := of_not_ne (fun hu => cl110 p11 p12 hu)
    let p14 := fun hu => cl390 p13 hu
    let p15 := fun hu => cl365 hu a0
    let p16 := fun hu => cl161 a0 hu
    let p17 := fun hu => cl429 hu a2
    let p18 := fun hu => cl473 hu p16 p5 p6 p17
    let p19 := of_not_ne (fun hu => cl150 hu p18 p14)
    let p20 := fun hu => cl432 hu a1
    let p21 := fun hu => cl237 hu a2
    let p22 := fun hu => cl471 hu p19 p20 p21
    let p23 := fun hu => cl414 hu a1
    let p24 := of_not_ne (fun hu => cl463 p14 p15 p18 p22 hu p23)
    let p25 := fun hu => cl206 p24 hu
    let p26 := fun hu => cl361 hu p19
    let p27 := of_not_ne (fun hu => cl86 p26 p15 hu)
    let p28 := fun hu => cl312 hu p27
    let p29 := of_not_ne (fun hu => cl62 hu p25 p28)
    let p30 := fun hu => cl214 hu p29
    let p31 := fun hu => cl218 hu a0
    let p32 := of_not_ne (fun hu => cl14 p30 p31 hu)
    let p33 := fun hu => cl213 p32 hu
    let p34 := of_not_ne (fun hu => cl34 hu p1 p33)
    let p35 := fun hu => cl181 hu p34
    let p36 := fun hu => cl508 hu a1 a2
    let p37 := fun hu => cl300 hu a1
    let p38 := of_not_ne (fun hu => cl54 p36 hu p37)
    let p39 := fun hu => cl185 hu p38
    let p40 := of_not_ne (fun hu => cl2 p35 p39 hu)
    let p41 := of_not_ne (fun hu => cl484 hu p25 p34 p18 a1 p21)
    let p42 := fun hu => cl287 p4 hu
    let p43 := of_not_ne (fun hu => cl492 p41 hu p42)
    cl189 p40 p43
  have cl514 : col 3 = 2 → col 15 ≠ 1 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl512 hu a2 a3)
    let p1 := fun hu => cl474 p0 hu a2 a3
    let p2 := fun hu => cl213 a0 hu
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl181 hu p3
    let p5 := fun hu => cl508 hu a2 a3
    let p6 := fun hu => cl300 hu a2
    let p7 := of_not_ne (fun hu => cl54 p5 hu p6)
    let p8 := fun hu => cl185 hu p7
    let p9 := of_not_ne (fun hu => cl2 p4 p8 hu)
    let p10 := fun hu => cl219 a0 hu
    let p11 := fun hu => cl289 hu p0
    let p12 := fun hu => cl294 hu a3
    let p13 := of_not_ne (fun hu => cl50 p11 hu p12)
    let p14 := fun hu => cl284 p13 hu
    let p15 := fun hu => cl385 p0 hu
    let p16 := fun hu => cl429 hu a3
    let p17 := fun hu => cl473 hu p10 p14 p15 p16
    let p18 := fun hu => cl237 hu a3
    let p19 := of_not_ne (fun hu => cl484 hu a1 p3 p17 a2 p18)
    let p20 := fun hu => cl287 p13 hu
    let p21 := of_not_ne (fun hu => cl492 p19 hu p20)
    cl189 p9 p21
  have cl515 : col 0 ≠ 0 → col 37 ≠ 1 → col 3 ≠ 2 → col 22 ≠ 1 → col 8 ≠ 1 → col 0 ≠ 1 → col 42 = 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl487 a5 hu a2 a1 a4 a0 a6 a7)
    let p1 := of_not_ne (fun hu => cl2 a0 a5 hu)
    let p2 := fun hu => cl189 p1 hu
    cl492 p0 p2 a3
  have cl516 : col 3 ≠ 1 → col 3 ≠ 2 → col 39 ≠ 1 → col 33 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl14 hu a0 a1)
    let p1 := fun hu => cl217 p0 hu
    let p2 := fun hu => cl469 hu a3 a4 a0
    cl158 p1 a2 p2
  have cl517 : col 3 ≠ 2 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl512 hu a1 a2)
    let p1 := fun hu => cl474 p0 hu a1 a2
    let p2 := fun hu => cl513 hu a1 a2
    let p3 := fun hu => cl385 p0 hu
    let p4 := fun hu => cl508 hu a1 a2
    let p5 := fun hu => cl300 hu a1
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := fun hu => cl185 hu p6
    let p8 := fun hu => cl448 hu p7 p5
    let p9 := of_not_ne (fun hu => cl516 hu a0 p2 p3 p8)
    let p10 := fun hu => cl191 hu p9
    let p11 := of_not_ne (fun hu => cl6 hu p10 p8)
    let p12 := fun hu => cl178 hu p11
    let p13 := of_not_ne (fun hu => cl2 p12 p7 hu)
    let p14 := fun hu => cl183 p13 hu
    let p15 := of_not_ne (fun hu => cl34 hu p1 p14)
    let p16 := fun hu => cl199 hu p15
    let p17 := fun hu => cl289 hu p0
    let p18 := fun hu => cl294 hu a2
    let p19 := of_not_ne (fun hu => cl50 p17 hu p18)
    let p20 := fun hu => cl287 p19 hu
    let p21 := fun hu => cl237 hu a2
    let p22 := of_not_ne (fun hu => cl515 p12 hu a0 p20 p1 p7 a1 p21)
    let p23 := fun hu => cl284 p19 hu
    let p24 := fun hu => cl429 hu a2
    let p25 := of_not_ne (fun hu => cl473 p22 hu p23 p3 p24)
    let p26 := fun hu => cl15 hu p9
    let p27 := fun hu => cl362 hu p22
    let p28 := of_not_ne (fun hu => cl494 p25 hu p26 p27)
    let p29 := fun hu => cl207 hu p28
    let p30 := of_not_ne (fun hu => cl10 p16 hu p29)
    let p31 := fun hu => cl441 hu
    let p32 := fun hu => cl189 p13 hu
    let p33 := fun hu => cl490 hu p32 p1 p12
    let p34 := fun hu => cl492 hu p32 p20
    let p35 := of_not_ne (fun hu => cl162 p33 p34 hu)
    let p36 := fun hu => cl276 hu p35
    let p37 := of_not_ne (fun hu => cl42 p31 hu p36)
    cl203 p30 p37
  have cl518 : col 42 = 2 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl513 hu a0 a1
    let p1 := of_not_ne (fun hu => cl517 hu a0 a1)
    let p2 := fun hu => cl219 p1 hu
    let p3 := of_not_ne (fun hu => cl158 hu p0 p2)
    let p4 := fun hu => cl364 hu p3
    let p5 := of_not_ne (fun hu => cl514 p1 hu a0 a1)
    let p6 := fun hu => cl311 p5 hu
    let p7 := of_not_ne (fun hu => cl86 p4 p6 hu)
    let p8 := fun hu => cl363 p7 hu
    let p9 := of_not_ne (fun hu => cl512 hu a0 a1)
    let p10 := fun hu => cl289 hu p9
    let p11 := fun hu => cl294 hu a1
    let p12 := of_not_ne (fun hu => cl50 p10 hu p11)
    let p13 := fun hu => cl284 p12 hu
    let p14 := fun hu => cl385 p9 hu
    let p15 := fun hu => cl429 hu a1
    let p16 := fun hu => cl473 hu p2 p13 p14 p15
    let p17 := fun hu => cl206 hu p5
    let p18 := fun hu => cl414 hu a0
    let p19 := of_not_ne (fun hu => cl463 p8 p6 p16 hu p17 p18)
    let p20 := fun hu => cl432 hu a0
    let p21 := fun hu => cl237 hu a1
    let p22 := fun hu => cl471 p19 hu p20 p21
    cl150 p22 p16 p8
  have cl519 : col 23 = 0 → col 3 = 2 → col 2 ≠ 1 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl437 hu
    let p2 := fun hu => cl295 hu a0
    let p3 := of_not_ne (fun hu => cl54 p2 a3 hu)
    let p4 := fun hu => cl222 hu p3
    let p5 := of_not_ne (fun hu => cl18 p1 hu p4)
    let p6 := fun hu => cl194 hu p5
    let p7 := fun hu => cl192 hu a1
    let p8 := of_not_ne (fun hu => cl6 hu p6 p7)
    let p9 := fun hu => cl178 hu p8
    let p10 := fun hu => cl186 hu p3
    let p11 := of_not_ne (fun hu => cl2 p9 hu p10)
    let p12 := fun hu => cl182 p11 hu
    let p13 := fun hu => cl213 a1 hu
    let p14 := of_not_ne (fun hu => cl34 hu p12 p13)
    let p15 := fun hu => cl256 p14 hu
    let p16 := fun hu => cl304 hu a0
    let p17 := fun hu => cl188 p11 hu
    let p18 := of_not_ne (fun hu => cl58 p16 p17 hu)
    let p19 := fun hu => cl309 p18 hu
    let p20 := of_not_ne (fun hu => cl162 p15 hu p19)
    let p21 := fun hu => cl275 hu p20
    let p22 := fun hu => cl199 hu p14
    let p23 := of_not_ne (fun hu => cl10 p22 a2 hu)
    let p24 := fun hu => cl204 p23 hu
    cl42 p0 p21 p24
  have cl520 : col 20 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → col 15 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl150 hu a1 a2)
    let p1 := fun hu => cl237 hu a4
    let p2 := of_not_ne (fun hu => cl467 p0 a0 hu p1)
    let p3 := fun hu => cl395 p2 hu
    let p4 := fun hu => cl311 a3 hu
    let p5 := fun hu => cl206 hu a3
    let p6 := of_not_ne (fun hu => cl463 a2 p4 a1 p3 p5 hu)
    let p7 := fun hu => cl408 hu p6
    let p8 := of_not_ne (fun hu => cl126 hu p3 p7)
    let p9 := fun hu => cl443 hu
    let p10 := fun hu => cl518 hu a4
    let p11 := of_not_ne (fun hu => cl170 p9 hu p10)
    let p12 := fun hu => cl431 hu p11
    let p13 := fun hu => cl232 hu p0
    let p14 := of_not_ne (fun hu => cl22 p13 hu p1)
    let p15 := fun hu => cl230 p14 hu
    let p16 := of_not_ne (fun hu => cl82 a0 p15 hu)
    let p17 := fun hu => cl360 p16 hu
    let p18 := of_not_ne (fun hu => cl166 hu p12 p17)
    cl409 p8 p18
  have cl521 : col 20 = 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl325 hu a0
    let p1 := fun hu => cl336 hu a2
    let p2 := of_not_ne (fun hu => cl70 p0 hu p1)
    let p3 := fun hu => cl332 p2 hu
    let p4 := of_not_ne (fun hu => cl94 a1 p3 hu)
    let p5 := fun hu => cl358 a0 hu
    let p6 := fun hu => cl443 hu
    let p7 := fun hu => cl518 hu a2
    let p8 := of_not_ne (fun hu => cl170 p6 hu p7)
    let p9 := fun hu => cl431 hu p8
    let p10 := of_not_ne (fun hu => cl166 p5 p9 hu)
    cl372 p4 p10
  have cl522 : col 40 ≠ 1 → col 0 ≠ 0 → col 26 = 1 → col 8 ≠ 2 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl468 a2 hu a0 a4)
    let p1 := fun hu => cl309 p0 hu
    let p2 := of_not_ne (fun hu => cl162 hu a0 p1)
    let p3 := fun hu => cl256 hu p2
    let p4 := fun hu => cl189 hu p0
    let p5 := of_not_ne (fun hu => cl2 a1 hu p4)
    let p6 := fun hu => cl182 p5 hu
    cl34 p3 p6 a3
  have cl523 : col 40 = 1 → col 8 ≠ 2 → col 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl257 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu p0 a1)
    let p2 := fun hu => cl199 hu p1
    let p3 := fun hu => cl441 hu
    let p4 := fun hu => cl275 hu a0
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl204 hu p5
    cl10 p2 a2 p6
  have cl524 : col 33 = 1 → col 33 ≠ 0 → col 3 = 2 → col 15 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl206 hu a3
    let p1 := fun hu => cl443 hu
    let p2 := fun hu => cl518 hu a4
    let p3 := of_not_ne (fun hu => cl170 p1 hu p2)
    let p4 := fun hu => cl299 hu p3
    let p5 := fun hu => cl519 hu a2 p0 p4
    let p6 := fun hu => cl521 hu p5 a4
    let p7 := fun hu => cl219 a2 hu
    let p8 := fun hu => cl320 hu a0
    let p9 := fun hu => cl429 hu a4
    let p10 := fun hu => cl473 hu p7 p8 a1 p9
    let p11 := fun hu => cl416 a0 hu
    let p12 := of_not_ne (fun hu => cl158 hu p11 p7)
    let p13 := fun hu => cl364 hu p12
    let p14 := fun hu => cl311 a3 hu
    let p15 := of_not_ne (fun hu => cl86 p13 p14 hu)
    let p16 := fun hu => cl363 p15 hu
    cl520 p6 p10 p16 a3 a4
  have cl525 : col 16 ≠ 1 → col 33 ≠ 0 → col 3 = 2 → col 15 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl311 a3 hu
    let p1 := fun hu => cl206 hu a3
    let p2 := fun hu => cl443 hu
    let p3 := fun hu => cl518 hu a4
    let p4 := of_not_ne (fun hu => cl170 p2 hu p3)
    let p5 := fun hu => cl299 hu p4
    let p6 := fun hu => cl519 hu a2 p1 p5
    let p7 := fun hu => cl521 hu p6 a4
    let p8 := fun hu => cl219 a2 hu
    let p9 := fun hu => cl429 hu a4
    let p10 := fun hu => cl473 hu p8 a0 a1 p9
    let p11 := of_not_ne (fun hu => cl520 p7 p10 hu a3 a4)
    let p12 := fun hu => cl363 hu p11
    let p13 := of_not_ne (fun hu => cl86 hu p0 p12)
    let p14 := fun hu => cl364 p13 hu
    let p15 := fun hu => cl524 hu a1 a2 a3 a4
    let p16 := of_not_ne (fun hu => cl134 a1 p15 hu)
    let p17 := fun hu => cl321 hu p16
    let p18 := of_not_ne (fun hu => cl66 hu a0 p17)
    let p19 := fun hu => cl316 p18 hu
    let p20 := fun hu => cl390 hu p11
    let p21 := of_not_ne (fun hu => cl110 p19 hu p20)
    let p22 := fun hu => cl392 p21 hu
    cl158 p14 p22 p8
  have cl526 : col 26 = 1 → col 40 ≠ 1 → col 8 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl294 hu a3
    let p1 := of_not_ne (fun hu => cl522 a1 hu a0 a2 p0)
    let p2 := fun hu => cl184 p1 hu
    let p3 := fun hu => cl443 hu
    let p4 := fun hu => cl518 hu a3
    let p5 := of_not_ne (fun hu => cl170 p3 hu p4)
    let p6 := fun hu => cl299 hu p5
    let p7 := fun hu => cl437 hu
    let p8 := fun hu => cl227 hu a0
    let p9 := of_not_ne (fun hu => cl18 p7 p8 hu)
    let p10 := fun hu => cl222 p9 hu
    cl54 p2 p6 p10
  have cl527 : col 26 = 0 → col 3 = 2 → col 15 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl289 hu a0
    let p1 := fun hu => cl294 hu a3
    let p2 := of_not_ne (fun hu => cl50 p0 hu p1)
    let p3 := fun hu => cl385 a0 hu
    let p4 := of_not_ne (fun hu => cl525 hu p3 a1 a2 a3)
    cl284 p2 p4
  have cl528 : col 3 = 2 → col 15 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl527 hu a0 a1 a2
    let p1 := fun hu => cl213 a0 hu
    let p2 := fun hu => cl206 hu a1
    let p3 := fun hu => cl523 hu p1 p2
    let p4 := fun hu => cl526 hu p3 p1 a2
    let p5 := of_not_ne (fun hu => cl106 p0 p4 hu)
    let p6 := fun hu => cl192 hu a0
    let p7 := of_not_ne (fun hu => cl505 p5 p6 hu)
    let p8 := of_not_ne (fun hu => cl524 p7 hu a0 a1 a2)
    cl135 p8 p7
  have cl529 : col 23 = 0 → col 20 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl331 hu a0
    let p1 := fun hu => cl336 hu a2
    let p2 := of_not_ne (fun hu => cl70 p0 hu p1)
    let p3 := fun hu => cl326 p2 hu
    let p4 := of_not_ne (fun hu => cl82 a1 p3 hu)
    let p5 := fun hu => cl370 a0 hu
    let p6 := fun hu => cl443 hu
    let p7 := fun hu => cl518 hu a2
    let p8 := of_not_ne (fun hu => cl170 p6 hu p7)
    let p9 := fun hu => cl431 hu p8
    let p10 := of_not_ne (fun hu => cl166 p5 p9 hu)
    cl360 p4 p10
  have cl530 : col 23 ≠ 0 → col 14 ≠ 0 → col 23 ≠ 2 → col 22 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl94 a0 hu a2)
    let p1 := fun hu => cl305 hu p0
    let p2 := fun hu => cl486 hu a3 a0 a4
    cl58 a1 p1 p2
  have cl531 : col 37 = 2 → col 31 ≠ 2 → col 28 ≠ 0 → col 35 ≠ 1 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl423 hu a0
    let p1 := of_not_ne (fun hu => cl142 hu a3 p0)
    let p2 := fun hu => cl343 hu p1
    let p3 := fun hu => cl399 hu a0
    let p4 := of_not_ne (fun hu => cl114 a2 hu p3)
    let p5 := fun hu => cl395 p4 hu
    let p6 := of_not_ne (fun hu => cl126 hu p5 a1)
    let p7 := fun hu => cl379 hu p6
    let p8 := fun hu => cl384 hu a0
    let p9 := of_not_ne (fun hu => cl102 p7 hu p8)
    let p10 := fun hu => cl338 hu p9
    let p11 := fun hu => cl406 p6 hu
    let p12 := of_not_ne (fun hu => cl130 p11 a4 hu)
    let p13 := fun hu => cl342 hu p12
    cl74 p2 p10 p13
  have cl532 : col 23 = 0 → col 37 ≠ 0 → col 35 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl529 a0 hu a3)
    let p1 := fun hu => cl229 hu p0
    let p2 := fun hu => cl237 hu a3
    let p3 := of_not_ne (fun hu => cl22 p1 hu p2)
    let p4 := fun hu => cl233 p3 hu
    let p5 := fun hu => cl370 a0 hu
    let p6 := fun hu => cl443 hu
    let p7 := fun hu => cl518 hu a3
    let p8 := of_not_ne (fun hu => cl170 p6 hu p7)
    let p9 := fun hu => cl431 hu p8
    let p10 := of_not_ne (fun hu => cl166 p5 p9 hu)
    let p11 := fun hu => cl411 hu p10
    let p12 := fun hu => cl355 p0 hu
    let p13 := fun hu => cl413 hu p8
    let p14 := fun hu => cl531 hu p11 p12 a2 p13
    cl150 a1 p4 p14
  have cl533 : col 14 = 0 → col 14 ≠ 2 → col 0 ≠ 2 → col 22 ≠ 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl187 hu a0
    let p1 := of_not_ne (fun hu => cl2 p0 hu a2)
    let p2 := fun hu => cl307 a0 hu
    let p3 := fun hu => cl491 hu p2 a1 a3 p0
    let p4 := of_not_ne (fun hu => cl34 a4 hu p3)
    cl182 p1 p4
  have cl534 : col 23 ≠ 0 → col 1 = 2 → col 22 ≠ 1 → col 8 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl486 hu a2 a0 a4
    let p1 := fun hu => cl180 hu a1
    let p2 := fun hu => cl533 hu p0 p1 a2 a3
    let p3 := of_not_ne (fun hu => cl58 p2 hu p0)
    let p4 := fun hu => cl188 hu p3
    let p5 := of_not_ne (fun hu => cl448 a1 p4 hu)
    let p6 := of_not_ne (fun hu => cl530 a0 p2 hu a2 a4)
    cl297 p5 p6
  have cl535 : col 26 = 2 → col 15 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl215 hu a1
    let p1 := fun hu => cl528 hu a1 a2
    let p2 := of_not_ne (fun hu => cl14 hu p0 p1)
    let p3 := fun hu => cl217 p2 hu
    let p4 := fun hu => cl190 hu p2
    let p5 := fun hu => cl437 hu
    let p6 := fun hu => cl228 hu a0
    let p7 := of_not_ne (fun hu => cl18 p5 hu p6)
    let p8 := fun hu => cl194 hu p7
    let p9 := of_not_ne (fun hu => cl6 p4 p8 hu)
    let p10 := fun hu => cl453 hu
    let p11 := fun hu => cl375 hu a0
    let p12 := of_not_ne (fun hu => cl98 p10 hu p11)
    let p13 := fun hu => cl368 hu p12
    let p14 := fun hu => cl211 p2 hu
    let p15 := fun hu => cl336 hu a2
    let p16 := of_not_ne (fun hu => cl534 hu p9 p13 p14 p15)
    let p17 := fun hu => cl314 a1 hu
    let p18 := of_not_ne (fun hu => cl532 p16 hu p17 a2)
    let p19 := fun hu => cl361 hu p18
    let p20 := fun hu => cl311 a1 hu
    let p21 := of_not_ne (fun hu => cl86 p19 p20 hu)
    let p22 := fun hu => cl366 p21 hu
    let p23 := of_not_ne (fun hu => cl158 p3 hu p22)
    let p24 := fun hu => cl416 hu p23
    let p25 := fun hu => cl387 a0 hu
    let p26 := of_not_ne (fun hu => cl134 hu p24 p25)
    let p27 := fun hu => cl319 hu p26
    let p28 := fun hu => cl424 p18 hu
    let p29 := fun hu => cl429 hu a2
    let p30 := of_not_ne (fun hu => cl154 p28 hu p29)
    let p31 := fun hu => cl323 hu p30
    let p32 := fun hu => cl388 hu p18
    let p33 := fun hu => cl392 hu p23
    let p34 := of_not_ne (fun hu => cl110 p32 p33 hu)
    let p35 := fun hu => cl318 hu p34
    cl66 p27 p31 p35
  have cl536 : col 23 = 0 → col 15 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl215 hu a1
    let p1 := fun hu => cl528 hu a1 a2
    let p2 := of_not_ne (fun hu => cl14 hu p0 p1)
    let p3 := fun hu => cl190 hu p2
    let p4 := fun hu => cl437 hu
    let p5 := fun hu => cl295 hu a0
    let p6 := fun hu => cl443 hu
    let p7 := fun hu => cl518 hu a2
    let p8 := of_not_ne (fun hu => cl170 p6 hu p7)
    let p9 := fun hu => cl299 hu p8
    let p10 := of_not_ne (fun hu => cl54 p5 p9 hu)
    let p11 := fun hu => cl222 hu p10
    let p12 := of_not_ne (fun hu => cl18 p4 hu p11)
    let p13 := fun hu => cl194 hu p12
    let p14 := of_not_ne (fun hu => cl6 p3 p13 hu)
    let p15 := fun hu => cl331 hu a0
    let p16 := fun hu => cl336 hu a2
    let p17 := of_not_ne (fun hu => cl70 p15 hu p16)
    let p18 := fun hu => cl329 p17 hu
    let p19 := fun hu => cl294 hu a2
    let p20 := fun hu => cl460 hu p18 p19
    let p21 := fun hu => cl535 hu a1 a2
    let p22 := of_not_ne (fun hu => cl106 hu p20 p21)
    let p23 := fun hu => cl385 p22 hu
    let p24 := fun hu => cl217 p2 hu
    let p25 := fun hu => cl314 a1 hu
    let p26 := of_not_ne (fun hu => cl532 a0 hu p25 a2)
    let p27 := fun hu => cl361 hu p26
    let p28 := fun hu => cl311 a1 hu
    let p29 := of_not_ne (fun hu => cl86 p27 p28 hu)
    let p30 := fun hu => cl366 p29 hu
    let p31 := of_not_ne (fun hu => cl158 p24 hu p30)
    let p32 := fun hu => cl416 hu p31
    let p33 := of_not_ne (fun hu => cl134 p23 p32 hu)
    cl198 p14 p33
  have cl537 : col 22 ≠ 1 → col 15 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl294 hu a2
    let p1 := fun hu => cl460 hu a0 p0
    let p2 := fun hu => cl535 hu a1 a2
    let p3 := of_not_ne (fun hu => cl106 hu p1 p2)
    let p4 := fun hu => cl289 hu p3
    let p5 := of_not_ne (fun hu => cl50 p4 hu p0)
    let p6 := fun hu => cl284 p5 hu
    let p7 := fun hu => cl385 p3 hu
    let p8 := fun hu => cl215 hu a1
    let p9 := fun hu => cl528 hu a1 a2
    let p10 := of_not_ne (fun hu => cl14 hu p8 p9)
    let p11 := fun hu => cl190 hu p10
    let p12 := fun hu => cl536 hu a1 a2
    let p13 := fun hu => cl211 p10 hu
    let p14 := fun hu => cl336 hu a2
    let p15 := fun hu => cl534 p12 hu a0 p13 p14
    let p16 := of_not_ne (fun hu => cl6 p11 hu p15)
    let p17 := fun hu => cl197 p16 hu
    let p18 := of_not_ne (fun hu => cl134 p7 p17 hu)
    let p19 := fun hu => cl321 hu p18
    let p20 := of_not_ne (fun hu => cl66 hu p6 p19)
    let p21 := of_not_ne (fun hu => cl516 p8 p9 hu p7 p15)
    let p22 := fun hu => cl392 hu p21
    let p23 := fun hu => cl521 hu p12 a2
    let p24 := fun hu => cl469 hu p7 p15 p8
    let p25 := fun hu => cl429 hu a2
    let p26 := fun hu => cl473 hu p24 p6 p7 p25
    let p27 := of_not_ne (fun hu => cl520 p23 p26 hu a1 a2)
    let p28 := fun hu => cl390 hu p27
    let p29 := of_not_ne (fun hu => cl110 hu p22 p28)
    cl316 p20 p29
  have cl538 : col 15 = 1 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl537 hu a0 a1)
    let p1 := fun hu => cl287 hu p0
    let p2 := fun hu => cl294 hu a1
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl289 p3 hu
    let p5 := fun hu => cl535 hu a0 a1
    let p6 := of_not_ne (fun hu => cl106 p4 hu p5)
    let p7 := fun hu => cl443 hu
    let p8 := fun hu => cl518 hu a1
    let p9 := of_not_ne (fun hu => cl170 p7 hu p8)
    let p10 := fun hu => cl299 hu p9
    let p11 := fun hu => cl437 hu
    let p12 := fun hu => cl227 hu p6
    let p13 := of_not_ne (fun hu => cl18 p11 p12 hu)
    let p14 := fun hu => cl222 p13 hu
    let p15 := of_not_ne (fun hu => cl54 hu p10 p14)
    let p16 := fun hu => cl184 hu p15
    let p17 := fun hu => cl215 hu a0
    let p18 := fun hu => cl528 hu a0 a1
    let p19 := of_not_ne (fun hu => cl14 hu p17 p18)
    let p20 := fun hu => cl190 hu p19
    let p21 := fun hu => cl195 hu p13
    let p22 := of_not_ne (fun hu => cl6 p20 hu p21)
    let p23 := fun hu => cl179 hu p22
    let p24 := of_not_ne (fun hu => cl2 p16 p23 hu)
    let p25 := fun hu => cl189 p24 hu
    let p26 := of_not_ne (fun hu => cl482 p22 p18 hu p16)
    let p27 := fun hu => cl257 p26 hu
    cl468 p6 p25 p27 p2
  have cl539 : col 1 = 1 → col 22 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl538 hu a2
    let p1 := fun hu => cl287 hu a1
    let p2 := fun hu => cl294 hu a2
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl289 p3 hu
    let p5 := fun hu => cl9 a0 hu
    let p6 := fun hu => cl197 a0 hu
    let p7 := fun hu => cl505 hu p5 p6
    let p8 := of_not_ne (fun hu => cl106 p4 hu p7)
    let p9 := fun hu => cl443 hu
    let p10 := fun hu => cl518 hu a2
    let p11 := of_not_ne (fun hu => cl170 p9 hu p10)
    let p12 := fun hu => cl299 hu p11
    let p13 := fun hu => cl437 hu
    let p14 := fun hu => cl194 a0 hu
    let p15 := of_not_ne (fun hu => cl18 p13 p14 hu)
    let p16 := fun hu => cl222 p15 hu
    let p17 := of_not_ne (fun hu => cl54 hu p12 p16)
    let p18 := fun hu => cl184 hu p17
    let p19 := fun hu => cl179 hu a0
    let p20 := of_not_ne (fun hu => cl2 p18 p19 hu)
    let p21 := fun hu => cl189 p20 hu
    let p22 := of_not_ne (fun hu => cl468 p8 p21 hu p2)
    let p23 := fun hu => cl183 p20 hu
    let p24 := of_not_ne (fun hu => cl523 p22 p23 hu)
    let p25 := fun hu => cl200 p24 hu
    let p26 := of_not_ne (fun hu => cl482 a0 hu p25 p18)
    let p27 := fun hu => cl216 p26 hu
    let p28 := of_not_ne (fun hu => cl62 hu p0 p27)
    let p29 := fun hu => cl413 hu p11
    let p30 := fun hu => cl441 hu
    let p31 := fun hu => cl203 p24 hu
    let p32 := of_not_ne (fun hu => cl42 p30 p31 hu)
    let p33 := fun hu => cl273 p32 hu
    let p34 := of_not_ne (fun hu => cl130 hu p29 p33)
    let p35 := fun hu => cl340 hu p34
    let p36 := fun hu => cl13 p24 hu
    let p37 := of_not_ne (fun hu => cl498 p28 p35 p36 hu)
    let p38 := fun hu => cl422 p37 hu
    let p39 := of_not_ne (fun hu => cl509 hu p38 p0 p18 p25 p8 p4 p2)
    let p40 := fun hu => cl317 p39 hu
    let p41 := fun hu => cl323 p39 hu
    let p42 := fun hu => cl429 hu a2
    let p43 := of_not_ne (fun hu => cl154 hu p41 p42)
    let p44 := fun hu => cl424 hu p43
    let p45 := of_not_ne (fun hu => cl150 p44 p38 hu)
    let p46 := fun hu => cl390 hu p45
    let p47 := of_not_ne (fun hu => cl110 hu p40 p46)
    let p48 := fun hu => cl363 hu p45
    let p49 := fun hu => cl16 hu p26
    let p50 := fun hu => cl510 hu p48 p0 p49
    let p51 := fun hu => cl219 p26 hu
    let p52 := of_not_ne (fun hu => cl158 hu p50 p51)
    cl391 p47 p52
  have cl540 : col 37 = 2 → col 27 ≠ 1 → col 39 ≠ 2 → col 3 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl390 hu a0
    let p1 := of_not_ne (fun hu => cl110 hu a1 p0)
    let p2 := fun hu => cl363 hu a0
    let p3 := fun hu => cl510 hu p2 a4 a3
    let p4 := of_not_ne (fun hu => cl158 hu p3 a2)
    cl391 p1 p4
  have cl541 : col 8 ≠ 2 → col 15 ≠ 2 → col 22 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl538 hu a3
    let p1 := of_not_ne (fun hu => cl62 hu p0 a1)
    let p2 := fun hu => cl443 hu
    let p3 := fun hu => cl518 hu a3
    let p4 := of_not_ne (fun hu => cl170 p2 hu p3)
    let p5 := fun hu => cl413 hu p4
    let p6 := fun hu => cl441 hu
    let p7 := fun hu => cl287 hu a2
    let p8 := fun hu => cl294 hu a3
    let p9 := of_not_ne (fun hu => cl50 hu p7 p8)
    let p10 := fun hu => cl289 p9 hu
    let p11 := fun hu => cl453 hu
    let p12 := fun hu => cl368 a2 hu
    let p13 := of_not_ne (fun hu => cl98 p11 p12 hu)
    let p14 := fun hu => cl375 p13 hu
    let p15 := of_not_ne (fun hu => cl106 p10 hu p14)
    let p16 := of_not_ne (fun hu => cl526 p15 hu a0 a3)
    let p17 := fun hu => cl275 hu p16
    let p18 := of_not_ne (fun hu => cl42 p6 p17 hu)
    let p19 := fun hu => cl273 p18 hu
    let p20 := of_not_ne (fun hu => cl130 hu p5 p19)
    let p21 := fun hu => cl340 hu p20
    let p22 := of_not_ne (fun hu => cl523 p16 a0 hu)
    let p23 := fun hu => cl13 p22 hu
    let p24 := of_not_ne (fun hu => cl498 p1 p21 p23 hu)
    let p25 := fun hu => cl539 hu a2 a3
    let p26 := of_not_ne (fun hu => cl485 p15 p25 hu)
    let p27 := fun hu => cl136 hu p26
    let p28 := of_not_ne (fun hu => cl479 a2 hu p27 p10 p8)
    let p29 := fun hu => cl323 p28 hu
    let p30 := fun hu => cl429 hu a3
    let p31 := of_not_ne (fun hu => cl154 hu p29 p30)
    let p32 := fun hu => cl424 hu p31
    let p33 := fun hu => cl317 p28 hu
    let p34 := fun hu => cl417 p26 hu
    let p35 := fun hu => cl214 hu p1
    let p36 := fun hu => cl540 hu p33 p34 p35 p0
    let p37 := of_not_ne (fun hu => cl150 p32 hu p36)
    cl422 p24 p37
  have cl542 : col 15 ≠ 2 → col 22 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl287 hu a1
    let p1 := fun hu => cl294 hu a2
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl289 p2 hu
    let p4 := fun hu => cl453 hu
    let p5 := fun hu => cl368 a1 hu
    let p6 := of_not_ne (fun hu => cl98 p4 p5 hu)
    let p7 := fun hu => cl375 p6 hu
    let p8 := of_not_ne (fun hu => cl106 p3 hu p7)
    let p9 := fun hu => cl539 hu a1 a2
    let p10 := of_not_ne (fun hu => cl485 p8 p9 hu)
    let p11 := fun hu => cl136 hu p10
    let p12 := of_not_ne (fun hu => cl479 a1 hu p11 p3 p1)
    let p13 := fun hu => cl323 p12 hu
    let p14 := fun hu => cl429 hu a2
    let p15 := of_not_ne (fun hu => cl154 hu p13 p14)
    let p16 := fun hu => cl424 hu p15
    let p17 := fun hu => cl538 hu a2
    let p18 := of_not_ne (fun hu => cl62 hu p17 a0)
    let p19 := fun hu => cl443 hu
    let p20 := fun hu => cl518 hu a2
    let p21 := of_not_ne (fun hu => cl170 p19 hu p20)
    let p22 := fun hu => cl413 hu p21
    let p23 := fun hu => cl441 hu
    let p24 := fun hu => cl205 hu p18
    let p25 := of_not_ne (fun hu => cl541 hu a0 a1 a2)
    let p26 := fun hu => cl201 hu p25
    let p27 := of_not_ne (fun hu => cl10 p24 hu p26)
    let p28 := fun hu => cl203 p27 hu
    let p29 := of_not_ne (fun hu => cl42 p23 p28 hu)
    let p30 := fun hu => cl273 p29 hu
    let p31 := of_not_ne (fun hu => cl130 hu p22 p30)
    let p32 := fun hu => cl340 hu p31
    let p33 := of_not_ne (fun hu => cl498 p18 p32 p26 hu)
    let p34 := fun hu => cl422 p33 hu
    let p35 := fun hu => cl317 p12 hu
    let p36 := fun hu => cl417 p10 hu
    let p37 := fun hu => cl214 hu p18
    let p38 := fun hu => cl540 hu p35 p36 p37 p17
    cl150 p16 p34 p38
  have cl543 : col 22 = 1 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl542 hu a0 a1)
    let p1 := fun hu => cl216 hu p0
    let p2 := fun hu => cl64 hu p0
    let p3 := fun hu => cl287 hu a0
    let p4 := fun hu => cl294 hu a1
    let p5 := of_not_ne (fun hu => cl50 hu p3 p4)
    let p6 := fun hu => cl289 p5 hu
    let p7 := fun hu => cl453 hu
    let p8 := fun hu => cl368 a0 hu
    let p9 := of_not_ne (fun hu => cl98 p7 p8 hu)
    let p10 := fun hu => cl375 p9 hu
    let p11 := of_not_ne (fun hu => cl106 p6 hu p10)
    let p12 := fun hu => cl312 p0 hu
    let p13 := fun hu => cl538 hu a1
    let p14 := fun hu => cl539 hu a0 a1
    let p15 := fun hu => cl437 hu
    let p16 := fun hu => cl227 hu p11
    let p17 := of_not_ne (fun hu => cl18 p15 p16 hu)
    let p18 := fun hu => cl195 hu p17
    let p19 := of_not_ne (fun hu => cl6 hu p14 p18)
    let p20 := fun hu => cl190 p19 hu
    let p21 := fun hu => cl510 hu p12 p13 p20
    let p22 := of_not_ne (fun hu => cl485 p11 p14 hu)
    let p23 := fun hu => cl136 hu p22
    let p24 := of_not_ne (fun hu => cl516 hu p1 p21 p23 p18)
    let p25 := fun hu => cl212 p24 hu
    let p26 := fun hu => cl178 hu p19
    let p27 := of_not_ne (fun hu => cl501 p1 p2 p11 hu p21 p25 p26)
    let p28 := of_not_ne (fun hu => cl479 a0 hu p23 p6 p4)
    let p29 := fun hu => cl323 p28 hu
    let p30 := fun hu => cl429 hu a1
    let p31 := of_not_ne (fun hu => cl154 hu p29 p30)
    let p32 := fun hu => cl424 hu p31
    let p33 := fun hu => cl317 p28 hu
    let p34 := fun hu => cl417 p22 hu
    let p35 := fun hu => cl540 hu p33 p34 p20 p13
    let p36 := of_not_ne (fun hu => cl150 p32 hu p35)
    cl362 p27 p36
  have cl545 : col 23 ≠ 0 → col 0 ≠ 0 → col 8 ≠ 1 → col 2 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl543 hu a4
    let p1 := fun hu => cl336 hu a4
    let p2 := fun hu => cl486 hu p0 a0 p1
    let p3 := fun hu => cl490 hu p2 a2 a1
    let p4 := fun hu => cl491 hu p3 p2 p0 a1
    let p5 := of_not_ne (fun hu => cl34 hu a2 p4)
    let p6 := fun hu => cl199 hu p5
    let p7 := of_not_ne (fun hu => cl10 p6 hu a3)
    let p8 := fun hu => cl441 hu
    let p9 := fun hu => cl492 hu p2 p0
    let p10 := of_not_ne (fun hu => cl162 p3 p9 hu)
    let p11 := fun hu => cl276 hu p10
    let p12 := of_not_ne (fun hu => cl42 p8 hu p11)
    cl203 p7 p12
  have cl546 : col 32 = 0 → col 31 ≠ 2 → col 18 ≠ 1 → col 25 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl406 hu a0
    let p1 := of_not_ne (fun hu => cl126 p0 hu a1)
    let p2 := fun hu => cl380 hu p1
    let p3 := fun hu => cl340 hu a0
    let p4 := of_not_ne (fun hu => cl74 p3 a2 hu)
    let p5 := fun hu => cl339 p4 hu
    cl102 a3 p2 p5
  have cl547 : col 32 = 2 → col 18 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl342 hu a0
    let p1 := of_not_ne (fun hu => cl74 hu a1 p0)
    let p2 := fun hu => cl208 hu p1
    let p3 := fun hu => cl441 hu
    let p4 := fun hu => cl273 hu a0
    let p5 := of_not_ne (fun hu => cl42 p3 hu p4)
    let p6 := fun hu => cl203 hu p5
    cl10 p2 p6 a2
  have cl548 : col 23 ≠ 0 → col 3 = 1 → col 2 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl212 a1 hu
    let p1 := of_not_ne (fun hu => cl545 a0 hu p0 a2 a3)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl191 hu a1
    let p4 := fun hu => cl543 hu a3
    let p5 := fun hu => cl181 p1 hu
    let p6 := fun hu => cl336 hu a3
    let p7 := fun hu => cl534 a0 hu p4 p5 p6
    cl6 p2 p3 p7
  have cl549 : col 18 ≠ 1 → col 37 ≠ 1 → col 31 ≠ 2 → col 28 ≠ 0 → col 2 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl547 hu a0 a4
    let p1 := of_not_ne (fun hu => cl130 hu a5 p0)
    let p2 := fun hu => cl406 hu p1
    let p3 := of_not_ne (fun hu => cl126 p2 hu a2)
    let p4 := fun hu => cl395 hu p3
    let p5 := of_not_ne (fun hu => cl114 a3 p4 hu)
    let p6 := of_not_ne (fun hu => cl546 p1 a2 a0 hu)
    let p7 := fun hu => cl382 p6 hu
    let p8 := of_not_ne (fun hu => cl150 p7 a1 hu)
    cl399 p5 p8
  have cl550 : col 35 ≠ 1 → col 23 = 0 → col 35 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl142 hu a0 a2)
    let p1 := fun hu => cl421 p0 hu
    cl532 a1 p1 a0 a3
  have cl551 : col 23 = 0 → col 15 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl315 a1 hu
    let p1 := of_not_ne (fun hu => cl550 hu a0 p0 a2)
    let p2 := fun hu => cl344 hu p1
    let p3 := fun hu => cl422 p1 hu
    let p4 := of_not_ne (fun hu => cl529 a0 hu a2)
    let p5 := fun hu => cl355 p4 hu
    let p6 := fun hu => cl207 hu a1
    let p7 := fun hu => cl443 hu
    let p8 := fun hu => cl518 hu a2
    let p9 := of_not_ne (fun hu => cl170 p7 hu p8)
    let p10 := fun hu => cl413 hu p9
    let p11 := of_not_ne (fun hu => cl549 p2 p3 hu p5 p6 p10)
    let p12 := fun hu => cl370 a0 hu
    let p13 := fun hu => cl431 hu p9
    let p14 := of_not_ne (fun hu => cl166 p12 p13 hu)
    cl411 p11 p14
  have cl552 : col 15 = 2 → col 21 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl543 hu a2
    let p1 := fun hu => cl294 hu a2
    let p2 := fun hu => cl460 hu p0 p1
    let p3 := fun hu => cl551 hu a0 a2
    let p4 := fun hu => cl207 hu a0
    let p5 := fun hu => cl548 p3 hu p4 a2
    let p6 := fun hu => cl216 hu a0
    let p7 := of_not_ne (fun hu => cl14 hu p5 p6)
    let p8 := fun hu => cl211 p7 hu
    let p9 := fun hu => cl336 hu a2
    let p10 := fun hu => cl534 p3 hu p0 p8 p9
    let p11 := fun hu => cl190 hu p7
    let p12 := of_not_ne (fun hu => cl6 p11 hu p10)
    let p13 := fun hu => cl197 p12 hu
    let p14 := fun hu => cl505 hu p10 p13
    let p15 := of_not_ne (fun hu => cl106 hu p2 p14)
    let p16 := fun hu => cl289 hu p15
    let p17 := of_not_ne (fun hu => cl50 p16 hu p1)
    let p18 := fun hu => cl284 p17 hu
    let p19 := fun hu => cl385 p15 hu
    let p20 := of_not_ne (fun hu => cl134 p19 p13 hu)
    let p21 := fun hu => cl321 hu p20
    let p22 := of_not_ne (fun hu => cl66 hu p18 p21)
    let p23 := fun hu => cl316 p22 hu
    let p24 := of_not_ne (fun hu => cl516 p5 p6 hu p19 p10)
    let p25 := fun hu => cl392 hu p24
    let p26 := of_not_ne (fun hu => cl110 p23 p25 hu)
    let p27 := fun hu => cl365 hu p24
    let p28 := of_not_ne (fun hu => cl86 hu p27 a1)
    let p29 := fun hu => cl361 p28 hu
    let p30 := fun hu => cl469 hu p19 p10 p5
    let p31 := fun hu => cl429 hu a2
    let p32 := fun hu => cl473 hu p30 p18 p19 p31
    let p33 := of_not_ne (fun hu => cl150 p29 p32 hu)
    cl390 p26 p33
  have cl553 : col 23 = 0 → col 18 ≠ 1 → col 2 ≠ 2 → col 37 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl529 a0 hu a4)
    let p1 := fun hu => cl355 p0 hu
    let p2 := fun hu => cl443 hu
    let p3 := fun hu => cl518 hu a4
    let p4 := of_not_ne (fun hu => cl170 p2 hu p3)
    let p5 := fun hu => cl413 hu p4
    let p6 := of_not_ne (fun hu => cl549 a1 a3 hu p1 a2 p5)
    let p7 := fun hu => cl370 a0 hu
    let p8 := fun hu => cl431 hu p4
    let p9 := of_not_ne (fun hu => cl166 p7 p8 hu)
    cl411 p6 p9
  have cl554 : col 2 ≠ 2 → col 21 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl538 hu a2
    let p1 := fun hu => cl552 hu a1 a2
    let p2 := of_not_ne (fun hu => cl62 hu p0 p1)
    let p3 := fun hu => cl205 hu p2
    let p4 := of_not_ne (fun hu => cl10 p3 hu a0)
    let p5 := fun hu => cl209 p4 hu
    let p6 := fun hu => cl310 p2 hu
    let p7 := of_not_ne (fun hu => cl86 p6 hu a1)
    let p8 := fun hu => cl362 p7 hu
    let p9 := fun hu => cl553 hu p5 a0 p8 a2
    let p10 := fun hu => cl200 p4 hu
    let p11 := of_not_ne (fun hu => cl545 p9 hu p10 a0 a2)
    let p12 := fun hu => cl181 p11 hu
    let p13 := fun hu => cl214 hu p2
    let p14 := fun hu => cl548 p9 hu a0 a2
    let p15 := of_not_ne (fun hu => cl14 p13 p14 hu)
    let p16 := fun hu => cl213 p15 hu
    cl34 p12 p10 p16
  have cl555 : col 0 = 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl184 a0 hu
    let p1 := fun hu => cl443 hu
    let p2 := fun hu => cl518 hu a2
    let p3 := of_not_ne (fun hu => cl170 p1 hu p2)
    let p4 := fun hu => cl299 hu p3
    let p5 := of_not_ne (fun hu => cl54 p0 p4 hu)
    let p6 := fun hu => cl187 a0 hu
    let p7 := fun hu => cl543 hu a2
    let p8 := fun hu => cl336 hu a2
    let p9 := of_not_ne (fun hu => cl530 a1 p6 hu p7 p8)
    cl297 p5 p9
  have cl556 : col 28 ≠ 1 → col 31 ≠ 2 → col 25 ≠ 0 → col 20 ≠ 0 → col 37 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl467 hu a3 a0 a5
    let p1 := of_not_ne (fun hu => cl150 p0 a4 hu)
    let p2 := fun hu => cl399 hu p1
    let p3 := of_not_ne (fun hu => cl114 hu a0 p2)
    let p4 := fun hu => cl394 p3 hu
    let p5 := fun hu => cl384 hu p1
    let p6 := of_not_ne (fun hu => cl102 a2 hu p5)
    let p7 := fun hu => cl380 p6 hu
    cl126 p4 p7 a1
  have cl557 : col 18 = 0 → col 20 ≠ 0 → col 21 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl554 hu a2 a3)
    let p1 := fun hu => cl13 hu p0
    let p2 := of_not_ne (fun hu => cl465 a0 p1 hu)
    let p3 := fun hu => cl408 hu p2
    let p4 := fun hu => cl337 a0 hu
    let p5 := fun hu => cl538 hu a3
    let p6 := fun hu => cl552 hu a2 a3
    let p7 := of_not_ne (fun hu => cl62 hu p5 p6)
    let p8 := fun hu => cl310 p7 hu
    let p9 := of_not_ne (fun hu => cl86 p8 hu a2)
    let p10 := fun hu => cl362 p9 hu
    let p11 := fun hu => cl237 hu a3
    let p12 := of_not_ne (fun hu => cl556 hu p3 p4 a1 p10 p11)
    let p13 := fun hu => cl395 p12 hu
    let p14 := of_not_ne (fun hu => cl126 hu p13 p3)
    let p15 := fun hu => cl409 p14 hu
    let p16 := fun hu => cl443 hu
    let p17 := fun hu => cl518 hu a3
    let p18 := of_not_ne (fun hu => cl170 p16 hu p17)
    let p19 := fun hu => cl431 hu p18
    let p20 := fun hu => cl356 hu p12
    let p21 := of_not_ne (fun hu => cl82 a1 p20 hu)
    let p22 := fun hu => cl360 p21 hu
    cl166 p15 p19 p22
  have cl558 : col 20 ≠ 0 → col 21 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl538 hu a2
    let p1 := fun hu => cl552 hu a1 a2
    let p2 := of_not_ne (fun hu => cl62 hu p0 p1)
    let p3 := fun hu => cl310 p2 hu
    let p4 := of_not_ne (fun hu => cl86 p3 hu a1)
    let p5 := fun hu => cl362 p4 hu
    let p6 := fun hu => cl557 hu a0 a1 a2
    let p7 := of_not_ne (fun hu => cl554 hu a1 a2)
    let p8 := fun hu => cl13 hu p7
    let p9 := fun hu => cl457 hu p1 p3 p6 p8
    let p10 := of_not_ne (fun hu => cl150 hu p5 p9)
    let p11 := fun hu => cl237 hu a2
    let p12 := of_not_ne (fun hu => cl467 p10 a0 hu p11)
    let p13 := fun hu => cl395 p12 hu
    let p14 := fun hu => cl382 hu p10
    let p15 := fun hu => cl210 p7 hu
    let p16 := of_not_ne (fun hu => cl74 p6 hu p15)
    let p17 := fun hu => cl338 p16 hu
    let p18 := of_not_ne (fun hu => cl102 p14 p17 hu)
    let p19 := fun hu => cl381 p18 hu
    let p20 := of_not_ne (fun hu => cl126 hu p13 p19)
    let p21 := fun hu => cl409 p20 hu
    let p22 := fun hu => cl443 hu
    let p23 := fun hu => cl518 hu a2
    let p24 := of_not_ne (fun hu => cl170 p22 hu p23)
    let p25 := fun hu => cl431 hu p24
    let p26 := fun hu => cl232 hu p10
    let p27 := of_not_ne (fun hu => cl22 p26 hu p11)
    let p28 := fun hu => cl230 p27 hu
    let p29 := of_not_ne (fun hu => cl82 a0 p28 hu)
    let p30 := fun hu => cl360 p29 hu
    cl166 p21 p25 p30
  have cl559 : col 21 ≠ 2 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl558 hu a0 a1)
    let p1 := of_not_ne (fun hu => cl521 p0 hu a1)
    let p2 := fun hu => cl304 hu p1
    let p3 := fun hu => cl538 hu a1
    let p4 := fun hu => cl552 hu a0 a1
    let p5 := of_not_ne (fun hu => cl62 hu p3 p4)
    let p6 := fun hu => cl214 hu p5
    let p7 := of_not_ne (fun hu => cl554 hu a0 a1)
    let p8 := fun hu => cl13 hu p7
    let p9 := fun hu => cl443 hu
    let p10 := fun hu => cl518 hu a1
    let p11 := of_not_ne (fun hu => cl170 p9 hu p10)
    let p12 := fun hu => cl299 hu p11
    let p13 := fun hu => cl519 p1 hu p8 p12
    let p14 := of_not_ne (fun hu => cl14 p6 hu p13)
    let p15 := fun hu => cl212 p14 hu
    let p16 := fun hu => cl201 p7 hu
    let p17 := of_not_ne (fun hu => cl34 hu p15 p16)
    let p18 := fun hu => cl181 hu p17
    let p19 := fun hu => cl295 hu p1
    let p20 := of_not_ne (fun hu => cl54 p19 p12 hu)
    let p21 := fun hu => cl186 hu p20
    let p22 := of_not_ne (fun hu => cl2 p18 hu p21)
    let p23 := fun hu => cl188 p22 hu
    let p24 := fun hu => cl256 p17 hu
    let p25 := fun hu => cl523 hu p16 p8
    let p26 := of_not_ne (fun hu => cl162 p24 p25 hu)
    let p27 := fun hu => cl309 hu p26
    cl58 p2 p23 p27
  have cl560 : col 2 ≠ 1 → col 23 = 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl304 hu a1
    let p1 := fun hu => cl538 hu a2
    let p2 := fun hu => cl551 a1 hu a2
    let p3 := of_not_ne (fun hu => cl62 hu p1 p2)
    let p4 := fun hu => cl214 hu p3
    let p5 := fun hu => cl443 hu
    let p6 := fun hu => cl518 hu a2
    let p7 := of_not_ne (fun hu => cl170 p5 hu p6)
    let p8 := fun hu => cl299 hu p7
    let p9 := fun hu => cl519 a1 hu a0 p8
    let p10 := of_not_ne (fun hu => cl14 p4 hu p9)
    let p11 := fun hu => cl212 p10 hu
    let p12 := fun hu => cl205 hu p3
    let p13 := of_not_ne (fun hu => cl10 p12 a0 hu)
    let p14 := fun hu => cl201 p13 hu
    let p15 := of_not_ne (fun hu => cl34 hu p11 p14)
    let p16 := fun hu => cl181 hu p15
    let p17 := fun hu => cl295 hu a1
    let p18 := of_not_ne (fun hu => cl54 p17 p8 hu)
    let p19 := fun hu => cl186 hu p18
    let p20 := of_not_ne (fun hu => cl2 p16 hu p19)
    let p21 := fun hu => cl188 p20 hu
    let p22 := fun hu => cl256 p15 hu
    let p23 := fun hu => cl523 hu p14 a0
    let p24 := of_not_ne (fun hu => cl162 p22 p23 hu)
    let p25 := fun hu => cl309 hu p24
    cl58 p0 p21 p25
  have cl561 : col 23 = 0 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl529 a0 hu a1)
    let p1 := fun hu => cl229 hu p0
    let p2 := fun hu => cl237 hu a1
    let p3 := of_not_ne (fun hu => cl22 p1 hu p2)
    let p4 := of_not_ne (fun hu => cl560 hu a0 a1)
    let p5 := fun hu => cl209 p4 hu
    let p6 := fun hu => cl13 p4 hu
    let p7 := of_not_ne (fun hu => cl553 a0 p5 p6 hu a1)
    cl233 p3 p7
  have cl562 : col 2 = 1 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl561 hu a1
    let p1 := fun hu => cl200 a0 hu
    let p2 := fun hu => cl13 a0 hu
    let p3 := of_not_ne (fun hu => cl545 p0 hu p1 p2 a1)
    cl555 p3 p0 a1
  have cl563 : col 37 ≠ 1 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl559 hu a1)
    let p1 := fun hu => cl363 p0 hu
    let p2 := of_not_ne (fun hu => cl150 hu a0 p1)
    let p3 := fun hu => cl561 hu a1
    let p4 := fun hu => cl521 hu p3 a1
    let p5 := fun hu => cl237 hu a1
    let p6 := of_not_ne (fun hu => cl467 p2 p4 hu p5)
    let p7 := fun hu => cl395 p6 hu
    let p8 := fun hu => cl89 hu p0
    let p9 := fun hu => cl562 hu a1
    let p10 := of_not_ne (fun hu => cl463 p1 p8 a0 p7 p9 hu)
    let p11 := fun hu => cl408 hu p10
    let p12 := of_not_ne (fun hu => cl126 hu p7 p11)
    let p13 := fun hu => cl443 hu
    let p14 := fun hu => cl518 hu a1
    let p15 := of_not_ne (fun hu => cl170 p13 hu p14)
    let p16 := fun hu => cl431 hu p15
    let p17 := fun hu => cl232 hu p2
    let p18 := of_not_ne (fun hu => cl22 p17 hu p5)
    let p19 := fun hu => cl230 p18 hu
    let p20 := of_not_ne (fun hu => cl82 p4 p19 hu)
    let p21 := fun hu => cl360 p20 hu
    let p22 := of_not_ne (fun hu => cl166 hu p16 p21)
    cl409 p12 p22
  have cl564 : col 26 = 0 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl563 hu a1)
    let p1 := of_not_ne (fun hu => cl559 hu a1)
    let p2 := fun hu => cl366 p1 hu
    let p3 := fun hu => cl289 hu a0
    let p4 := fun hu => cl294 hu a1
    let p5 := of_not_ne (fun hu => cl50 p3 hu p4)
    let p6 := fun hu => cl284 p5 hu
    let p7 := fun hu => cl385 a0 hu
    let p8 := fun hu => cl429 hu a1
    cl473 p0 p2 p6 p7 p8
  have cl565 : col 33 ≠ 1 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl538 hu a1
    let p1 := of_not_ne (fun hu => cl559 hu a1)
    let p2 := fun hu => cl312 hu p1
    let p3 := of_not_ne (fun hu => cl62 hu p0 p2)
    let p4 := fun hu => cl214 hu p3
    let p5 := fun hu => cl564 hu a1
    let p6 := fun hu => cl543 hu a1
    let p7 := fun hu => cl294 hu a1
    let p8 := fun hu => cl460 hu p6 p7
    let p9 := of_not_ne (fun hu => cl106 p5 p8 hu)
    let p10 := of_not_ne (fun hu => cl505 p9 hu a0)
    let p11 := fun hu => cl192 p10 hu
    let p12 := of_not_ne (fun hu => cl14 p4 hu p11)
    let p13 := fun hu => cl561 hu a1
    let p14 := fun hu => cl336 hu a1
    let p15 := fun hu => cl486 hu p6 p13 p14
    let p16 := fun hu => cl492 hu p15 p6
    let p17 := of_not_ne (fun hu => cl563 hu a1)
    let p18 := of_not_ne (fun hu => cl534 p13 p10 p6 hu p14)
    let p19 := fun hu => cl35 p18 hu
    let p20 := fun hu => cl555 hu p13 a1
    let p21 := of_not_ne (fun hu => cl495 p6 p16 p17 hu p19 p13 p20 a1)
    cl218 p12 p21
  have cl566 : col 43 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl563 hu a0)
    let p1 := of_not_ne (fun hu => cl559 hu a0)
    let p2 := fun hu => cl366 p1 hu
    let p3 := of_not_ne (fun hu => cl565 hu a0)
    let p4 := fun hu => cl320 hu p3
    let p5 := fun hu => cl135 hu p3
    let p6 := fun hu => cl429 hu a0
    cl473 p0 p2 p4 p5 p6
  have cl569 : col 2 ≠ 2 → col 2 ≠ 1 → col 32 ≠ 1 → col 31 ≠ 2 → col 37 = 0 → col 37 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl421 hu a4
    let p1 := fun hu => cl397 hu a4
    let p2 := of_not_ne (fun hu => cl549 hu a5 a3 p1 a0 a2)
    let p3 := fun hu => cl344 p2 hu
    let p4 := of_not_ne (fun hu => cl10 hu a1 a0)
    let p5 := fun hu => cl205 p4 hu
    let p6 := of_not_ne (fun hu => cl62 p5 a6 hu)
    let p7 := fun hu => cl315 p6 hu
    cl142 p0 p3 p7
  have cl570 : col 43 = 1 → col 38 ≠ 0 → col 12 ≠ 2 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl293 hu a0
    let p1 := of_not_ne (fun hu => cl50 hu p0 a2)
    let p2 := fun hu => cl283 p1 hu
    let p3 := fun hu => cl428 hu a0
    let p4 := of_not_ne (fun hu => cl154 a1 p3 hu)
    let p5 := fun hu => cl324 hu p4
    cl66 p2 a3 p5
  have cl571 : col 32 ≠ 1 → col 2 ≠ 2 → col 31 ≠ 2 → col 37 = 0 → col 37 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl569 a1 hu a0 a2 a3 a4 a5)
    let p1 := fun hu => cl397 hu a3
    let p2 := of_not_ne (fun hu => cl549 hu a4 a2 p1 a1 a0)
    cl209 p0 p2
  have cl574 : col 28 = 1 → col 41 ≠ 1 → col 31 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl356 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu p0 a3)
    let p2 := fun hu => cl358 p1 hu
    let p3 := fun hu => cl395 a0 hu
    let p4 := of_not_ne (fun hu => cl126 a2 p3 hu)
    let p5 := fun hu => cl411 p4 hu
    cl166 p2 a1 p5
  have cl578 : col 8 = 0 → col 18 ≠ 1 → col 32 ≠ 2 → col 5 ≠ 2 → col 37 ≠ 1 → col 15 ≠ 1 → col 40 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl199 hu a0
    let p1 := fun hu => cl441 hu
    let p2 := fun hu => cl256 a0 hu
    let p3 := of_not_ne (fun hu => cl162 p2 a6 hu)
    let p4 := fun hu => cl276 hu p3
    let p5 := of_not_ne (fun hu => cl42 p1 hu p4)
    let p6 := fun hu => cl203 hu p5
    let p7 := of_not_ne (fun hu => cl10 p0 p6 hu)
    let p8 := fun hu => cl443 hu
    let p9 := fun hu => cl484 a6 a5 a0 a4 hu a3
    let p10 := of_not_ne (fun hu => cl170 p8 hu p9)
    let p11 := fun hu => cl413 hu p10
    let p12 := of_not_ne (fun hu => cl130 hu p11 a2)
    let p13 := fun hu => cl340 hu p12
    let p14 := of_not_ne (fun hu => cl74 p13 a1 hu)
    cl210 p7 p14
  have cl582 : col 20 = 1 → col 26 = 2 → col 1 = 2 → col 5 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl326 hu a0
    let p1 := fun hu => cl230 hu a0
    let p2 := of_not_ne (fun hu => cl22 hu p1 a3)
    let p3 := fun hu => cl235 p2 hu
    let p4 := fun hu => cl566 hu
    let p5 := of_not_ne (fun hu => cl174 p3 hu p4)
    let p6 := fun hu => cl293 hu p5
    let p7 := fun hu => cl291 hu a1
    let p8 := of_not_ne (fun hu => cl50 hu p6 p7)
    let p9 := fun hu => cl286 p8 hu
    let p10 := fun hu => cl453 hu
    let p11 := fun hu => cl375 hu a1
    let p12 := of_not_ne (fun hu => cl98 p10 hu p11)
    let p13 := fun hu => cl368 hu p12
    let p14 := of_not_ne (fun hu => cl90 p9 p13 hu)
    let p15 := fun hu => cl330 hu p14
    let p16 := of_not_ne (fun hu => cl70 hu p0 p15)
    let p17 := of_not_ne (fun hu => cl534 hu a2 p13 a4 p15)
    cl331 p16 p17
  have cl583 : col 2 = 2 → col 15 ≠ 1 → col 3 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl207 a0 hu
    let p1 := of_not_ne (fun hu => cl62 hu a1 p0)
    let p2 := fun hu => cl214 hu p1
    let p3 := fun hu => cl201 a0 hu
    let p4 := of_not_ne (fun hu => cl34 a3 hu p3)
    let p5 := fun hu => cl212 hu p4
    cl14 p2 p5 a2
  have cl584 : col 20 = 1 → col 38 ≠ 2 → col 1 = 2 → col 5 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl230 hu a0
    let p1 := of_not_ne (fun hu => cl22 hu p0 a3)
    let p2 := fun hu => cl235 p1 hu
    let p3 := fun hu => cl566 hu
    let p4 := of_not_ne (fun hu => cl174 p2 hu p3)
    let p5 := fun hu => cl428 hu p4
    let p6 := of_not_ne (fun hu => cl154 hu p5 a1)
    let p7 := fun hu => cl322 hu p6
    let p8 := fun hu => cl9 hu a2
    let p9 := fun hu => cl198 a2 hu
    let p10 := fun hu => cl485 hu p8 p9
    let p11 := fun hu => cl582 a0 hu a2 a3 a4
    let p12 := of_not_ne (fun hu => cl106 hu p10 p11)
    let p13 := fun hu => cl385 p12 hu
    let p14 := of_not_ne (fun hu => cl134 p13 hu p9)
    let p15 := fun hu => cl320 hu p14
    let p16 := fun hu => cl289 hu p12
    let p17 := fun hu => cl293 hu p4
    let p18 := of_not_ne (fun hu => cl50 p16 p17 hu)
    let p19 := fun hu => cl285 p18 hu
    cl66 p7 p15 p19
  have cl586 : col 37 = 1 → col 27 ≠ 0 → col 20 = 2 → col 39 ≠ 1 → col 3 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl389 hu a0
    let p1 := of_not_ne (fun hu => cl110 a1 p0 hu)
    let p2 := fun hu => cl393 p1 hu
    let p3 := of_not_ne (fun hu => cl158 hu a3 p2)
    let p4 := fun hu => cl217 hu p3
    let p5 := of_not_ne (fun hu => cl14 p4 hu a4)
    let p6 := fun hu => cl215 p5 hu
    let p7 := fun hu => cl364 hu p3
    let p8 := fun hu => cl362 hu a0
    let p9 := of_not_ne (fun hu => cl86 p7 p8 hu)
    let p10 := fun hu => cl312 hu p9
    let p11 := of_not_ne (fun hu => cl62 hu p6 p10)
    let p12 := fun hu => cl583 hu p6 a4 a5
    let p13 := fun hu => cl422 hu a0
    let p14 := of_not_ne (fun hu => cl498 p11 hu p12 p13)
    let p15 := fun hu => cl84 hu a2
    let p16 := fun hu => cl398 hu a0
    let p17 := fun hu => cl360 a2 hu
    let p18 := fun hu => cl497 hu p15 p16 p17
    let p19 := fun hu => cl383 hu a0
    let p20 := of_not_ne (fun hu => cl500 p14 p18 p19 hu)
    let p21 := of_not_ne (fun hu => cl547 p20 hu p12)
    cl75 p14 p21
  have cl587 : col 23 = 0 → col 41 ≠ 2 → col 13 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl443 hu
    let p1 := fun hu => cl370 a0 hu
    let p2 := of_not_ne (fun hu => cl166 p1 hu a1)
    let p3 := fun hu => cl431 p2 hu
    let p4 := fun hu => cl295 hu a0
    let p5 := of_not_ne (fun hu => cl54 p4 a2 hu)
    let p6 := fun hu => cl300 p5 hu
    cl170 p0 p3 p6
  have cl588 : col 16 = 0 → col 37 ≠ 0 → col 38 ≠ 1 → col 20 = 2 → col 39 ≠ 1 → col 3 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl316 a0 hu
    let p1 := fun hu => cl586 hu p0 a3 a4 a5 a6
    let p2 := of_not_ne (fun hu => cl150 a1 p1 hu)
    let p3 := fun hu => cl322 a0 hu
    let p4 := of_not_ne (fun hu => cl154 p3 a2 hu)
    cl426 p2 p4
  have cl589 : col 20 = 2 → col 26 = 0 → col 5 ≠ 2 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl360 a0 hu
    let p1 := fun hu => cl437 hu
    let p2 := fun hu => cl195 a3 hu
    let p3 := of_not_ne (fun hu => cl18 p1 hu p2)
    let p4 := fun hu => cl221 p3 hu
    let p5 := fun hu => cl587 hu p0 p4
    let p6 := fun hu => cl327 hu a0
    let p7 := of_not_ne (fun hu => cl534 p5 a3 hu a4 p6)
    let p8 := fun hu => cl329 hu p7
    let p9 := of_not_ne (fun hu => cl70 hu p8 p6)
    let p10 := fun hu => cl334 p9 hu
    let p11 := fun hu => cl564 a1 hu
    let p12 := of_not_ne (fun hu => cl174 p10 hu p11)
    let p13 := fun hu => cl236 hu p12
    let p14 := of_not_ne (fun hu => cl22 hu p13 a2)
    let p15 := fun hu => cl385 a1 hu
    let p16 := fun hu => cl198 a3 hu
    let p17 := of_not_ne (fun hu => cl134 p15 hu p16)
    let p18 := fun hu => cl320 hu p17
    let p19 := fun hu => cl289 hu a1
    let p20 := fun hu => cl287 hu p7
    let p21 := of_not_ne (fun hu => cl50 p19 p20 hu)
    let p22 := fun hu => cl285 p21 hu
    let p23 := of_not_ne (fun hu => cl66 hu p18 p22)
    let p24 := fun hu => cl428 hu p12
    let p25 := fun hu => cl416 p17 hu
    let p26 := fun hu => cl192 a3 hu
    let p27 := of_not_ne (fun hu => cl588 p23 hu p24 a0 p25 p26 a4)
    cl232 p14 p27
  have cl590 : col 12 = 0 → col 17 ≠ 1 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl286 a0 hu
    let p1 := fun hu => cl453 hu
    let p2 := fun hu => cl289 a0 hu
    let p3 := fun hu => cl9 hu a2
    let p4 := fun hu => cl198 a2 hu
    let p5 := fun hu => cl485 hu p3 p4
    let p6 := of_not_ne (fun hu => cl106 p2 p5 hu)
    let p7 := fun hu => cl375 hu p6
    let p8 := of_not_ne (fun hu => cl98 p1 hu p7)
    let p9 := fun hu => cl368 hu p8
    let p10 := of_not_ne (fun hu => cl90 p0 p9 hu)
    let p11 := fun hu => cl330 hu p10
    let p12 := of_not_ne (fun hu => cl70 hu a1 p11)
    let p13 := of_not_ne (fun hu => cl534 hu a2 p9 a3 p11)
    cl331 p12 p13
  have cl591 : col 12 = 2 → col 16 ≠ 0 → col 1 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl9 hu a2
    let p1 := fun hu => cl198 a2 hu
    let p2 := fun hu => cl485 hu p0 p1
    let p3 := fun hu => cl291 a0 hu
    let p4 := of_not_ne (fun hu => cl106 hu p2 p3)
    let p5 := fun hu => cl385 p4 hu
    let p6 := fun hu => cl285 a0 hu
    let p7 := of_not_ne (fun hu => cl66 a1 hu p6)
    let p8 := fun hu => cl320 p7 hu
    cl134 p5 p8 p1
  have cl592 : col 41 = 2 → col 28 ≠ 0 → col 37 = 2 → col 20 ≠ 2 → col 3 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl411 hu a0
    let p1 := fun hu => cl443 hu
    let p2 := fun hu => cl432 a0 hu
    let p3 := of_not_ne (fun hu => cl170 p1 hu p2)
    let p4 := fun hu => cl413 hu p3
    let p5 := of_not_ne (fun hu => cl531 a2 p0 a1 hu p4)
    let p6 := fun hu => cl344 hu p5
    let p7 := fun hu => cl153 hu a2
    let p8 := of_not_ne (fun hu => cl549 p6 p7 p0 a1 hu p4)
    let p9 := fun hu => cl314 hu p5
    cl583 p8 p9 a4 a5
  have cl593 : col 12 = 1 → col 37 ≠ 0 → col 16 ≠ 0 → col 20 ≠ 2 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl284 a0 hu
    let p1 := of_not_ne (fun hu => cl66 a2 p0 hu)
    let p2 := fun hu => cl324 p1 hu
    let p3 := fun hu => cl293 a0 hu
    let p4 := fun hu => cl566 hu
    let p5 := of_not_ne (fun hu => cl174 hu p3 p4)
    let p6 := fun hu => cl427 hu p5
    let p7 := of_not_ne (fun hu => cl154 p6 hu p2)
    let p8 := fun hu => cl425 hu p7
    let p9 := of_not_ne (fun hu => cl150 a1 p8 hu)
    let p10 := fun hu => cl234 hu p9
    let p11 := fun hu => cl584 hu p2 a4 p10 a5
    let p12 := of_not_ne (fun hu => cl82 hu p11 a3)
    let p13 := fun hu => cl355 p12 hu
    let p14 := fun hu => cl192 a4 hu
    let p15 := fun hu => cl592 hu p13 p9 a3 p14 a5
    let p16 := fun hu => cl437 hu
    let p17 := fun hu => cl195 a4 hu
    let p18 := of_not_ne (fun hu => cl18 p16 hu p17)
    let p19 := fun hu => cl221 p18 hu
    let p20 := fun hu => cl587 hu p15 p19
    let p21 := fun hu => cl287 a0 hu
    let p22 := fun hu => cl358 p12 hu
    let p23 := of_not_ne (fun hu => cl166 p22 hu p15)
    let p24 := fun hu => cl371 hu p23
    let p25 := of_not_ne (fun hu => cl94 p20 p24 hu)
    let p26 := fun hu => cl333 hu p25
    cl534 p20 a4 p21 a5 p26
  have cl594 : col 12 = 0 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl590 a0 hu a1 a2)
    let p1 := fun hu => cl292 a0 hu
    let p2 := fun hu => cl566 hu
    let p3 := of_not_ne (fun hu => cl174 p1 hu p2)
    cl335 p0 p3
  have cl595 : col 15 ≠ 1 → col 37 = 0 → col 41 = 2 → col 3 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl443 hu
    let p1 := fun hu => cl432 a2 hu
    let p2 := of_not_ne (fun hu => cl170 p0 hu p1)
    let p3 := fun hu => cl413 hu p2
    let p4 := fun hu => cl583 hu a0 a3 a4
    let p5 := fun hu => cl411 hu a2
    let p6 := fun hu => cl151 a1 hu
    cl571 p3 p4 p5 a1 p6 a0
  have cl596 : col 37 = 0 → col 41 = 2 → col 16 ≠ 1 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl192 a3 hu
    let p1 := of_not_ne (fun hu => cl595 hu a0 a1 p0 a4)
    let p2 := fun hu => cl215 hu p1
    let p3 := of_not_ne (fun hu => cl14 hu p2 p0)
    let p4 := fun hu => cl217 p3 hu
    let p5 := fun hu => cl361 hu a0
    let p6 := fun hu => cl311 p1 hu
    let p7 := of_not_ne (fun hu => cl86 p5 p6 hu)
    let p8 := fun hu => cl366 p7 hu
    let p9 := of_not_ne (fun hu => cl158 p4 hu p8)
    let p10 := fun hu => cl416 hu p9
    let p11 := fun hu => cl198 a3 hu
    let p12 := of_not_ne (fun hu => cl134 hu p10 p11)
    let p13 := fun hu => cl319 hu p12
    let p14 := fun hu => cl388 hu a0
    let p15 := fun hu => cl392 hu p9
    let p16 := of_not_ne (fun hu => cl110 p14 p15 hu)
    let p17 := fun hu => cl318 hu p16
    cl66 p13 a2 p17
  have cl597 : col 17 = 1 → col 12 = 1 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl287 a1 hu
    let p1 := fun hu => cl73 a0 hu
    let p2 := of_not_ne (fun hu => cl534 hu a2 p0 a3 p1)
    let p3 := fun hu => cl437 hu
    let p4 := fun hu => cl195 a2 hu
    let p5 := of_not_ne (fun hu => cl18 p3 hu p4)
    let p6 := fun hu => cl221 p5 hu
    let p7 := of_not_ne (fun hu => cl587 p2 hu p6)
    let p8 := fun hu => cl284 a1 hu
    let p9 := fun hu => cl596 hu p7 p8 a2 a3
    let p10 := fun hu => cl360 hu p7
    let p11 := of_not_ne (fun hu => cl593 a1 p9 hu p10 a2 a3)
    let p12 := fun hu => cl319 p11 hu
    let p13 := fun hu => cl198 a2 hu
    let p14 := of_not_ne (fun hu => cl134 p12 hu p13)
    let p15 := fun hu => cl416 p14 hu
    let p16 := fun hu => cl316 p11 hu
    let p17 := fun hu => cl326 a0 hu
    let p18 := of_not_ne (fun hu => cl82 hu p17 p10)
    let p19 := fun hu => cl355 p18 hu
    let p20 := fun hu => cl192 a2 hu
    let p21 := fun hu => cl592 p7 p19 hu p10 p20 a3
    let p22 := of_not_ne (fun hu => cl150 p9 hu p21)
    let p23 := fun hu => cl389 hu p22
    let p24 := of_not_ne (fun hu => cl110 p16 p23 hu)
    let p25 := fun hu => cl393 p24 hu
    let p26 := of_not_ne (fun hu => cl158 hu p15 p25)
    let p27 := fun hu => cl217 hu p26
    let p28 := of_not_ne (fun hu => cl14 p27 hu p20)
    let p29 := fun hu => cl215 p28 hu
    let p30 := fun hu => cl364 hu p26
    let p31 := fun hu => cl362 hu p22
    let p32 := of_not_ne (fun hu => cl86 p30 p31 hu)
    let p33 := fun hu => cl312 hu p32
    let p34 := of_not_ne (fun hu => cl62 hu p29 p33)
    let p35 := fun hu => cl583 hu p29 p20 a3
    let p36 := fun hu => cl422 hu p22
    let p37 := of_not_ne (fun hu => cl498 p34 hu p35 p36)
    let p38 := fun hu => cl340 p37 hu
    let p39 := fun hu => cl443 hu
    let p40 := fun hu => cl295 hu p2
    let p41 := of_not_ne (fun hu => cl54 p40 p6 hu)
    let p42 := fun hu => cl300 p41 hu
    let p43 := of_not_ne (fun hu => cl170 p39 hu p42)
    let p44 := fun hu => cl413 hu p43
    let p45 := fun hu => cl75 p37 hu
    let p46 := fun hu => cl547 hu p45 p35
    cl130 p38 p44 p46
  have cl598 : col 21 = 2 → col 2 ≠ 2 → col 15 ≠ 1 → col 37 ≠ 0 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl312 hu a0
    let p1 := of_not_ne (fun hu => cl62 hu a2 p0)
    let p2 := fun hu => cl363 a0 hu
    let p3 := of_not_ne (fun hu => cl150 a3 hu p2)
    let p4 := fun hu => cl422 hu p3
    let p5 := of_not_ne (fun hu => cl498 p1 hu a1 p4)
    let p6 := fun hu => cl340 p5 hu
    let p7 := fun hu => cl75 p5 hu
    let p8 := fun hu => cl547 hu p7 a1
    cl130 p6 a4 p8
  have cl599 : col 37 = 2 → col 41 = 2 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl426 a0 hu
    let p1 := fun hu => cl234 hu a0
    let p2 := fun hu => cl584 hu p0 a2 p1 a3
    let p3 := fun hu => cl360 hu a1
    let p4 := of_not_ne (fun hu => cl82 hu p2 p3)
    let p5 := fun hu => cl192 a2 hu
    let p6 := of_not_ne (fun hu => cl592 a1 hu a0 p3 p5 a3)
    cl355 p4 p6
  have cl600 : col 39 = 0 → col 21 ≠ 1 → col 37 ≠ 0 → col 32 ≠ 1 → col 3 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl364 hu a0
    let p1 := of_not_ne (fun hu => cl86 p0 a1 hu)
    let p2 := fun hu => cl217 hu a0
    let p3 := of_not_ne (fun hu => cl14 p2 hu a4)
    let p4 := fun hu => cl215 p3 hu
    let p5 := fun hu => cl583 hu p4 a4 a5
    cl598 p1 p5 p4 a2 a3
  have cl601 : col 21 = 2 → col 15 ≠ 1 → col 37 = 1 → col 37 ≠ 0 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl312 hu a0
    let p1 := of_not_ne (fun hu => cl62 hu a1 p0)
    let p2 := fun hu => cl192 a4 hu
    let p3 := fun hu => cl583 hu a1 p2 a5
    let p4 := fun hu => cl422 hu a2
    let p5 := of_not_ne (fun hu => cl498 p1 hu p3 p4)
    let p6 := fun hu => cl383 hu a2
    let p7 := of_not_ne (fun hu => cl598 a0 p3 a1 a3 hu)
    let p8 := fun hu => cl133 p7 hu
    let p9 := of_not_ne (fun hu => cl500 p5 hu p6 p8)
    let p10 := fun hu => cl398 hu a2
    let p11 := fun hu => cl443 hu
    let p12 := fun hu => cl413 p7 hu
    let p13 := of_not_ne (fun hu => cl170 p11 p12 hu)
    let p14 := fun hu => cl432 hu p13
    let p15 := of_not_ne (fun hu => cl497 p9 hu p10 p14)
    let p16 := fun hu => cl325 hu p15
    let p17 := fun hu => cl437 hu
    let p18 := fun hu => cl195 a4 hu
    let p19 := of_not_ne (fun hu => cl18 p17 hu p18)
    let p20 := fun hu => cl221 p19 hu
    let p21 := fun hu => cl587 hu p14 p20
    let p22 := fun hu => cl409 p9 hu
    let p23 := of_not_ne (fun hu => cl166 p22 hu p14)
    let p24 := fun hu => cl371 hu p23
    let p25 := of_not_ne (fun hu => cl94 p21 p24 hu)
    let p26 := fun hu => cl333 hu p25
    let p27 := of_not_ne (fun hu => cl70 p16 hu p26)
    let p28 := fun hu => cl205 hu p1
    let p29 := of_not_ne (fun hu => cl10 p28 hu p3)
    let p30 := fun hu => cl200 p29 hu
    let p31 := of_not_ne (fun hu => cl34 a5 p30 hu)
    let p32 := fun hu => cl306 hu p25
    let p33 := fun hu => cl300 hu p13
    let p34 := of_not_ne (fun hu => cl448 a4 hu p33)
    let p35 := fun hu => cl3 hu p34
    let p36 := fun hu => cl490 hu p32 p30 p35
    let p37 := of_not_ne (fun hu => cl491 p31 p36 p32 hu p35)
    cl329 p27 p37
  have cl602 : col 17 = 1 → col 23 ≠ 0 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl329 a0 hu
    let p1 := fun hu => cl73 a0 hu
    cl534 a1 a2 p0 a3 p1
  have cl603 : col 16 ≠ 0 → col 20 ≠ 2 → col 37 ≠ 0 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl594 hu a3 a4
    let p1 := fun hu => cl593 hu a2 a0 a1 a3 a4
    let p2 := fun hu => cl591 hu a0 a3
    cl50 p0 p1 p2
  have cl604 : col 16 = 0 → col 39 ≠ 0 → col 27 ≠ 1 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl319 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a3)
    let p2 := fun hu => cl416 p1 hu
    let p3 := fun hu => cl316 a0 hu
    let p4 := of_not_ne (fun hu => cl110 p3 a2 hu)
    let p5 := fun hu => cl393 p4 hu
    cl158 a1 p2 p5
  have cl605 : col 16 ≠ 0 → col 5 ≠ 1 → col 37 ≠ 0 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl594 hu a3 a4
    let p1 := fun hu => cl591 hu a0 a3
    let p2 := of_not_ne (fun hu => cl50 p0 hu p1)
    let p3 := fun hu => cl287 p2 hu
    let p4 := of_not_ne (fun hu => cl603 a0 hu a2 a3 a4)
    let p5 := fun hu => cl327 hu p4
    let p6 := of_not_ne (fun hu => cl534 hu a3 p3 a4 p5)
    let p7 := fun hu => cl360 p4 hu
    let p8 := fun hu => cl437 hu
    let p9 := fun hu => cl195 a3 hu
    let p10 := of_not_ne (fun hu => cl18 p8 hu p9)
    let p11 := fun hu => cl221 p10 hu
    cl587 p6 p7 p11
  have cl606 : col 37 = 1 → col 37 ≠ 0 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl233 hu a0
    let p1 := of_not_ne (fun hu => cl605 hu p0 a1 a2 a3)
    let p2 := fun hu => cl389 hu a0
    let p3 := fun hu => cl198 a2 hu
    let p4 := of_not_ne (fun hu => cl604 p1 hu p2 p3)
    let p5 := fun hu => cl364 hu p4
    let p6 := fun hu => cl362 hu a0
    let p7 := of_not_ne (fun hu => cl86 p5 p6 hu)
    let p8 := fun hu => cl217 hu p4
    let p9 := fun hu => cl192 a2 hu
    let p10 := of_not_ne (fun hu => cl14 p8 hu p9)
    let p11 := fun hu => cl215 p10 hu
    cl601 p7 p11 a0 a1 a2 a3
  have cl607 : col 17 = 2 → col 23 ≠ 0 → col 20 ≠ 1 → col 41 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl327 a0 hu
    let p1 := of_not_ne (fun hu => cl82 hu a2 p0)
    let p2 := fun hu => cl358 p1 hu
    let p3 := fun hu => cl333 a0 hu
    let p4 := of_not_ne (fun hu => cl94 a1 hu p3)
    let p5 := fun hu => cl371 p4 hu
    cl166 p2 p5 a3
  have cl608 : col 37 = 2 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl594 hu a1 a2
    let p1 := fun hu => cl599 a0 hu a1 a2
    let p2 := fun hu => cl437 hu
    let p3 := fun hu => cl195 a1 hu
    let p4 := of_not_ne (fun hu => cl18 p2 hu p3)
    let p5 := fun hu => cl221 p4 hu
    let p6 := fun hu => cl587 hu p1 p5
    let p7 := fun hu => cl426 a0 hu
    let p8 := fun hu => cl234 hu a0
    let p9 := fun hu => cl584 hu p7 a1 p8 a2
    let p10 := fun hu => cl607 hu p6 p9 p1
    let p11 := of_not_ne (fun hu => cl534 p6 a1 hu a2 p10)
    let p12 := fun hu => cl287 hu p11
    let p13 := of_not_ne (fun hu => cl50 p0 p12 hu)
    let p14 := fun hu => cl602 hu p6 a1 a2
    let p15 := of_not_ne (fun hu => cl70 hu p14 p10)
    let p16 := fun hu => cl325 p15 hu
    let p17 := of_not_ne (fun hu => cl82 p16 p9 hu)
    let p18 := fun hu => cl589 p17 hu p8 a1 a2
    let p19 := fun hu => cl9 hu a1
    let p20 := fun hu => cl198 a1 hu
    let p21 := fun hu => cl485 hu p19 p20
    let p22 := of_not_ne (fun hu => cl106 p18 p21 hu)
    cl291 p13 p22
  have cl609 : col 20 = 2 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl360 a0 hu
    let p1 := fun hu => cl437 hu
    let p2 := fun hu => cl195 a1 hu
    let p3 := of_not_ne (fun hu => cl18 p1 hu p2)
    let p4 := fun hu => cl221 p3 hu
    let p5 := fun hu => cl587 hu p0 p4
    let p6 := fun hu => cl594 hu a1 a2
    let p7 := fun hu => cl231 hu a0
    let p8 := fun hu => cl589 a0 hu p7 a1 a2
    let p9 := fun hu => cl9 hu a1
    let p10 := fun hu => cl198 a1 hu
    let p11 := fun hu => cl485 hu p9 p10
    let p12 := of_not_ne (fun hu => cl106 p8 p11 hu)
    let p13 := fun hu => cl291 hu p12
    let p14 := of_not_ne (fun hu => cl50 p6 hu p13)
    let p15 := fun hu => cl287 p14 hu
    let p16 := fun hu => cl327 hu a0
    cl534 p5 a1 p15 a2 p16
  have cl610 : col 37 ≠ 0 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl606 hu a0 a1 a2
    let p1 := fun hu => cl608 hu a1 a2
    cl150 a0 p0 p1
  have cl611 : col 17 = 1 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl594 hu a1 a2
    let p1 := fun hu => cl597 a0 hu a1 a2
    let p2 := of_not_ne (fun hu => cl50 p0 p1 hu)
    let p3 := of_not_ne (fun hu => cl591 p2 hu a1)
    let p4 := of_not_ne (fun hu => cl610 hu a1 a2)
    let p5 := fun hu => cl329 a0 hu
    let p6 := fun hu => cl73 a0 hu
    let p7 := of_not_ne (fun hu => cl534 hu a1 p5 a2 p6)
    let p8 := fun hu => cl437 hu
    let p9 := fun hu => cl195 a1 hu
    let p10 := of_not_ne (fun hu => cl18 p8 hu p9)
    let p11 := fun hu => cl221 p10 hu
    let p12 := of_not_ne (fun hu => cl587 p7 hu p11)
    let p13 := of_not_ne (fun hu => cl596 p4 p12 hu a1 a2)
    cl67 p3 p13
  have cl612 : col 16 = 1 → col 12 ≠ 0 → col 1 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl284 hu a0
    let p1 := fun hu => cl67 hu a0
    let p2 := fun hu => cl591 hu p1 a2
    cl50 a1 p0 p2
  have cl613 : col 20 ≠ 1 → col 23 ≠ 0 → col 41 ≠ 2 → col 17 ≠ 1 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl82 hu a0 a4)
    let p1 := fun hu => cl325 hu p0
    let p2 := fun hu => cl607 hu a1 a0 a2
    cl70 p1 a3 p2
  have cl614 : col 15 ≠ 1 → col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl610 hu a1 a2)
    let p1 := fun hu => cl192 a1 hu
    let p2 := fun hu => cl595 a0 p0 hu p1 a2
    let p3 := fun hu => cl437 hu
    let p4 := fun hu => cl195 a1 hu
    let p5 := of_not_ne (fun hu => cl18 p3 hu p4)
    let p6 := fun hu => cl221 p5 hu
    let p7 := fun hu => cl587 hu p2 p6
    let p8 := fun hu => cl611 hu a1 a2
    let p9 := fun hu => cl609 hu a1 a2
    let p10 := of_not_ne (fun hu => cl613 hu p7 p2 p8 p9)
    let p11 := fun hu => cl83 hu p10
    let p12 := fun hu => cl356 p10 hu
    let p13 := fun hu => cl497 hu p11 p12 p2
    let p14 := fun hu => cl397 hu p0
    let p15 := of_not_ne (fun hu => cl114 p14 p12 hu)
    let p16 := fun hu => cl396 p15 hu
    let p17 := of_not_ne (fun hu => cl126 p13 hu p16)
    let p18 := fun hu => cl583 hu a0 p1 a2
    let p19 := fun hu => cl151 p0 hu
    let p20 := of_not_ne (fun hu => cl571 hu p18 p16 p0 p19 a0)
    cl407 p17 p20
  have cl615 : col 1 = 2 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl614 hu a0 a1)
    let p1 := fun hu => cl215 hu p0
    let p2 := fun hu => cl192 a0 hu
    let p3 := of_not_ne (fun hu => cl14 hu p1 p2)
    let p4 := fun hu => cl217 p3 hu
    let p5 := of_not_ne (fun hu => cl610 hu a0 a1)
    let p6 := fun hu => cl361 hu p5
    let p7 := fun hu => cl311 p0 hu
    let p8 := of_not_ne (fun hu => cl86 p6 p7 hu)
    let p9 := fun hu => cl366 p8 hu
    let p10 := of_not_ne (fun hu => cl158 p4 hu p9)
    let p11 := fun hu => cl392 hu p10
    let p12 := fun hu => cl198 a0 hu
    let p13 := fun hu => cl604 hu p4 p11 p12
    let p14 := fun hu => cl594 hu a0 a1
    let p15 := fun hu => cl612 hu p14 a0
    let p16 := of_not_ne (fun hu => cl66 p13 p15 hu)
    let p17 := fun hu => cl388 hu p5
    let p18 := of_not_ne (fun hu => cl110 p17 p11 hu)
    cl318 p16 p18
  have cl616 : col 23 = 1 → col 22 ≠ 2 → col 1 = 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl453 hu
    let p1 := fun hu => cl305 hu a0
    let p2 := fun hu => cl296 hu a0
    let p3 := fun hu => cl437 hu
    let p4 := fun hu => cl194 a2 hu
    let p5 := of_not_ne (fun hu => cl18 p3 p4 hu)
    let p6 := fun hu => cl222 p5 hu
    let p7 := of_not_ne (fun hu => cl54 hu p2 p6)
    let p8 := fun hu => cl184 hu p7
    let p9 := fun hu => cl179 hu a2
    let p10 := of_not_ne (fun hu => cl2 p8 p9 hu)
    let p11 := fun hu => cl189 p10 hu
    let p12 := of_not_ne (fun hu => cl58 hu p1 p11)
    let p13 := fun hu => cl301 p12 hu
    let p14 := of_not_ne (fun hu => cl90 p13 hu a1)
    let p15 := fun hu => cl368 p14 hu
    let p16 := fun hu => cl307 p12 hu
    let p17 := of_not_ne (fun hu => cl482 a2 a3 hu p8)
    let p18 := fun hu => cl257 p17 hu
    let p19 := of_not_ne (fun hu => cl162 p16 p18 hu)
    let p20 := fun hu => cl378 hu p19
    cl98 p0 p15 p20
  have cl617 : col 23 = 0 → col 41 ≠ 2 → col 15 = 1 → col 37 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl152 a3 hu
    let p1 := fun hu => cl311 a2 hu
    let p2 := fun hu => cl151 a3 hu
    let p3 := fun hu => cl370 a0 hu
    let p4 := of_not_ne (fun hu => cl166 p3 hu a1)
    let p5 := fun hu => cl410 hu p4
    let p6 := fun hu => cl206 hu a2
    let p7 := of_not_ne (fun hu => cl463 p0 p1 p2 p5 p6 hu)
    let p8 := fun hu => cl443 hu
    let p9 := of_not_ne (fun hu => cl587 a0 a1 hu)
    let p10 := fun hu => cl299 p9 hu
    let p11 := of_not_ne (fun hu => cl170 p8 p10 hu)
    cl414 p7 p11
  have cl618 : col 13 = 1 → col 41 ≠ 2 → col 16 ≠ 1 → col 1 = 1 → col 3 ≠ 2 → col 15 = 1 → col 37 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl152 a6 hu
    let p1 := fun hu => cl311 a5 hu
    let p2 := fun hu => cl151 a6 hu
    let p3 := fun hu => cl206 hu a5
    let p4 := fun hu => cl443 hu
    let p5 := fun hu => cl299 a0 hu
    let p6 := of_not_ne (fun hu => cl170 p4 p5 hu)
    let p7 := fun hu => cl414 hu p6
    let p8 := of_not_ne (fun hu => cl463 p0 p1 p2 hu p3 p7)
    let p9 := fun hu => cl410 p8 hu
    let p10 := of_not_ne (fun hu => cl166 hu p9 a1)
    let p11 := fun hu => cl358 hu p10
    let p12 := of_not_ne (fun hu => cl471 p8 a6 a1 hu)
    let p13 := fun hu => cl231 p12 hu
    let p14 := of_not_ne (fun hu => cl82 p11 hu p13)
    let p15 := fun hu => cl326 hu p14
    let p16 := fun hu => cl617 hu a1 a5 a6
    let p17 := fun hu => cl296 a0 hu
    let p18 := of_not_ne (fun hu => cl94 p16 p17 hu)
    let p19 := fun hu => cl333 hu p18
    let p20 := of_not_ne (fun hu => cl70 hu p15 p19)
    let p21 := fun hu => cl328 p20 hu
    let p22 := fun hu => cl334 p20 hu
    let p23 := fun hu => cl538 a5 hu
    let p24 := of_not_ne (fun hu => cl174 p22 hu p23)
    let p25 := fun hu => cl424 a6 hu
    let p26 := of_not_ne (fun hu => cl570 p24 p25 hu a2)
    let p27 := fun hu => cl288 p26 hu
    let p28 := of_not_ne (fun hu => cl90 p21 hu p27)
    let p29 := fun hu => cl302 hu p28
    let p30 := fun hu => cl306 hu p18
    let p31 := of_not_ne (fun hu => cl58 hu p29 p30)
    let p32 := fun hu => cl187 hu p31
    let p33 := of_not_ne (fun hu => cl482 a3 a4 hu p32)
    let p34 := fun hu => cl307 p31 hu
    let p35 := fun hu => cl453 hu
    let p36 := fun hu => cl368 p28 hu
    let p37 := of_not_ne (fun hu => cl98 p35 p36 hu)
    let p38 := fun hu => cl378 p37 hu
    let p39 := of_not_ne (fun hu => cl162 p34 hu p38)
    cl257 p33 p39
  have cl619 : col 22 = 1 → col 40 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl302 hu a0
    let p1 := of_not_ne (fun hu => cl58 hu p0 a2)
    let p2 := fun hu => cl307 p1 hu
    let p3 := fun hu => cl453 hu
    let p4 := fun hu => cl368 a0 hu
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl378 p5 hu
    cl162 p2 a1 p6
  have cl620 : col 41 = 0 → col 20 ≠ 1 → col 41 ≠ 2 → col 31 ≠ 2 → col 37 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl358 hu a0
    let p1 := fun hu => cl409 hu a0
    let p2 := of_not_ne (fun hu => cl126 p1 hu a3)
    let p3 := fun hu => cl395 hu p2
    let p4 := of_not_ne (fun hu => cl82 p0 a1 hu)
    let p5 := fun hu => cl231 hu p4
    cl467 a4 p0 p3 p5
  have cl621 : col 41 = 1 → col 15 = 1 → col 37 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl152 a2 hu
    let p1 := fun hu => cl311 a1 hu
    let p2 := fun hu => cl151 a2 hu
    let p3 := fun hu => cl410 hu a0
    let p4 := fun hu => cl206 hu a1
    let p5 := of_not_ne (fun hu => cl463 p0 p1 p2 p3 p4 hu)
    let p6 := fun hu => cl443 hu
    let p7 := fun hu => cl431 a0 hu
    let p8 := of_not_ne (fun hu => cl170 p6 p7 hu)
    cl414 p5 p8
  have cl622 : col 22 ≠ 2 → col 17 ≠ 1 → col 22 ≠ 1 → col 23 ≠ 0 → col 1 = 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl90 hu a2 a0)
    let p1 := fun hu => cl328 hu p0
    let p2 := of_not_ne (fun hu => cl70 p1 a1 hu)
    let p3 := fun hu => cl616 hu a0 a4 a5
    let p4 := of_not_ne (fun hu => cl94 a3 p3 hu)
    cl333 p2 p4
  have cl623 : col 41 ≠ 2 → col 31 ≠ 2 → col 16 ≠ 1 → col 1 = 1 → col 3 ≠ 2 → col 15 = 1 → col 37 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl621 hu a5 a6
    let p1 := of_not_ne (fun hu => cl166 hu p0 a0)
    let p2 := of_not_ne (fun hu => cl620 p1 hu a0 a1 a6)
    let p3 := fun hu => cl326 hu p2
    let p4 := fun hu => cl618 hu a0 a2 a3 a4 a5 a6
    let p5 := fun hu => cl437 hu
    let p6 := fun hu => cl194 a3 hu
    let p7 := of_not_ne (fun hu => cl18 p5 p6 hu)
    let p8 := fun hu => cl222 p7 hu
    let p9 := of_not_ne (fun hu => cl54 hu p4 p8)
    let p10 := fun hu => cl184 hu p9
    let p11 := of_not_ne (fun hu => cl482 a3 a4 hu p10)
    let p12 := fun hu => cl257 p11 hu
    let p13 := fun hu => cl179 hu a3
    let p14 := of_not_ne (fun hu => cl2 p10 p13 hu)
    let p15 := fun hu => cl189 p14 hu
    let p16 := fun hu => cl619 hu p12 p15
    let p17 := fun hu => cl617 hu a0 a5 a6
    let p18 := of_not_ne (fun hu => cl622 hu p3 p16 p17 a3 a4)
    let p19 := fun hu => cl330 hu p18
    let p20 := of_not_ne (fun hu => cl70 hu p3 p19)
    let p21 := fun hu => cl424 a6 hu
    let p22 := fun hu => cl288 hu p18
    let p23 := fun hu => cl570 hu p21 p22 a2
    let p24 := fun hu => cl538 a5 hu
    let p25 := of_not_ne (fun hu => cl174 hu p23 p24)
    cl334 p20 p25
  have cl624 : col 23 = 1 → col 16 ≠ 1 → col 1 = 1 → col 3 ≠ 2 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl332 hu a0
    let p1 := of_not_ne (fun hu => cl616 a0 hu a2 a3)
    let p2 := fun hu => cl330 hu p1
    let p3 := of_not_ne (fun hu => cl70 hu p0 p2)
    let p4 := fun hu => cl288 hu p1
    let p5 := fun hu => cl570 hu a4 p4 a1
    let p6 := fun hu => cl197 a2 hu
    let p7 := fun hu => cl565 p6 hu
    let p8 := of_not_ne (fun hu => cl174 hu p5 p7)
    cl334 p3 p8
  have cl625 : col 22 = 2 → col 17 ≠ 1 → col 16 ≠ 1 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl330 hu a0
    let p1 := of_not_ne (fun hu => cl70 hu a1 p0)
    let p2 := fun hu => cl288 hu a0
    let p3 := fun hu => cl570 hu a3 p2 a2
    let p4 := fun hu => cl566 hu
    let p5 := of_not_ne (fun hu => cl174 hu p3 p4)
    cl334 p1 p5
  have cl626 : col 17 = 0 → col 22 ≠ 2 → col 23 ≠ 1 → col 1 = 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl71 a0 hu
    let p1 := fun hu => cl331 a0 hu
    let p2 := of_not_ne (fun hu => cl622 a1 p0 hu p1 a3 a4)
    let p3 := of_not_ne (fun hu => cl94 p1 a2 hu)
    let p4 := fun hu => cl306 hu p3
    let p5 := of_not_ne (fun hu => cl619 p2 hu p4)
    let p6 := fun hu => cl257 hu p5
    let p7 := fun hu => cl302 hu p2
    let p8 := of_not_ne (fun hu => cl58 hu p7 p4)
    let p9 := fun hu => cl187 hu p8
    cl482 a3 a4 p6 p9
  have cl627 : col 23 = 0 → col 13 ≠ 2 → col 15 = 1 → col 37 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl443 hu
    let p1 := fun hu => cl295 hu a0
    let p2 := of_not_ne (fun hu => cl54 p1 hu a1)
    let p3 := fun hu => cl299 p2 hu
    let p4 := of_not_ne (fun hu => cl617 a0 hu a2 a3)
    let p5 := fun hu => cl432 p4 hu
    cl170 p0 p3 p5
  have cl628 : col 31 = 2 → col 15 = 1 → col 37 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl152 a2 hu
    let p1 := fun hu => cl311 a1 hu
    let p2 := fun hu => cl151 a2 hu
    let p3 := fun hu => cl129 hu a0
    let p4 := fun hu => cl206 hu a1
    let p5 := fun hu => cl408 a0 hu
    cl463 p0 p1 p2 p3 p4 p5
  have cl629 : col 23 = 2 → col 17 ≠ 1 → col 12 ≠ 1 → col 26 ≠ 2 → col 1 = 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl333 hu a0
    let p1 := of_not_ne (fun hu => cl70 hu a1 p0)
    let p2 := fun hu => cl97 hu a0
    let p3 := of_not_ne (fun hu => cl626 p1 hu p2 a4 a5)
    let p4 := fun hu => cl288 hu p3
    let p5 := of_not_ne (fun hu => cl50 hu a2 p4)
    let p6 := fun hu => cl93 hu p3
    let p7 := fun hu => cl460 hu p6 p4
    let p8 := of_not_ne (fun hu => cl106 hu p7 a3)
    cl289 p5 p8
  have cl630 : col 41 ≠ 2 → col 26 ≠ 2 → col 1 = 1 → col 3 ≠ 2 → col 15 = 1 → col 37 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl628 hu a4 a5
    let p1 := of_not_ne (fun hu => cl623 a0 p0 hu a2 a3 a4 a5)
    let p2 := fun hu => cl284 hu p1
    let p3 := fun hu => cl617 hu a0 a4 a5
    let p4 := fun hu => cl621 hu a4 a5
    let p5 := of_not_ne (fun hu => cl166 hu p4 a0)
    let p6 := of_not_ne (fun hu => cl620 p5 hu a0 p0 a5)
    let p7 := fun hu => cl326 hu p6
    let p8 := fun hu => cl629 hu p7 p2 a1 a2 a3
    let p9 := of_not_ne (fun hu => cl94 p3 hu p8)
    let p10 := of_not_ne (fun hu => cl616 p9 hu a2 a3)
    let p11 := fun hu => cl288 hu p10
    let p12 := of_not_ne (fun hu => cl50 hu p2 p11)
    let p13 := fun hu => cl93 hu p10
    let p14 := fun hu => cl460 hu p13 p11
    let p15 := of_not_ne (fun hu => cl106 hu p14 a1)
    cl289 p12 p15
  have cl631 : col 3 ≠ 2 → col 15 = 1 → col 37 = 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl215 hu a1
    let p2 := of_not_ne (fun hu => cl14 hu p1 a0)
    let p3 := fun hu => cl190 hu p2
    let p4 := of_not_ne (fun hu => cl6 p3 hu a3)
    let p5 := fun hu => cl194 p4 hu
    let p6 := of_not_ne (fun hu => cl18 p0 p5 hu)
    let p7 := fun hu => cl222 p6 hu
    let p8 := fun hu => cl627 hu p7 a1 a2
    let p9 := fun hu => cl197 p4 hu
    let p10 := fun hu => cl505 hu a3 p9
    let p11 := of_not_ne (fun hu => cl630 hu p10 p4 a0 a1 a2)
    let p12 := fun hu => cl372 hu p11
    let p13 := of_not_ne (fun hu => cl94 p8 hu p12)
    let p14 := fun hu => cl424 a2 hu
    let p15 := of_not_ne (fun hu => cl624 p13 hu p4 a0 p14)
    let p16 := fun hu => cl284 hu p15
    let p17 := of_not_ne (fun hu => cl616 p13 hu p4 a0)
    let p18 := fun hu => cl288 hu p17
    let p19 := of_not_ne (fun hu => cl50 hu p16 p18)
    let p20 := fun hu => cl93 hu p17
    let p21 := fun hu => cl460 hu p20 p18
    let p22 := of_not_ne (fun hu => cl106 hu p21 p10)
    cl289 p19 p22
  have cl632 : col 23 = 1 → col 13 ≠ 2 → col 26 ≠ 2 → col 12 ≠ 1 → col 0 ≠ 1 → col 40 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl305 hu a0
    let p1 := fun hu => cl296 hu a0
    let p2 := of_not_ne (fun hu => cl54 hu p1 a1)
    let p3 := fun hu => cl184 hu p2
    let p4 := of_not_ne (fun hu => cl2 p3 a4 hu)
    let p5 := fun hu => cl189 p4 hu
    let p6 := of_not_ne (fun hu => cl58 hu p0 p5)
    let p7 := fun hu => cl301 p6 hu
    let p8 := fun hu => cl619 hu a5 p5
    let p9 := of_not_ne (fun hu => cl90 p7 p8 hu)
    let p10 := fun hu => cl288 hu p9
    let p11 := of_not_ne (fun hu => cl50 hu a3 p10)
    let p12 := fun hu => cl460 hu p8 p10
    let p13 := of_not_ne (fun hu => cl106 hu p12 a2)
    cl289 p11 p13
  have cl633 : col 23 = 2 → col 26 ≠ 2 → col 12 ≠ 1 → col 40 ≠ 1 → col 31 ≠ 2 → col 41 ≠ 1 → col 37 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl372 a0 hu
    let p1 := of_not_ne (fun hu => cl166 hu a5 p0)
    let p2 := of_not_ne (fun hu => cl620 p1 hu p0 a4 a6)
    let p3 := fun hu => cl326 hu p2
    let p4 := fun hu => cl333 hu a0
    let p5 := of_not_ne (fun hu => cl70 hu p3 p4)
    let p6 := fun hu => cl328 p5 hu
    let p7 := fun hu => cl306 hu a0
    let p8 := fun hu => cl619 hu a3 p7
    let p9 := of_not_ne (fun hu => cl90 p6 p8 hu)
    let p10 := fun hu => cl288 hu p9
    let p11 := of_not_ne (fun hu => cl50 hu a2 p10)
    let p12 := fun hu => cl460 hu p8 p10
    let p13 := of_not_ne (fun hu => cl106 hu p12 a1)
    cl289 p11 p13
  have cl634 : col 23 = 0 → col 3 = 2 → col 15 = 1 → col 37 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl206 hu a2
    let p1 := of_not_ne (fun hu => cl519 a0 a1 p0 hu)
    let p2 := of_not_ne (fun hu => cl627 a0 hu a2 a3)
    cl57 p1 p2
  have cl635 : col 13 = 2 → col 0 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl186 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a1 p0)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl437 hu
    let p4 := fun hu => cl222 hu a0
    let p5 := of_not_ne (fun hu => cl18 p3 hu p4)
    let p6 := fun hu => cl194 hu p5
    cl6 p2 p6 a2
  have cl636 : col 23 = 1 → col 0 ≠ 1 → col 40 ≠ 1 → col 38 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl635 hu a1 a4
    let p1 := fun hu => cl305 hu a0
    let p2 := fun hu => cl296 hu a0
    let p3 := of_not_ne (fun hu => cl54 hu p2 p0)
    let p4 := fun hu => cl184 hu p3
    let p5 := of_not_ne (fun hu => cl2 p4 a1 hu)
    let p6 := fun hu => cl189 p5 hu
    let p7 := of_not_ne (fun hu => cl58 hu p1 p6)
    let p8 := fun hu => cl301 p7 hu
    let p9 := fun hu => cl619 hu a2 p6
    let p10 := of_not_ne (fun hu => cl90 p8 p9 hu)
    let p11 := fun hu => cl332 hu a0
    let p12 := of_not_ne (fun hu => cl625 p10 p11 hu a3)
    let p13 := fun hu => cl320 p12 hu
    let p14 := fun hu => cl505 hu a4 p13
    let p15 := fun hu => cl284 hu p12
    cl632 a0 p0 p14 p15 a1 a2
  have cl637 : col 15 = 1 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl615 hu a2
    let p1 := of_not_ne (fun hu => cl631 hu a0 a1 p0)
    let p2 := fun hu => cl634 hu p1 a0 a1
    let p3 := fun hu => cl213 p1 hu
    let p4 := of_not_ne (fun hu => cl34 a2 hu p3)
    let p5 := fun hu => cl182 hu p4
    let p6 := fun hu => cl206 hu a0
    let p7 := fun hu => cl523 hu p3 p6
    let p8 := fun hu => cl424 a1 hu
    let p9 := fun hu => cl636 hu p5 p7 p8 p0
    let p10 := of_not_ne (fun hu => cl94 p2 p9 hu)
    let p11 := fun hu => cl621 hu a0 a1
    let p12 := fun hu => cl372 p10 hu
    let p13 := of_not_ne (fun hu => cl166 hu p11 p12)
    let p14 := fun hu => cl628 hu a0 a1
    let p15 := of_not_ne (fun hu => cl620 p13 hu p12 p14 a1)
    let p16 := fun hu => cl326 hu p15
    let p17 := fun hu => cl333 hu p10
    let p18 := of_not_ne (fun hu => cl70 hu p16 p17)
    let p19 := fun hu => cl334 p18 hu
    let p20 := fun hu => cl538 a0 hu
    let p21 := of_not_ne (fun hu => cl174 p19 hu p20)
    let p22 := fun hu => cl293 hu p21
    let p23 := of_not_ne (fun hu => cl633 p10 hu p22 p7 p14 p11 a1)
    let p24 := fun hu => cl328 p18 hu
    let p25 := fun hu => cl306 hu p10
    let p26 := fun hu => cl619 hu p7 p25
    let p27 := of_not_ne (fun hu => cl90 p24 p26 hu)
    let p28 := fun hu => cl288 hu p27
    let p29 := of_not_ne (fun hu => cl570 p21 p8 p28 hu)
    let p30 := fun hu => cl320 p29 hu
    cl505 p23 p0 p30
  have cl638 : col 26 = 2 → col 12 ≠ 1 → col 38 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl291 hu a0
    let p1 := of_not_ne (fun hu => cl50 hu a1 p0)
    let p2 := fun hu => cl292 p1 hu
    let p3 := of_not_ne (fun hu => cl505 a0 a3 hu)
    let p4 := fun hu => cl320 hu p3
    let p5 := fun hu => cl570 hu a2 p0 p4
    let p6 := fun hu => cl566 hu
    cl174 p2 p5 p6
  have cl639 : col 23 = 0 → col 32 ≠ 1 → col 39 = 0 → col 3 = 2 → col 8 = 1 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl200 hu a4
    let p1 := fun hu => cl443 hu
    let p2 := of_not_ne (fun hu => cl519 a0 a3 p0 hu)
    let p3 := fun hu => cl299 p2 hu
    let p4 := of_not_ne (fun hu => cl170 p1 p3 hu)
    let p5 := fun hu => cl414 hu p4
    let p6 := fun hu => cl465 hu p0 p5
    let p7 := of_not_ne (fun hu => cl458 a2 a5 hu p6 a4)
    let p8 := of_not_ne (fun hu => cl130 hu a1 p5)
    let p9 := fun hu => cl406 hu p8
    let p10 := fun hu => cl370 a0 hu
    let p11 := fun hu => cl432 hu p4
    let p12 := of_not_ne (fun hu => cl166 p10 hu p11)
    let p13 := fun hu => cl410 hu p12
    let p14 := of_not_ne (fun hu => cl126 p9 p13 hu)
    cl381 p7 p14
  have cl640 : col 31 ≠ 2 → col 23 = 2 → col 32 ≠ 1 → col 26 ≠ 2 → col 12 ≠ 1 → col 40 ≠ 1 → col 37 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl633 a1 a3 a4 a5 a0 hu a6)
    let p1 := fun hu => cl410 hu p0
    let p2 := of_not_ne (fun hu => cl126 hu p1 a0)
    let p3 := fun hu => cl406 p2 hu
    let p4 := fun hu => cl443 hu
    let p5 := fun hu => cl431 p0 hu
    let p6 := of_not_ne (fun hu => cl170 p4 p5 hu)
    let p7 := fun hu => cl414 hu p6
    cl130 p3 a2 p7
  have cl643 : col 8 ≠ 1 → col 23 = 2 → col 16 ≠ 1 → col 12 ≠ 1 → col 40 ≠ 1 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl424 a5 hu
    let p1 := fun hu => cl615 hu a6
    let p2 := fun hu => cl638 hu a3 p0 p1
    let p3 := of_not_ne (fun hu => cl34 a6 a0 hu)
    let p4 := fun hu => cl258 p3 hu
    let p5 := of_not_ne (fun hu => cl162 hu a4 p4)
    let p6 := fun hu => cl306 hu a1
    let p7 := of_not_ne (fun hu => cl490 p5 p6 a0 hu)
    let p8 := fun hu => cl178 p7 hu
    let p9 := of_not_ne (fun hu => cl6 p8 hu p1)
    let p10 := fun hu => cl213 hu p3
    let p11 := of_not_ne (fun hu => cl629 a1 hu a3 p2 p9 p10)
    let p12 := fun hu => cl335 p11 hu
    let p13 := fun hu => cl151 a5 hu
    let p14 := fun hu => cl563 p13 hu
    let p15 := of_not_ne (fun hu => cl174 hu p12 p14)
    let p16 := fun hu => cl292 hu p15
    let p17 := of_not_ne (fun hu => cl50 p16 a3 hu)
    let p18 := fun hu => cl285 p17 hu
    let p19 := of_not_ne (fun hu => cl66 hu a2 p18)
    let p20 := fun hu => cl191 p9 hu
    let p21 := fun hu => cl361 hu a5
    let p22 := of_not_ne (fun hu => cl14 hu p20 p10)
    let p23 := fun hu => cl214 p22 hu
    let p24 := fun hu => cl631 p10 hu a5 p1
    let p25 := of_not_ne (fun hu => cl62 p23 p24 hu)
    let p26 := fun hu => cl312 p25 hu
    let p27 := of_not_ne (fun hu => cl86 p21 hu p26)
    let p28 := fun hu => cl365 p27 hu
    let p29 := of_not_ne (fun hu => cl516 p20 p10 p28 hu p1)
    cl319 p19 p29
  have cl644 : col 3 ≠ 2 → col 3 ≠ 1 → col 23 = 2 → col 16 ≠ 1 → col 26 ≠ 2 → col 12 ≠ 1 → col 15 ≠ 1 → col 21 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl14 hu a1 a0)
    let p1 := fun hu => cl190 hu p0
    let p2 := of_not_ne (fun hu => cl6 p1 hu a8)
    let p3 := of_not_ne (fun hu => cl629 a2 hu a5 a4 p2 a0)
    let p4 := fun hu => cl335 p3 hu
    let p5 := fun hu => cl566 hu
    let p6 := of_not_ne (fun hu => cl174 hu p4 p5)
    let p7 := fun hu => cl292 hu p6
    let p8 := of_not_ne (fun hu => cl50 p7 a5 hu)
    let p9 := fun hu => cl214 p0 hu
    let p10 := of_not_ne (fun hu => cl62 p9 a6 hu)
    let p11 := fun hu => cl312 p10 hu
    let p12 := of_not_ne (fun hu => cl86 a7 hu p11)
    let p13 := fun hu => cl365 p12 hu
    let p14 := of_not_ne (fun hu => cl516 a1 a0 p13 hu a8)
    let p15 := fun hu => cl319 hu p14
    let p16 := of_not_ne (fun hu => cl66 p15 a3 hu)
    cl285 p8 p16
  have cl645 : col 23 = 2 → col 16 ≠ 1 → col 12 ≠ 1 → col 40 ≠ 1 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl643 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl200 hu p0
    let p2 := fun hu => cl637 hu a4 a5
    let p3 := fun hu => cl212 hu p0
    let p4 := fun hu => cl424 a4 hu
    let p5 := fun hu => cl615 hu a5
    let p6 := fun hu => cl638 hu a2 p4 p5
    let p7 := fun hu => cl361 hu a4
    let p8 := of_not_ne (fun hu => cl644 hu p3 a0 a1 p6 a2 p2 p7 p5)
    let p9 := fun hu => cl216 p8 hu
    let p10 := of_not_ne (fun hu => cl62 hu p2 p9)
    let p11 := fun hu => cl205 hu p10
    let p12 := of_not_ne (fun hu => cl10 p11 p1 hu)
    let p13 := fun hu => cl210 p12 hu
    let p14 := fun hu => cl462 hu p13 p1
    let p15 := of_not_ne (fun hu => cl640 hu a0 p14 p6 a2 a3 a4)
    let p16 := fun hu => cl408 p15 hu
    let p17 := fun hu => cl465 hu p1 p16
    let p18 := of_not_ne (fun hu => cl74 p17 hu p13)
    let p19 := fun hu => cl382 hu a4
    let p20 := fun hu => cl381 hu p15
    let p21 := of_not_ne (fun hu => cl102 p19 hu p20)
    cl338 p18 p21
  have cl646 : col 3 = 2 → col 39 ≠ 1 → col 18 ≠ 0 → col 8 = 1 → col 23 = 0 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl219 a0 hu
    let p1 := of_not_ne (fun hu => cl158 hu a1 p0)
    let p2 := of_not_ne (fun hu => cl639 a4 hu p1 a0 a3 a5)
    let p3 := of_not_ne (fun hu => cl458 p1 a5 hu a2 a3)
    let p4 := fun hu => cl339 hu p3
    let p5 := fun hu => cl200 hu a3
    cl462 p2 p4 p5
  have cl647 : col 12 ≠ 2 → col 16 ≠ 1 → col 12 ≠ 1 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl50 hu a2 a0)
    let p1 := fun hu => cl292 p0 hu
    let p2 := fun hu => cl570 hu a3 a0 a1
    let p3 := fun hu => cl566 hu
    cl174 p1 p2 p3
  have cl648 : col 8 = 1 → col 33 ≠ 0 → col 23 = 0 → col 37 = 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl212 hu a0
    let p1 := fun hu => cl151 a3 hu
    let p2 := fun hu => cl388 hu a3
    let p3 := fun hu => cl370 a2 hu
    let p4 := fun hu => cl443 hu
    let p5 := fun hu => cl295 hu a2
    let p6 := fun hu => cl182 hu a0
    let p7 := fun hu => cl635 hu p6 a4
    let p8 := of_not_ne (fun hu => cl54 p5 hu p7)
    let p9 := fun hu => cl299 p8 hu
    let p10 := of_not_ne (fun hu => cl170 p4 p9 hu)
    let p11 := fun hu => cl432 hu p10
    let p12 := of_not_ne (fun hu => cl166 p3 hu p11)
    let p13 := fun hu => cl410 hu p12
    let p14 := fun hu => cl200 hu a0
    let p15 := fun hu => cl414 hu p10
    let p16 := fun hu => cl464 hu p1 p2 p13 p14 p15
    let p17 := of_not_ne (fun hu => cl516 p0 hu p16 a1 a4)
    let p18 := fun hu => cl465 hu p14 p15
    cl646 p17 p16 p18 a0 a2 p1
  have cl649 : col 16 ≠ 1 → col 12 ≠ 1 → col 40 ≠ 1 → col 23 ≠ 1 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl645 hu a0 a1 a2 a4 a5
    let p1 := of_not_ne (fun hu => cl94 hu a3 p0)
    let p2 := fun hu => cl637 hu a4 a5
    let p3 := fun hu => cl424 a4 hu
    let p4 := of_not_ne (fun hu => cl647 hu a0 a1 p3)
    let p5 := fun hu => cl285 p4 hu
    let p6 := of_not_ne (fun hu => cl66 hu a0 p5)
    let p7 := fun hu => cl319 p6 hu
    let p8 := fun hu => cl615 hu a5
    let p9 := fun hu => cl648 hu p7 p1 a4 p8
    let p10 := of_not_ne (fun hu => cl34 a5 p9 hu)
    let p11 := fun hu => cl213 hu p10
    let p12 := fun hu => cl595 p2 a4 hu p11 a5
    let p13 := of_not_ne (fun hu => cl587 p1 p12 hu)
    let p14 := fun hu => cl185 hu p13
    let p15 := fun hu => cl183 hu p10
    let p16 := of_not_ne (fun hu => cl2 hu p14 p15)
    let p17 := fun hu => cl178 p16 hu
    let p18 := of_not_ne (fun hu => cl6 p17 hu p8)
    let p19 := fun hu => cl191 p18 hu
    let p20 := of_not_ne (fun hu => cl14 hu p19 p11)
    let p21 := fun hu => cl214 p20 hu
    let p22 := of_not_ne (fun hu => cl62 p21 p2 hu)
    let p23 := fun hu => cl361 hu a4
    let p24 := of_not_ne (fun hu => cl516 p19 p11 hu p7 p8)
    let p25 := fun hu => cl365 hu p24
    let p26 := of_not_ne (fun hu => cl86 p23 p25 hu)
    cl312 p22 p26
  have cl650 : col 3 = 0 → col 39 ≠ 2 → col 15 ≠ 1 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl217 a0 hu
    let p1 := of_not_ne (fun hu => cl158 p0 hu a1)
    let p2 := fun hu => cl365 hu p1
    let p3 := fun hu => cl214 a0 hu
    let p4 := of_not_ne (fun hu => cl62 p3 a2 hu)
    let p5 := fun hu => cl312 p4 hu
    cl86 a3 p2 p5
  have cl651 : col 3 ≠ 2 → col 23 = 0 → col 3 ≠ 0 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl14 a2 hu a0)
    let p1 := fun hu => cl191 hu p0
    let p2 := fun hu => cl615 hu a4
    let p3 := of_not_ne (fun hu => cl6 hu p1 p2)
    let p4 := fun hu => cl178 hu p3
    let p5 := fun hu => cl212 p0 hu
    let p6 := of_not_ne (fun hu => cl34 a4 p5 hu)
    let p7 := fun hu => cl183 hu p6
    let p8 := of_not_ne (fun hu => cl2 p4 hu p7)
    let p9 := fun hu => cl215 p0 hu
    let p10 := fun hu => cl595 p9 a3 hu a0 a4
    let p11 := of_not_ne (fun hu => cl587 a1 p10 hu)
    cl185 p8 p11
  have cl652 : col 23 = 0 → col 39 ≠ 2 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl152 a2 hu
    let p1 := fun hu => cl637 hu a2 a3
    let p2 := fun hu => cl361 hu a2
    let p3 := fun hu => cl650 hu a1 p1 p2
    let p4 := of_not_ne (fun hu => cl651 hu a0 p3 a2 a3)
    let p5 := fun hu => cl213 p4 hu
    let p6 := of_not_ne (fun hu => cl34 a3 hu p5)
    let p7 := fun hu => cl615 hu a3
    let p8 := of_not_ne (fun hu => cl648 p6 hu a0 a2 p7)
    let p9 := fun hu => cl415 p8 hu
    let p10 := of_not_ne (fun hu => cl158 p9 hu a1)
    let p11 := fun hu => cl365 hu p10
    let p12 := fun hu => cl151 a2 hu
    let p13 := fun hu => cl200 hu p6
    let p14 := fun hu => cl443 hu
    let p15 := of_not_ne (fun hu => cl519 a0 p4 p13 hu)
    let p16 := fun hu => cl299 p15 hu
    let p17 := of_not_ne (fun hu => cl170 p14 p16 hu)
    let p18 := fun hu => cl414 hu p17
    let p19 := of_not_ne (fun hu => cl463 p0 p11 p12 hu p13 p18)
    let p20 := fun hu => cl370 a0 hu
    let p21 := fun hu => cl432 hu p17
    let p22 := of_not_ne (fun hu => cl166 p20 hu p21)
    cl410 p19 p22
  have cl653 : col 3 = 2 → col 23 = 2 → col 12 ≠ 1 → col 40 ≠ 1 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl213 a0 hu
    let p1 := of_not_ne (fun hu => cl34 a5 hu p0)
    let p2 := fun hu => cl200 hu p1
    let p3 := fun hu => cl637 hu a4 a5
    let p4 := fun hu => cl216 a0 hu
    let p5 := of_not_ne (fun hu => cl62 hu p3 p4)
    let p6 := fun hu => cl205 hu p5
    let p7 := of_not_ne (fun hu => cl10 p6 p2 hu)
    let p8 := fun hu => cl210 p7 hu
    let p9 := fun hu => cl462 hu p8 p2
    let p10 := fun hu => cl424 a4 hu
    let p11 := fun hu => cl192 hu a0
    let p12 := fun hu => cl638 hu a2 p10 p11
    let p13 := of_not_ne (fun hu => cl640 hu a1 p9 p12 a2 a3 a4)
    let p14 := fun hu => cl408 p13 hu
    let p15 := fun hu => cl465 hu p2 p14
    let p16 := of_not_ne (fun hu => cl74 p15 hu p8)
    let p17 := fun hu => cl382 hu a4
    let p18 := fun hu => cl381 hu p13
    let p19 := of_not_ne (fun hu => cl102 p17 hu p18)
    cl338 p16 p19
  have cl654 : col 12 ≠ 1 → col 40 ≠ 1 → col 23 ≠ 1 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl388 hu a3
    let p1 := of_not_ne (fun hu => cl649 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => cl317 p1 hu
    let p3 := of_not_ne (fun hu => cl110 p0 p2 hu)
    let p4 := fun hu => cl393 p3 hu
    let p5 := fun hu => cl637 hu a3 a4
    let p6 := fun hu => cl361 hu a3
    let p7 := fun hu => cl650 hu p4 p5 p6
    let p8 := fun hu => cl652 hu p4 a3 a4
    let p9 := of_not_ne (fun hu => cl94 p8 a2 hu)
    let p10 := fun hu => cl653 hu p9 a0 a1 a3 a4
    let p11 := of_not_ne (fun hu => cl14 p7 hu p10)
    let p12 := fun hu => cl212 p11 hu
    let p13 := of_not_ne (fun hu => cl34 a4 p12 hu)
    let p14 := fun hu => cl306 hu p9
    let p15 := fun hu => cl191 hu p11
    let p16 := fun hu => cl615 hu a4
    let p17 := of_not_ne (fun hu => cl6 hu p15 p16)
    let p18 := fun hu => cl178 hu p17
    let p19 := fun hu => cl490 hu p14 p12 p18
    let p20 := fun hu => cl619 hu a1 p14
    cl491 p13 p19 p14 p20 p18
  have cl655 : col 1 = 1 → col 3 ≠ 2 → col 26 ≠ 1 → col 15 ≠ 1 → col 21 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl191 a0 hu
    let p1 := of_not_ne (fun hu => cl14 hu p0 a1)
    let p2 := fun hu => cl197 a0 hu
    let p3 := fun hu => cl505 hu a5 p2
    let p4 := of_not_ne (fun hu => cl106 hu a2 p3)
    let p5 := fun hu => cl385 p4 hu
    let p6 := fun hu => cl469 hu p5 a5 p0
    cl650 p1 p6 a3 a4
  have cl656 : col 14 ≠ 2 → col 8 = 2 → col 8 ≠ 1 → col 0 ≠ 0 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl490 hu a0 a2 a3
    cl491 a1 p0 a0 a4 a3
  have cl657 : col 3 ≠ 2 → col 12 = 1 → col 23 ≠ 1 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl290 a1 hu
    let p1 := fun hu => cl615 hu a4
    let p2 := fun hu => cl631 a0 hu a3 p1
    let p3 := fun hu => cl361 hu a3
    let p4 := fun hu => cl655 hu a0 p0 p2 p3 p1
    let p5 := of_not_ne (fun hu => cl6 hu p4 p1)
    let p6 := fun hu => cl190 p5 hu
    let p7 := of_not_ne (fun hu => cl14 p6 hu a0)
    let p8 := fun hu => cl212 p7 hu
    let p9 := fun hu => cl651 a0 hu p6 a3 a4
    let p10 := of_not_ne (fun hu => cl94 p9 a2 hu)
    let p11 := fun hu => cl306 hu p10
    let p12 := fun hu => cl178 hu p5
    let p13 := fun hu => cl490 hu p11 p8 p12
    let p14 := fun hu => cl287 a1 hu
    let p15 := fun hu => cl491 hu p13 p11 p14 p12
    cl34 a4 p8 p15
  have cl658 : col 32 ≠ 2 → col 39 = 0 → col 20 ≠ 1 → col 32 ≠ 1 → col 41 ≠ 2 → col 8 = 1 → col 37 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl130 hu a3 a0)
    let p1 := fun hu => cl406 hu p0
    let p2 := fun hu => cl151 a6 hu
    let p3 := fun hu => cl340 hu p0
    let p4 := of_not_ne (fun hu => cl458 a1 p2 hu p3 a5)
    let p5 := fun hu => cl381 p4 hu
    let p6 := of_not_ne (fun hu => cl126 p1 hu p5)
    let p7 := fun hu => cl620 hu a2 a4 p5 a6
    let p8 := of_not_ne (fun hu => cl166 p7 hu a4)
    cl410 p6 p8
  have cl659 : col 32 = 2 → col 20 ≠ 1 → col 41 ≠ 2 → col 37 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl408 hu a0
    let p1 := fun hu => cl620 hu a1 a2 p0 a3
    let p2 := of_not_ne (fun hu => cl166 p1 hu a2)
    let p3 := fun hu => cl443 hu
    let p4 := fun hu => cl414 a0 hu
    let p5 := of_not_ne (fun hu => cl170 p3 hu p4)
    cl431 p2 p5
  have cl660 : col 12 = 1 → col 23 ≠ 1 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl293 a0 hu
    let p1 := fun hu => cl151 a2 hu
    let p2 := fun hu => cl563 p1 hu
    let p3 := of_not_ne (fun hu => cl174 hu p0 p2)
    let p4 := fun hu => cl334 hu p3
    let p5 := of_not_ne (fun hu => cl657 hu a0 a1 a2 a3)
    let p6 := fun hu => cl219 p5 hu
    let p7 := fun hu => cl652 hu p6 a2 a3
    let p8 := of_not_ne (fun hu => cl94 p7 a1 hu)
    let p9 := fun hu => cl333 hu p8
    let p10 := of_not_ne (fun hu => cl70 p4 hu p9)
    let p11 := fun hu => cl326 p10 hu
    let p12 := fun hu => cl372 p8 hu
    let p13 := fun hu => cl152 a2 hu
    let p14 := fun hu => cl659 hu p11 p12 a2
    let p15 := fun hu => cl637 hu a2 a3
    let p16 := fun hu => cl216 p5 hu
    let p17 := of_not_ne (fun hu => cl62 hu p15 p16)
    let p18 := fun hu => cl205 hu p17
    let p19 := fun hu => cl213 p5 hu
    let p20 := of_not_ne (fun hu => cl34 a3 hu p19)
    let p21 := fun hu => cl200 hu p20
    let p22 := of_not_ne (fun hu => cl10 p18 p21 hu)
    let p23 := fun hu => cl210 p22 hu
    let p24 := fun hu => cl462 hu p23 p21
    let p25 := fun hu => cl658 p14 hu p11 p24 p12 p20 a2
    let p26 := of_not_ne (fun hu => cl158 p25 hu p6)
    let p27 := fun hu => cl365 hu p26
    let p28 := of_not_ne (fun hu => cl463 p13 p27 p1 hu p21 p14)
    let p29 := fun hu => cl129 p28 hu
    let p30 := fun hu => cl620 hu p11 p12 p29 a2
    let p31 := fun hu => cl410 p28 hu
    cl166 p30 p31 p12
  have cl661 : col 23 = 2 → col 41 ≠ 2 → col 2 ≠ 2 → col 40 = 1 → col 15 ≠ 1 → col 37 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl306 hu a0
    let p1 := of_not_ne (fun hu => cl492 a3 p0 hu)
    let p2 := fun hu => cl329 hu p1
    let p3 := fun hu => cl333 hu a0
    let p4 := of_not_ne (fun hu => cl70 hu p2 p3)
    let p5 := fun hu => cl325 p4 hu
    let p6 := fun hu => cl96 hu a0
    let p7 := fun hu => cl232 hu a5
    let p8 := fun hu => cl334 p4 hu
    let p9 := fun hu => cl543 p1 hu
    let p10 := of_not_ne (fun hu => cl174 p8 hu p9)
    let p11 := fun hu => cl236 hu p10
    let p12 := of_not_ne (fun hu => cl22 p7 p11 hu)
    let p13 := fun hu => cl231 p12 hu
    let p14 := of_not_ne (fun hu => cl613 hu p6 a1 p2 p13)
    let p15 := fun hu => cl356 p14 hu
    let p16 := fun hu => cl497 hu p5 p15 a1
    let p17 := fun hu => cl397 hu a5
    let p18 := of_not_ne (fun hu => cl114 p17 p15 hu)
    let p19 := fun hu => cl396 p18 hu
    let p20 := of_not_ne (fun hu => cl126 p16 hu p19)
    let p21 := fun hu => cl151 a5 hu
    let p22 := of_not_ne (fun hu => cl571 hu a2 p19 a5 p21 a4)
    cl407 p20 p22
  have cl662 : col 23 ≠ 1 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl388 hu a1
    let p1 := fun hu => cl637 hu a1 a2
    let p2 := fun hu => cl660 hu a0 a1 a2
    let p3 := of_not_ne (fun hu => cl654 p2 hu a0 a1 a2)
    let p4 := fun hu => cl257 hu p3
    let p5 := of_not_ne (fun hu => cl34 a2 p4 hu)
    let p6 := fun hu => cl213 hu p5
    let p7 := fun hu => cl595 p1 a1 hu p6 a2
    let p8 := fun hu => cl201 hu p5
    let p9 := fun hu => cl661 hu p7 p8 p3 p1 a1
    let p10 := of_not_ne (fun hu => cl94 hu a0 p9)
    let p11 := of_not_ne (fun hu => cl652 p10 hu a1 a2)
    let p12 := fun hu => cl393 hu p11
    let p13 := of_not_ne (fun hu => cl110 p0 hu p12)
    let p14 := fun hu => cl317 hu p13
    let p15 := fun hu => cl424 a1 hu
    let p16 := of_not_ne (fun hu => cl647 hu p14 p2 p15)
    let p17 := fun hu => cl615 hu a2
    let p18 := of_not_ne (fun hu => cl651 p6 p10 hu a1 a2)
    let p19 := fun hu => cl15 p18 hu
    let p20 := of_not_ne (fun hu => cl469 p11 hu p17 p19)
    let p21 := fun hu => cl319 hu p20
    let p22 := of_not_ne (fun hu => cl66 p21 p14 hu)
    cl285 p16 p22
  have cl663 : col 28 = 1 → col 41 ≠ 2 → col 41 ≠ 1 → col 17 ≠ 1 → col 23 ≠ 0 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl166 hu a2 a1)
    let p1 := fun hu => cl409 hu p0
    let p2 := of_not_ne (fun hu => cl574 a0 a2 p1 hu)
    let p3 := fun hu => cl231 hu p2
    let p4 := of_not_ne (fun hu => cl22 a5 hu p3)
    let p5 := fun hu => cl356 hu a0
    let p6 := fun hu => cl607 hu a4 p5 a1
    let p7 := of_not_ne (fun hu => cl70 hu a3 p6)
    let p8 := fun hu => cl334 p7 hu
    let p9 := fun hu => cl398 a0 hu
    let p10 := fun hu => cl563 p9 hu
    let p11 := of_not_ne (fun hu => cl174 p8 hu p10)
    cl236 p4 p11
  have cl664 : col 2 = 2 → col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl662 hu a1 a2)
    let p1 := fun hu => cl201 a0 hu
    let p2 := of_not_ne (fun hu => cl34 a2 hu p1)
    let p3 := fun hu => cl182 hu p2
    let p4 := fun hu => cl13 hu a0
    let p5 := fun hu => cl523 hu p1 p4
    let p6 := fun hu => cl424 a1 hu
    let p7 := fun hu => cl615 hu a2
    cl636 p0 p3 p5 p6 p7
  have cl665 : col 8 = 1 → col 23 = 1 → col 38 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl182 hu a0
    let p1 := fun hu => cl257 a0 hu
    cl636 a1 p0 p1 a2 a3
  have cl666 : col 37 = 0 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl662 hu a0 a1)
    let p1 := fun hu => cl371 p0 hu
    let p2 := fun hu => cl637 hu a0 a1
    let p3 := fun hu => cl424 a0 hu
    let p4 := fun hu => cl615 hu a1
    let p5 := fun hu => cl665 hu p0 p3 p4
    let p6 := of_not_ne (fun hu => cl34 a1 p5 hu)
    let p7 := fun hu => cl213 hu p6
    let p8 := fun hu => cl595 p2 a0 hu p7 a1
    let p9 := of_not_ne (fun hu => cl166 hu p1 p8)
    let p10 := fun hu => cl409 hu p9
    let p11 := fun hu => cl397 hu a0
    let p12 := fun hu => cl332 hu p0
    let p13 := fun hu => cl95 hu p0
    let p14 := fun hu => cl232 hu a0
    let p15 := fun hu => cl663 hu p8 p1 p12 p13 p14
    let p16 := of_not_ne (fun hu => cl114 p11 p15 hu)
    let p17 := fun hu => cl396 p16 hu
    let p18 := of_not_ne (fun hu => cl126 p10 hu p17)
    let p19 := fun hu => cl664 hu a0 a1
    let p20 := fun hu => cl151 a0 hu
    let p21 := of_not_ne (fun hu => cl571 hu p19 p17 a0 p20 p2)
    cl407 p18 p21
  have cl667 : col 37 = 2 → col 41 ≠ 2 → col 38 ≠ 0 → col 23 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl426 a0 hu
    let p1 := of_not_ne (fun hu => cl154 a2 hu p0)
    let p2 := fun hu => cl428 p1 hu
    let p3 := fun hu => cl363 hu a0
    let p4 := fun hu => cl559 p3 hu
    let p5 := of_not_ne (fun hu => cl174 hu p2 p4)
    let p6 := fun hu => cl334 hu p5
    let p7 := fun hu => cl332 hu a3
    let p8 := of_not_ne (fun hu => cl70 p6 p7 hu)
    let p9 := fun hu => cl95 hu a3
    let p10 := fun hu => cl235 hu p5
    let p11 := fun hu => cl234 hu a0
    let p12 := of_not_ne (fun hu => cl22 p10 hu p11)
    let p13 := fun hu => cl230 p12 hu
    cl607 p8 p9 p13 a1
  have cl668 : col 32 = 1 → col 15 ≠ 1 → col 38 ≠ 0 → col 8 = 2 → col 23 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl666 hu a5
    let p1 := fun hu => cl443 hu
    let p2 := fun hu => cl413 a0 hu
    let p3 := of_not_ne (fun hu => cl170 p1 p2 hu)
    let p4 := fun hu => cl432 hu p3
    let p5 := fun hu => cl667 hu p4 a2 a4
    let p6 := of_not_ne (fun hu => cl150 p0 hu p5)
    let p7 := fun hu => cl362 hu p6
    let p8 := fun hu => cl371 a4 hu
    let p9 := of_not_ne (fun hu => cl166 hu p8 p4)
    let p10 := fun hu => cl409 hu p9
    let p11 := fun hu => cl383 hu p6
    let p12 := fun hu => cl133 a0 hu
    let p13 := fun hu => cl500 hu p10 p11 p12
    let p14 := fun hu => cl201 hu a3
    let p15 := fun hu => cl422 hu p6
    let p16 := fun hu => cl498 hu p13 p14 p15
    let p17 := of_not_ne (fun hu => cl62 p16 a1 hu)
    let p18 := fun hu => cl312 p17 hu
    let p19 := of_not_ne (fun hu => cl86 hu p7 p18)
    let p20 := fun hu => cl364 p19 hu
    let p21 := fun hu => cl389 hu p6
    let p22 := fun hu => cl213 hu a3
    let p23 := fun hu => cl37 hu a3
    let p24 := fun hu => cl296 hu a4
    let p25 := fun hu => cl300 hu p3
    let p26 := of_not_ne (fun hu => cl54 hu p24 p25)
    let p27 := fun hu => cl184 hu p26
    let p28 := fun hu => cl482 hu p22 p23 p27
    let p29 := fun hu => cl615 hu a5
    let p30 := of_not_ne (fun hu => cl6 hu p28 p29)
    let p31 := fun hu => cl190 p30 hu
    let p32 := of_not_ne (fun hu => cl14 p31 hu p22)
    let p33 := fun hu => cl218 p32 hu
    let p34 := of_not_ne (fun hu => cl158 p20 p33 hu)
    let p35 := fun hu => cl417 hu p34
    let p36 := fun hu => cl604 hu p20 p21 p35
    let p37 := fun hu => cl425 p6 hu
    let p38 := of_not_ne (fun hu => cl154 a2 p37 hu)
    let p39 := fun hu => cl324 hu p38
    let p40 := of_not_ne (fun hu => cl66 p36 hu p39)
    let p41 := fun hu => cl196 p30 hu
    let p42 := of_not_ne (fun hu => cl134 p41 hu p35)
    cl320 p40 p42
  have cl669 : col 1 = 0 → col 16 ≠ 2 → col 39 ≠ 0 → col 27 ≠ 1 → col 21 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl190 a0 hu
    let p1 := fun hu => cl510 hu a4 a5 p0
    let p2 := of_not_ne (fun hu => cl158 a2 p1 hu)
    let p3 := fun hu => cl417 hu p2
    let p4 := fun hu => cl604 hu a2 a3 p3
    let p5 := of_not_ne (fun hu => cl66 p4 hu a1)
    let p6 := fun hu => cl196 a0 hu
    let p7 := of_not_ne (fun hu => cl134 p6 hu p3)
    cl320 p5 p7
  have cl670 : col 1 = 1 → col 8 = 2 → col 13 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl213 hu a1
    let p1 := fun hu => cl37 hu a1
    let p2 := of_not_ne (fun hu => cl482 a0 p0 p1 hu)
    let p3 := fun hu => cl179 hu a0
    let p4 := fun hu => cl635 hu p3 a3
    let p5 := of_not_ne (fun hu => cl54 hu a2 p4)
    cl184 p2 p5
  have cl671 : col 37 = 1 → col 21 ≠ 2 → col 32 ≠ 1 → col 15 ≠ 1 → col 38 ≠ 0 → col 1 = 0 → col 3 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl362 hu a0
    let p1 := fun hu => cl151 hu a0
    let p2 := fun hu => cl600 hu p0 p1 a2 a6 a7
    let p3 := fun hu => cl389 hu a0
    let p4 := of_not_ne (fun hu => cl669 a5 hu p2 p3 a1 a3)
    let p5 := fun hu => cl425 a0 hu
    let p6 := of_not_ne (fun hu => cl154 a4 p5 hu)
    cl324 p4 p6
  have cl672 : col 37 = 2 → col 38 ≠ 0 → col 3 ≠ 2 → col 23 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl426 a0 hu
    let p1 := of_not_ne (fun hu => cl154 a1 hu p0)
    let p2 := fun hu => cl428 p1 hu
    let p3 := fun hu => cl363 hu a0
    let p4 := fun hu => cl559 p3 hu
    let p5 := of_not_ne (fun hu => cl174 hu p2 p4)
    let p6 := fun hu => cl235 hu p5
    let p7 := fun hu => cl234 hu a0
    let p8 := of_not_ne (fun hu => cl22 p6 hu p7)
    let p9 := of_not_ne (fun hu => cl667 a0 hu a1 a3)
    let p10 := fun hu => cl360 hu p9
    let p11 := of_not_ne (fun hu => cl592 p9 hu a0 p10 a2 a4)
    let p12 := fun hu => cl355 hu p11
    let p13 := of_not_ne (fun hu => cl82 p12 hu p10)
    cl230 p8 p13
  have cl673 : col 38 ≠ 0 → col 8 = 2 → col 23 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl666 hu a3
    let p1 := fun hu => cl213 hu a1
    let p2 := fun hu => cl672 hu a0 p1 a2 a3
    let p3 := of_not_ne (fun hu => cl150 p0 hu p2)
    let p4 := fun hu => cl296 hu a2
    let p5 := fun hu => cl615 hu a3
    let p6 := fun hu => cl670 hu a1 p4 p5
    let p7 := of_not_ne (fun hu => cl6 hu p6 p5)
    let p8 := fun hu => cl190 p7 hu
    let p9 := of_not_ne (fun hu => cl14 p8 hu p1)
    let p10 := fun hu => cl215 p9 hu
    let p11 := fun hu => cl668 hu p10 a0 a1 a2 a3
    let p12 := of_not_ne (fun hu => cl671 p3 hu p11 p10 a0 p7 p1 a3)
    let p13 := fun hu => cl201 hu a1
    cl598 p12 p13 p10 p0 p11
  have cl674 : col 16 = 2 → col 12 ≠ 1 → col 33 ≠ 0 → col 0 ≠ 0 → col 8 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl37 hu a4
    let p1 := fun hu => cl69 hu a0
    let p2 := fun hu => cl285 hu a0
    let p3 := of_not_ne (fun hu => cl50 hu a1 p2)
    let p4 := fun hu => cl289 p3 hu
    let p5 := fun hu => cl479 hu p1 a2 p4 p2
    let p6 := of_not_ne (fun hu => cl656 hu a4 p0 a3 p5)
    let p7 := fun hu => cl286 p3 hu
    let p8 := of_not_ne (fun hu => cl90 p7 p5 hu)
    cl303 p6 p8
  have cl675 : col 37 = 1 → col 39 = 0 → col 15 ≠ 1 → col 3 ≠ 2 → col 2 ≠ 2 → col 41 ≠ 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl364 hu a1
    let p1 := fun hu => cl362 hu a0
    let p2 := of_not_ne (fun hu => cl86 p0 p1 hu)
    let p3 := fun hu => cl312 hu p2
    let p4 := of_not_ne (fun hu => cl62 hu a2 p3)
    let p5 := fun hu => cl422 hu a0
    let p6 := of_not_ne (fun hu => cl498 p4 hu a4 p5)
    let p7 := fun hu => cl383 hu a0
    let p8 := fun hu => cl151 hu a0
    let p9 := of_not_ne (fun hu => cl600 a1 p1 p8 hu a3 a6)
    let p10 := fun hu => cl133 p9 hu
    let p11 := of_not_ne (fun hu => cl500 p6 hu p7 p10)
    let p12 := fun hu => cl443 hu
    let p13 := fun hu => cl413 p9 hu
    let p14 := of_not_ne (fun hu => cl170 p12 p13 hu)
    let p15 := fun hu => cl432 hu p14
    let p16 := of_not_ne (fun hu => cl166 hu a5 p15)
    cl409 p11 p16
  have cl676 : col 8 = 2 → col 23 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl666 hu a2
    let p1 := of_not_ne (fun hu => cl673 hu a0 a1 a2)
    let p2 := fun hu => cl322 hu p1
    let p3 := fun hu => cl427 p1 hu
    let p4 := fun hu => cl566 hu
    let p5 := of_not_ne (fun hu => cl174 p3 hu p4)
    let p6 := fun hu => cl293 hu p5
    let p7 := fun hu => cl296 hu a1
    let p8 := fun hu => cl615 hu a2
    let p9 := fun hu => cl670 hu a0 p7 p8
    let p10 := of_not_ne (fun hu => cl6 hu p9 p8)
    let p11 := fun hu => cl196 p10 hu
    let p12 := fun hu => cl178 hu p10
    let p13 := fun hu => cl674 hu p6 p11 p12 a0
    let p14 := of_not_ne (fun hu => cl66 p2 hu p13)
    let p15 := fun hu => cl317 p14 hu
    let p16 := fun hu => cl320 p14 hu
    let p17 := of_not_ne (fun hu => cl134 p11 p16 hu)
    let p18 := fun hu => cl417 p17 hu
    let p19 := fun hu => cl190 p10 hu
    let p20 := fun hu => cl213 hu a0
    let p21 := of_not_ne (fun hu => cl14 p19 hu p20)
    let p22 := fun hu => cl215 p21 hu
    let p23 := fun hu => cl540 hu p15 p18 p19 p22
    let p24 := of_not_ne (fun hu => cl150 p0 hu p23)
    let p25 := fun hu => cl218 p21 hu
    let p26 := of_not_ne (fun hu => cl158 hu p25 p18)
    let p27 := fun hu => cl201 hu a0
    let p28 := fun hu => cl371 a1 hu
    cl675 p24 p26 p22 p20 p27 p28 a2
  have cl677 : col 23 = 1 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl666 hu a1
    let p1 := fun hu => cl676 hu a0 a1
    let p2 := of_not_ne (fun hu => cl34 a1 hu p1)
    let p3 := fun hu => cl182 hu p2
    let p4 := fun hu => cl615 hu a1
    let p5 := fun hu => cl635 hu p3 p4
    let p6 := fun hu => cl257 p2 hu
    let p7 := of_not_ne (fun hu => cl636 a0 p3 p6 hu p4)
    let p8 := fun hu => cl427 p7 hu
    let p9 := fun hu => cl566 hu
    let p10 := of_not_ne (fun hu => cl174 p8 hu p9)
    let p11 := fun hu => cl293 hu p10
    let p12 := of_not_ne (fun hu => cl632 a0 p5 hu p11 p3 p6)
    let p13 := of_not_ne (fun hu => cl505 p12 p4 hu)
    let p14 := fun hu => cl135 hu p13
    let p15 := fun hu => cl212 hu p2
    let p16 := fun hu => cl469 hu p14 p4 p15
    let p17 := fun hu => cl320 hu p13
    let p18 := fun hu => cl156 p7 hu
    let p19 := fun hu => cl473 hu p16 p17 p14 p18
    let p20 := of_not_ne (fun hu => cl150 p0 p19 hu)
    let p21 := fun hu => cl416 p13 hu
    let p22 := of_not_ne (fun hu => cl516 p15 hu p21 p14 p4)
    let p23 := fun hu => cl216 p22 hu
    let p24 := of_not_ne (fun hu => cl158 hu p21 p16)
    let p25 := fun hu => cl364 hu p24
    let p26 := fun hu => cl200 hu p2
    let p27 := of_not_ne (fun hu => cl457 p20 p23 p25 hu p26)
    let p28 := fun hu => cl337 p27 hu
    let p29 := fun hu => cl384 hu p20
    let p30 := of_not_ne (fun hu => cl102 p28 hu p29)
    let p31 := fun hu => cl380 p30 hu
    let p32 := of_not_ne (fun hu => cl465 p27 p26 hu)
    let p33 := fun hu => cl408 hu p32
    let p34 := of_not_ne (fun hu => cl126 hu p31 p33)
    let p35 := fun hu => cl409 p34 hu
    let p36 := fun hu => cl371 a0 hu
    let p37 := fun hu => cl332 hu a0
    let p38 := fun hu => cl305 hu a0
    let p39 := fun hu => cl296 hu a0
    let p40 := of_not_ne (fun hu => cl54 hu p39 p5)
    let p41 := fun hu => cl184 hu p40
    let p42 := of_not_ne (fun hu => cl2 p41 p3 hu)
    let p43 := fun hu => cl189 p42 hu
    let p44 := of_not_ne (fun hu => cl58 hu p38 p43)
    let p45 := fun hu => cl301 p44 hu
    let p46 := fun hu => cl619 hu p6 p43
    let p47 := of_not_ne (fun hu => cl90 p45 p46 hu)
    let p48 := fun hu => cl330 hu p47
    let p49 := of_not_ne (fun hu => cl70 hu p37 p48)
    let p50 := fun hu => cl325 p49 hu
    let p51 := fun hu => cl234 hu p20
    let p52 := of_not_ne (fun hu => cl556 hu p33 p28 p50 p19 p51)
    let p53 := fun hu => cl356 hu p52
    let p54 := of_not_ne (fun hu => cl82 p50 p53 hu)
    let p55 := fun hu => cl360 p54 hu
    cl166 p35 p36 p55
  have cl678 : col 16 ≠ 1 → col 33 ≠ 0 → col 16 ≠ 0 → col 41 ≠ 1 → col 39 ≠ 2 → col 37 ≠ 1 → col 8 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl666 hu a7
    let p1 := of_not_ne (fun hu => cl150 p0 a5 hu)
    let p2 := of_not_ne (fun hu => cl470 p1 a5 a4 a0 a1 hu a6)
    let p3 := fun hu => cl337 p2 hu
    let p4 := fun hu => cl384 hu p1
    let p5 := of_not_ne (fun hu => cl102 p3 hu p4)
    let p6 := fun hu => cl380 p5 hu
    let p7 := fun hu => cl200 hu a6
    let p8 := of_not_ne (fun hu => cl465 p2 p7 hu)
    let p9 := fun hu => cl408 hu p8
    let p10 := of_not_ne (fun hu => cl126 hu p6 p9)
    let p11 := fun hu => cl76 p2 hu
    let p12 := fun hu => cl462 hu p11 p7
    let p13 := of_not_ne (fun hu => cl66 a2 a0 hu)
    let p14 := fun hu => cl321 p13 hu
    let p15 := of_not_ne (fun hu => cl134 a1 hu p14)
    let p16 := fun hu => cl416 p15 hu
    let p17 := of_not_ne (fun hu => cl158 hu p16 a4)
    let p18 := fun hu => cl212 hu a6
    let p19 := fun hu => cl615 hu a7
    let p20 := of_not_ne (fun hu => cl516 p18 hu p16 a1 p19)
    let p21 := fun hu => cl639 hu p12 p17 p20 a6 a5
    let p22 := fun hu => cl677 hu a7
    let p23 := of_not_ne (fun hu => cl94 p21 p22 hu)
    let p24 := fun hu => cl372 p23 hu
    let p25 := of_not_ne (fun hu => cl166 hu a3 p24)
    cl409 p10 p25
  have cl679 : col 41 = 2 → col 13 ≠ 2 → col 23 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl372 hu a0
    let p1 := of_not_ne (fun hu => cl94 hu a2 p0)
    let p2 := fun hu => cl295 hu p1
    let p3 := fun hu => cl443 hu
    let p4 := fun hu => cl432 a0 hu
    let p5 := of_not_ne (fun hu => cl170 p3 hu p4)
    let p6 := fun hu => cl299 hu p5
    cl54 p2 p6 a1
  have cl680 : col 33 = 1 → col 16 ≠ 0 → col 41 ≠ 1 → col 39 ≠ 2 → col 37 ≠ 1 → col 8 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl320 hu a0
    let p1 := fun hu => cl135 hu a0
    cl678 p0 p1 a1 a2 a3 a4 a5 a6
  have cl681 : col 43 = 1 → col 41 ≠ 1 → col 39 ≠ 2 → col 37 ≠ 1 → col 8 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl293 hu a0
    let p1 := fun hu => cl335 hu a0
    let p2 := fun hu => cl182 hu a4
    let p3 := fun hu => cl615 hu a5
    let p4 := fun hu => cl635 hu p2 p3
    let p5 := fun hu => cl677 hu a5
    let p6 := fun hu => cl679 hu p4 p5
    let p7 := of_not_ne (fun hu => cl166 hu a1 p6)
    let p8 := fun hu => cl370 hu p7
    let p9 := of_not_ne (fun hu => cl94 p8 p5 hu)
    let p10 := fun hu => cl333 hu p9
    let p11 := of_not_ne (fun hu => cl70 hu p1 p10)
    let p12 := fun hu => cl328 p11 hu
    let p13 := fun hu => cl257 a4 hu
    let p14 := fun hu => cl306 hu p9
    let p15 := fun hu => cl619 hu p13 p14
    let p16 := of_not_ne (fun hu => cl90 p12 p15 hu)
    let p17 := fun hu => cl288 hu p16
    let p18 := of_not_ne (fun hu => cl50 hu p0 p17)
    let p19 := fun hu => cl460 hu p15 p17
    let p20 := fun hu => cl428 hu a0
    let p21 := fun hu => cl666 hu a5
    let p22 := of_not_ne (fun hu => cl150 p21 a3 hu)
    let p23 := fun hu => cl426 p22 hu
    let p24 := of_not_ne (fun hu => cl154 hu p20 p23)
    let p25 := fun hu => cl322 hu p24
    let p26 := fun hu => cl680 hu p25 a1 a2 a3 a4 a5
    let p27 := fun hu => cl505 hu p3 p26
    let p28 := of_not_ne (fun hu => cl106 hu p19 p27)
    cl289 p18 p28
  have cl682 : col 16 ≠ 0 → col 26 ≠ 2 → col 41 ≠ 1 → col 39 ≠ 2 → col 37 ≠ 1 → col 8 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl681 hu a2 a3 a4 a5 a6
    let p1 := fun hu => cl563 a4 hu
    let p2 := of_not_ne (fun hu => cl174 hu p0 p1)
    let p3 := fun hu => cl427 hu p2
    let p4 := fun hu => cl666 hu a6
    let p5 := of_not_ne (fun hu => cl150 p4 a4 hu)
    let p6 := fun hu => cl426 p5 hu
    let p7 := of_not_ne (fun hu => cl154 p3 hu p6)
    let p8 := fun hu => cl323 hu p7
    let p9 := of_not_ne (fun hu => cl678 p8 hu a0 a2 a3 a4 a5 a6)
    let p10 := fun hu => cl385 hu p9
    let p11 := fun hu => cl257 a5 hu
    let p12 := fun hu => cl182 hu a5
    let p13 := fun hu => cl615 hu a6
    let p14 := fun hu => cl635 hu p12 p13
    let p15 := fun hu => cl677 hu a6
    let p16 := fun hu => cl679 hu p14 p15
    let p17 := of_not_ne (fun hu => cl166 hu a2 p16)
    let p18 := fun hu => cl370 hu p17
    let p19 := of_not_ne (fun hu => cl94 p18 p15 hu)
    let p20 := fun hu => cl306 hu p19
    let p21 := fun hu => cl619 hu p11 p20
    let p22 := of_not_ne (fun hu => cl66 a0 p8 hu)
    let p23 := fun hu => cl285 hu p22
    let p24 := fun hu => cl460 hu p21 p23
    cl106 p10 p24 a1
  have cl683 : col 18 = 0 → col 31 ≠ 0 → col 25 ≠ 2 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl337 a0 hu
    let p1 := of_not_ne (fun hu => cl102 p0 hu a2)
    let p2 := fun hu => cl380 p1 hu
    let p3 := of_not_ne (fun hu => cl465 a0 a3 hu)
    let p4 := fun hu => cl408 hu p3
    cl126 a1 p2 p4
  have cl684 : col 41 ≠ 1 → col 39 ≠ 2 → col 37 ≠ 1 → col 8 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl666 hu a4
    let p1 := of_not_ne (fun hu => cl150 p0 a2 hu)
    let p2 := fun hu => cl681 hu a0 a1 a2 a3 a4
    let p3 := fun hu => cl563 a2 hu
    let p4 := of_not_ne (fun hu => cl174 hu p2 p3)
    let p5 := fun hu => cl427 hu p4
    let p6 := fun hu => cl426 p1 hu
    let p7 := of_not_ne (fun hu => cl154 p5 hu p6)
    let p8 := fun hu => cl323 hu p7
    let p9 := fun hu => cl182 hu a3
    let p10 := fun hu => cl615 hu a4
    let p11 := fun hu => cl635 hu p9 p10
    let p12 := fun hu => cl677 hu a4
    let p13 := fun hu => cl679 hu p11 p12
    let p14 := of_not_ne (fun hu => cl166 hu a0 p13)
    let p15 := fun hu => cl409 hu p14
    let p16 := fun hu => cl384 hu p1
    let p17 := fun hu => cl200 hu a3
    let p18 := fun hu => cl683 hu p15 p16 p17
    let p19 := of_not_ne (fun hu => cl470 p1 a2 a1 p8 hu p18 a3)
    let p20 := fun hu => cl319 hu p19
    let p21 := fun hu => cl135 p19 hu
    let p22 := fun hu => cl505 hu p10 p21
    cl682 p20 p22 a0 a1 a2 a3 a4
  have cl685 : col 12 ≠ 2 → col 26 = 1 → col 20 ≠ 1 → col 5 ≠ 2 → col 40 ≠ 1 → col 23 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl290 hu a1
    let p1 := of_not_ne (fun hu => cl50 hu p0 a0)
    let p2 := fun hu => cl292 p1 hu
    let p3 := of_not_ne (fun hu => cl460 a1 hu a0)
    let p4 := fun hu => cl543 p3 hu
    let p5 := of_not_ne (fun hu => cl174 p2 hu p4)
    let p6 := fun hu => cl236 hu p5
    let p7 := of_not_ne (fun hu => cl22 hu p6 a3)
    let p8 := fun hu => cl229 p7 hu
    let p9 := of_not_ne (fun hu => cl468 a1 hu a4 a0)
    let p10 := fun hu => cl306 p9 hu
    let p11 := of_not_ne (fun hu => cl94 hu a5 p10)
    let p12 := fun hu => cl331 hu p11
    let p13 := fun hu => cl329 hu p3
    let p14 := of_not_ne (fun hu => cl70 p12 p13 hu)
    let p15 := fun hu => cl327 p14 hu
    cl82 p8 a2 p15
  have cl686 : col 26 = 1 → col 16 ≠ 0 → col 20 ≠ 1 → col 37 = 2 → col 40 ≠ 1 → col 23 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl234 hu a3
    let p1 := of_not_ne (fun hu => cl685 hu a0 a2 p0 a4 a5)
    let p2 := fun hu => cl285 p1 hu
    let p3 := of_not_ne (fun hu => cl66 a1 hu p2)
    let p4 := fun hu => cl323 p3 hu
    let p5 := fun hu => cl426 a3 hu
    let p6 := of_not_ne (fun hu => cl154 hu p4 p5)
    let p7 := fun hu => cl427 p6 hu
    let p8 := fun hu => cl363 hu a3
    let p9 := fun hu => cl559 p8 hu
    let p10 := of_not_ne (fun hu => cl174 p7 hu p9)
    let p11 := fun hu => cl335 hu p10
    let p12 := fun hu => cl236 hu p10
    let p13 := of_not_ne (fun hu => cl22 hu p12 p0)
    let p14 := fun hu => cl229 p13 hu
    let p15 := of_not_ne (fun hu => cl82 p14 a2 hu)
    let p16 := fun hu => cl327 hu p15
    let p17 := of_not_ne (fun hu => cl70 hu p11 p16)
    let p18 := fun hu => cl328 p17 hu
    let p19 := fun hu => cl288 p1 hu
    let p20 := of_not_ne (fun hu => cl90 p18 hu p19)
    let p21 := fun hu => cl331 p17 hu
    let p22 := of_not_ne (fun hu => cl94 p21 a5 hu)
    let p23 := fun hu => cl306 hu p22
    cl619 p20 a4 p23
  have cl687 : col 39 ≠ 2 → col 37 ≠ 1 → col 8 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl666 hu a3
    let p1 := of_not_ne (fun hu => cl150 p0 a1 hu)
    let p2 := fun hu => cl384 hu p1
    let p3 := fun hu => cl200 hu a2
    let p4 := fun hu => cl443 hu
    let p5 := of_not_ne (fun hu => cl684 hu a0 a1 a2 a3)
    let p6 := fun hu => cl431 p5 hu
    let p7 := of_not_ne (fun hu => cl170 p4 p6 hu)
    let p8 := fun hu => cl414 hu p7
    let p9 := fun hu => cl465 hu p3 p8
    let p10 := fun hu => cl458 hu a1 p2 p9 a2
    let p11 := of_not_ne (fun hu => cl158 p10 hu a0)
    let p12 := fun hu => cl410 hu p5
    let p13 := of_not_ne (fun hu => cl464 p11 a1 hu p12 p3 p8)
    let p14 := fun hu => cl316 hu p13
    let p15 := fun hu => cl359 hu p5
    let p16 := fun hu => cl257 a2 hu
    let p17 := fun hu => cl677 hu a3
    let p18 := fun hu => cl686 hu p14 p15 p1 p16 p17
    let p19 := fun hu => cl615 hu a3
    let p20 := fun hu => cl416 hu p11
    let p21 := fun hu => cl505 hu p19 p20
    let p22 := of_not_ne (fun hu => cl106 hu p18 p21)
    let p23 := fun hu => cl385 p22 hu
    let p24 := of_not_ne (fun hu => cl470 p1 a1 a0 hu p23 p9 a2)
    let p25 := fun hu => cl323 p24 hu
    let p26 := fun hu => cl426 p1 hu
    let p27 := of_not_ne (fun hu => cl154 hu p25 p26)
    let p28 := fun hu => cl427 p27 hu
    let p29 := fun hu => cl563 a1 hu
    let p30 := of_not_ne (fun hu => cl174 p28 hu p29)
    let p31 := fun hu => cl335 hu p30
    let p32 := fun hu => cl236 hu p30
    let p33 := fun hu => cl234 hu p1
    let p34 := of_not_ne (fun hu => cl22 hu p32 p33)
    let p35 := fun hu => cl229 p34 hu
    let p36 := of_not_ne (fun hu => cl82 p35 p15 hu)
    let p37 := fun hu => cl327 hu p36
    let p38 := of_not_ne (fun hu => cl70 hu p31 p37)
    let p39 := fun hu => cl328 p38 hu
    let p40 := fun hu => cl289 hu p22
    let p41 := fun hu => cl284 hu p24
    let p42 := of_not_ne (fun hu => cl50 p40 p41 hu)
    let p43 := fun hu => cl288 p42 hu
    let p44 := of_not_ne (fun hu => cl90 p39 hu p43)
    let p45 := fun hu => cl331 p38 hu
    let p46 := of_not_ne (fun hu => cl94 p45 p17 hu)
    let p47 := fun hu => cl306 hu p46
    cl619 p44 p16 p47
  have cl688 : col 37 ≠ 1 → col 8 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl677 hu a2
    let p1 := of_not_ne (fun hu => cl687 hu a0 a1 a2)
    let p2 := fun hu => cl615 hu a2
    let p3 := fun hu => cl212 hu a1
    let p4 := of_not_ne (fun hu => cl469 p1 hu p2 p3)
    let p5 := fun hu => cl385 hu p4
    let p6 := fun hu => cl135 p4 hu
    let p7 := fun hu => cl505 hu p2 p6
    let p8 := of_not_ne (fun hu => cl106 p5 hu p7)
    let p9 := fun hu => cl319 hu p4
    let p10 := fun hu => cl666 hu a2
    let p11 := of_not_ne (fun hu => cl150 p10 a0 hu)
    let p12 := fun hu => cl257 a1 hu
    let p13 := of_not_ne (fun hu => cl686 p8 p9 hu p11 p12 p0)
    let p14 := fun hu => cl326 hu p13
    let p15 := fun hu => cl290 hu p8
    let p16 := fun hu => cl219 hu p1
    let p17 := of_not_ne (fun hu => cl14 hu p3 p16)
    let p18 := fun hu => cl190 hu p17
    let p19 := of_not_ne (fun hu => cl6 p18 hu p2)
    let p20 := fun hu => cl629 hu p14 p15 p7 p19 p16
    let p21 := of_not_ne (fun hu => cl94 hu p0 p20)
    let p22 := fun hu => cl359 p13 hu
    let p23 := fun hu => cl182 hu a1
    let p24 := fun hu => cl635 hu p23 p2
    let p25 := fun hu => cl679 hu p24 p0
    let p26 := of_not_ne (fun hu => cl166 hu p22 p25)
    cl370 p21 p26
  have cl689 : col 17 = 1 → col 20 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl335 a0 hu
    let p1 := fun hu => cl566 hu
    let p2 := of_not_ne (fun hu => cl174 hu p0 p1)
    let p3 := fun hu => cl235 hu p2
    let p4 := fun hu => cl326 a0 hu
    let p5 := of_not_ne (fun hu => cl82 a1 p4 hu)
    let p6 := fun hu => cl231 hu p5
    cl22 p3 a2 p6
  have cl690 : col 41 = 0 → col 8 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl688 hu a1 a2)
    let p1 := fun hu => cl358 hu a0
    let p2 := fun hu => cl233 hu p0
    let p3 := fun hu => cl689 hu p1 p2
    let p4 := fun hu => cl370 hu a0
    let p5 := fun hu => cl677 hu a2
    let p6 := of_not_ne (fun hu => cl94 p4 p5 hu)
    let p7 := fun hu => cl333 hu p6
    let p8 := of_not_ne (fun hu => cl70 hu p3 p7)
    let p9 := fun hu => cl334 p8 hu
    let p10 := fun hu => cl566 hu
    let p11 := of_not_ne (fun hu => cl174 p9 hu p10)
    let p12 := fun hu => cl293 hu p11
    let p13 := fun hu => cl328 p8 hu
    let p14 := fun hu => cl257 a1 hu
    let p15 := fun hu => cl306 hu p6
    let p16 := fun hu => cl619 hu p14 p15
    let p17 := of_not_ne (fun hu => cl90 p13 p16 hu)
    let p18 := fun hu => cl288 hu p17
    let p19 := of_not_ne (fun hu => cl50 hu p12 p18)
    let p20 := fun hu => cl289 p19 hu
    let p21 := fun hu => cl460 hu p16 p18
    let p22 := of_not_ne (fun hu => cl106 p20 p21 hu)
    let p23 := fun hu => cl615 hu a2
    let p24 := of_not_ne (fun hu => cl505 p22 p23 hu)
    let p25 := fun hu => cl135 hu p24
    let p26 := fun hu => cl212 hu a1
    let p27 := fun hu => cl469 hu p25 p23 p26
    let p28 := fun hu => cl320 hu p24
    let p29 := of_not_ne (fun hu => cl638 p22 p12 hu p23)
    let p30 := fun hu => cl156 p29 hu
    cl473 p0 p27 p28 p25 p30
  have cl691 : col 26 = 2 → col 12 ≠ 1 → col 37 = 1 → col 3 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl505 a0 a4 hu)
    let p1 := fun hu => cl135 hu p0
    let p2 := fun hu => cl469 hu p1 a4 a3
    let p3 := fun hu => cl320 hu p0
    let p4 := of_not_ne (fun hu => cl638 a0 a1 hu a4)
    let p5 := fun hu => cl156 p4 hu
    cl473 a2 p2 p3 p1 p5
  have cl692 : col 17 = 0 → col 22 ≠ 2 → col 40 ≠ 1 → col 23 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl328 a0 hu
    let p1 := of_not_ne (fun hu => cl90 p0 hu a1)
    let p2 := fun hu => cl331 a0 hu
    let p3 := of_not_ne (fun hu => cl94 p2 a3 hu)
    let p4 := fun hu => cl306 hu p3
    cl619 p1 a2 p4
  have cl693 : col 31 = 0 → col 32 ≠ 2 → col 25 ≠ 1 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl406 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a1)
    let p2 := fun hu => cl379 hu a0
    let p3 := of_not_ne (fun hu => cl102 p2 a2 hu)
    let p4 := fun hu => cl339 hu p3
    cl462 p1 p4 a3
  have cl694 : col 12 ≠ 1 → col 22 = 2 → col 37 = 1 → col 3 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl288 hu a1
    let p1 := of_not_ne (fun hu => cl50 hu a0 p0)
    let p2 := fun hu => cl93 hu a1
    let p3 := fun hu => cl460 hu p2 p0
    let p4 := fun hu => cl691 hu a0 a2 a3 a4
    let p5 := of_not_ne (fun hu => cl106 hu p3 p4)
    cl289 p1 p5
  have cl695 : col 8 = 1 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl688 hu a0 a1)
    let p1 := fun hu => cl398 hu p0
    let p2 := fun hu => cl443 hu
    let p3 := fun hu => cl690 hu a0 a1
    let p4 := fun hu => cl182 hu a0
    let p5 := fun hu => cl615 hu a1
    let p6 := fun hu => cl635 hu p4 p5
    let p7 := fun hu => cl677 hu a1
    let p8 := fun hu => cl679 hu p6 p7
    let p9 := of_not_ne (fun hu => cl166 p3 hu p8)
    let p10 := fun hu => cl431 p9 hu
    let p11 := of_not_ne (fun hu => cl170 p2 p10 hu)
    let p12 := fun hu => cl414 hu p11
    let p13 := fun hu => cl383 hu p0
    let p14 := fun hu => cl200 hu a0
    let p15 := fun hu => cl693 hu p12 p13 p14
    let p16 := fun hu => cl410 hu p9
    let p17 := of_not_ne (fun hu => cl126 p15 p16 hu)
    let p18 := fun hu => cl396 hu p17
    let p19 := of_not_ne (fun hu => cl114 hu p1 p18)
    let p20 := fun hu => cl355 hu p19
    let p21 := fun hu => cl233 hu p0
    let p22 := fun hu => cl689 hu p20 p21
    let p23 := fun hu => cl359 hu p9
    let p24 := of_not_ne (fun hu => cl82 p20 p23 hu)
    let p25 := fun hu => cl327 hu p24
    let p26 := of_not_ne (fun hu => cl70 hu p22 p25)
    let p27 := fun hu => cl257 a0 hu
    let p28 := of_not_ne (fun hu => cl692 p26 hu p27 p7)
    let p29 := fun hu => cl212 hu a0
    let p30 := of_not_ne (fun hu => cl694 hu p28 p0 p29 p5)
    let p31 := fun hu => cl231 hu p24
    let p32 := of_not_ne (fun hu => cl22 hu p21 p31)
    let p33 := fun hu => cl235 p32 hu
    let p34 := fun hu => cl566 hu
    let p35 := of_not_ne (fun hu => cl174 p33 hu p34)
    cl293 p30 p35
  have cl696 : col 40 ≠ 1 → col 17 = 0 → col 37 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl677 hu a3
    let p1 := of_not_ne (fun hu => cl692 a1 hu a0 p0)
    let p2 := fun hu => cl303 hu p1
    let p3 := fun hu => cl695 hu a3
    let p4 := of_not_ne (fun hu => cl34 a3 p3 hu)
    let p5 := fun hu => cl93 hu p1
    let p6 := of_not_ne (fun hu => cl656 p2 p4 p3 hu p5)
    let p7 := fun hu => cl178 p6 hu
    let p8 := fun hu => cl334 a1 hu
    let p9 := fun hu => cl566 hu
    let p10 := of_not_ne (fun hu => cl174 p8 hu p9)
    let p11 := fun hu => cl293 hu p10
    let p12 := fun hu => cl615 hu a3
    let p13 := of_not_ne (fun hu => cl694 p11 p1 a2 hu p12)
    let p14 := fun hu => cl191 hu p13
    cl6 p7 p14 p12
  have cl697 : col 17 = 0 → col 37 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl362 hu a1
    let p1 := fun hu => cl325 a0 hu
    let p2 := fun hu => cl398 hu a1
    let p3 := fun hu => cl331 a0 hu
    let p4 := fun hu => cl677 hu a2
    let p5 := of_not_ne (fun hu => cl94 p3 p4 hu)
    let p6 := fun hu => cl372 p5 hu
    let p7 := fun hu => cl497 hu p1 p2 p6
    let p8 := fun hu => cl383 hu a1
    let p9 := fun hu => cl441 hu
    let p10 := of_not_ne (fun hu => cl696 hu a0 a1 a2)
    let p11 := fun hu => cl275 hu p10
    let p12 := of_not_ne (fun hu => cl42 p9 p11 hu)
    let p13 := fun hu => cl273 p12 hu
    let p14 := fun hu => cl500 hu p7 p8 p13
    let p15 := fun hu => cl695 hu a2
    let p16 := of_not_ne (fun hu => cl34 a2 p15 hu)
    let p17 := fun hu => cl201 hu p16
    let p18 := fun hu => cl422 hu a1
    let p19 := fun hu => cl498 hu p14 p17 p18
    let p20 := fun hu => cl213 hu p16
    let p21 := fun hu => cl308 hu p10
    let p22 := fun hu => cl306 hu p5
    let p23 := of_not_ne (fun hu => cl58 hu p21 p22)
    let p24 := fun hu => cl187 hu p23
    let p25 := fun hu => cl482 hu p20 p15 p24
    let p26 := fun hu => cl615 hu a2
    let p27 := of_not_ne (fun hu => cl6 hu p25 p26)
    let p28 := fun hu => cl190 p27 hu
    let p29 := of_not_ne (fun hu => cl14 p28 hu p20)
    let p30 := fun hu => cl215 p29 hu
    let p31 := of_not_ne (fun hu => cl62 p19 p30 hu)
    let p32 := fun hu => cl312 p31 hu
    let p33 := of_not_ne (fun hu => cl86 hu p0 p32)
    let p34 := fun hu => cl334 a0 hu
    let p35 := fun hu => cl566 hu
    let p36 := of_not_ne (fun hu => cl174 p34 hu p35)
    let p37 := fun hu => cl293 hu p36
    let p38 := fun hu => cl196 p27 hu
    let p39 := fun hu => cl674 hu p37 p38 p24 p16
    let p40 := fun hu => cl389 hu a1
    let p41 := of_not_ne (fun hu => cl669 p27 p39 hu p40 p32 p30)
    cl364 p33 p41
  have cl698 : col 14 ≠ 2 → col 40 = 1 → col 17 ≠ 0 → col 23 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl492 a1 a0 hu)
    let p1 := fun hu => cl329 hu p0
    let p2 := of_not_ne (fun hu => cl70 a2 p1 hu)
    let p3 := fun hu => cl308 hu a1
    let p4 := of_not_ne (fun hu => cl58 hu p3 a0)
    let p5 := fun hu => cl304 p4 hu
    let p6 := of_not_ne (fun hu => cl94 p5 a3 hu)
    cl333 p2 p6
  have cl699 : col 3 = 1 → col 12 ≠ 1 → col 23 = 0 → col 37 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl191 hu a0
    let p1 := fun hu => cl615 hu a4
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl196 p2 hu
    let p4 := fun hu => cl178 hu p2
    let p5 := fun hu => cl212 a0 hu
    let p6 := of_not_ne (fun hu => cl34 a4 p5 hu)
    let p7 := fun hu => cl674 hu a1 p3 p4 p6
    let p8 := fun hu => cl215 a0 hu
    let p9 := fun hu => cl17 a0 hu
    let p10 := fun hu => cl583 hu p8 p9 a4
    let p11 := fun hu => cl183 hu p6
    let p12 := of_not_ne (fun hu => cl2 p4 hu p11)
    let p13 := fun hu => cl185 p12 hu
    let p14 := of_not_ne (fun hu => cl587 a2 hu p13)
    let p15 := fun hu => cl169 hu p14
    let p16 := fun hu => cl675 a3 hu p8 p9 p10 p15 a4
    let p17 := fun hu => cl389 hu a3
    let p18 := fun hu => cl218 a0 hu
    let p19 := of_not_ne (fun hu => cl158 p16 p18 hu)
    let p20 := fun hu => cl366 hu p19
    cl669 p2 p7 p16 p17 p20 p8
  have cl700 : col 31 = 0 → col 18 ≠ 0 → col 32 ≠ 2 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl693 a0 a2 a3 hu)
    let p1 := fun hu => cl209 p0 hu
    let p2 := fun hu => cl379 hu a0
    let p3 := of_not_ne (fun hu => cl102 p2 a3 hu)
    let p4 := fun hu => cl339 hu p3
    cl74 a1 p1 p4
  have cl701 : col 20 ≠ 0 → col 20 ≠ 1 → col 17 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl689 hu a0 a3
    let p1 := of_not_ne (fun hu => cl82 a0 a1 hu)
    let p2 := fun hu => cl327 hu p1
    cl70 a2 p0 p2
  have cl702 : col 3 = 0 → col 40 = 1 → col 37 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl214 a0 hu
    let p1 := fun hu => cl677 hu a3
    let p2 := fun hu => cl697 hu a2 a3
    let p3 := of_not_ne (fun hu => cl698 hu a1 p2 p1)
    let p4 := fun hu => cl306 p3 hu
    let p5 := of_not_ne (fun hu => cl94 hu p1 p4)
    let p6 := fun hu => cl370 p5 hu
    let p7 := fun hu => cl190 hu a0
    let p8 := fun hu => cl615 hu a3
    let p9 := of_not_ne (fun hu => cl6 p7 hu p8)
    let p10 := fun hu => cl179 hu p9
    let p11 := fun hu => cl635 hu p10 p8
    let p12 := fun hu => cl679 hu p11 p1
    let p13 := of_not_ne (fun hu => cl166 p6 hu p12)
    let p14 := fun hu => cl410 hu p13
    let p15 := fun hu => cl359 hu p13
    let p16 := fun hu => cl233 hu a2
    let p17 := of_not_ne (fun hu => cl701 hu p15 p2 p16)
    let p18 := fun hu => cl355 p17 hu
    let p19 := fun hu => cl398 hu a2
    let p20 := of_not_ne (fun hu => cl114 p18 p19 hu)
    let p21 := fun hu => cl396 p20 hu
    let p22 := of_not_ne (fun hu => cl126 hu p14 p21)
    let p23 := fun hu => cl441 hu
    let p24 := fun hu => cl275 hu a1
    let p25 := of_not_ne (fun hu => cl42 p23 p24 hu)
    let p26 := fun hu => cl273 p25 hu
    let p27 := fun hu => cl383 hu a2
    let p28 := of_not_ne (fun hu => cl693 p22 p26 p27 hu)
    let p29 := fun hu => cl206 p28 hu
    let p30 := of_not_ne (fun hu => cl62 p0 p29 hu)
    let p31 := of_not_ne (fun hu => cl700 p22 hu p26 p27)
    let p32 := fun hu => cl343 p31 hu
    let p33 := fun hu => cl422 hu a2
    let p34 := of_not_ne (fun hu => cl142 p32 p33 hu)
    cl315 p30 p34
  have cl703 : col 40 = 1 → col 37 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl702 hu a0 a1 a2
    let p1 := fun hu => cl257 hu a0
    let p2 := of_not_ne (fun hu => cl34 a2 p1 hu)
    let p3 := fun hu => cl213 hu p2
    let p4 := of_not_ne (fun hu => cl14 p0 hu p3)
    let p5 := fun hu => cl677 hu a2
    let p6 := fun hu => cl697 hu a1 a2
    let p7 := of_not_ne (fun hu => cl698 hu a0 p6 p5)
    let p8 := fun hu => cl306 p7 hu
    let p9 := of_not_ne (fun hu => cl94 hu p5 p8)
    let p10 := of_not_ne (fun hu => cl699 p4 hu p9 a1 a2)
    let p11 := fun hu => cl284 p10 hu
    let p12 := fun hu => cl293 p10 hu
    let p13 := fun hu => cl566 hu
    let p14 := of_not_ne (fun hu => cl174 hu p12 p13)
    let p15 := fun hu => cl427 hu p14
    let p16 := fun hu => cl425 a1 hu
    let p17 := of_not_ne (fun hu => cl154 p15 p16 hu)
    let p18 := fun hu => cl324 hu p17
    let p19 := of_not_ne (fun hu => cl66 hu p11 p18)
    let p20 := fun hu => cl215 p4 hu
    let p21 := fun hu => cl201 hu p2
    let p22 := fun hu => cl191 hu p4
    let p23 := fun hu => cl615 hu a2
    let p24 := of_not_ne (fun hu => cl6 hu p22 p23)
    let p25 := fun hu => cl178 hu p24
    let p26 := fun hu => cl183 hu p2
    let p27 := of_not_ne (fun hu => cl2 p25 hu p26)
    let p28 := fun hu => cl185 p27 hu
    let p29 := of_not_ne (fun hu => cl587 p9 hu p28)
    let p30 := fun hu => cl169 hu p29
    let p31 := fun hu => cl675 a1 hu p20 p3 p21 p30 a2
    let p32 := fun hu => cl389 hu a1
    let p33 := fun hu => cl218 p4 hu
    let p34 := of_not_ne (fun hu => cl158 p31 p33 hu)
    let p35 := fun hu => cl417 hu p34
    cl604 p19 p31 p32 p35
  have cl704 : col 3 = 1 → col 41 ≠ 1 → col 37 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl425 a2 hu
    let p1 := fun hu => cl191 hu a0
    let p2 := fun hu => cl615 hu a3
    let p3 := of_not_ne (fun hu => cl6 hu p1 p2)
    let p4 := fun hu => cl215 a0 hu
    let p5 := fun hu => cl17 a0 hu
    let p6 := fun hu => cl583 hu p4 p5 a3
    let p7 := fun hu => cl675 a2 hu p4 p5 p6 a1 a3
    let p8 := fun hu => cl389 hu a2
    let p9 := fun hu => cl218 a0 hu
    let p10 := of_not_ne (fun hu => cl158 p7 p9 hu)
    let p11 := fun hu => cl366 hu p10
    let p12 := of_not_ne (fun hu => cl669 p3 hu p7 p8 p11 p4)
    let p13 := fun hu => cl324 p12 hu
    let p14 := of_not_ne (fun hu => cl154 hu p0 p13)
    let p15 := fun hu => cl196 p3 hu
    let p16 := fun hu => cl178 hu p3
    let p17 := fun hu => cl212 a0 hu
    let p18 := of_not_ne (fun hu => cl34 a3 p17 hu)
    let p19 := of_not_ne (fun hu => cl674 p12 hu p15 p16 p18)
    let p20 := fun hu => cl293 p19 hu
    let p21 := fun hu => cl566 hu
    let p22 := of_not_ne (fun hu => cl174 hu p20 p21)
    cl427 p14 p22
  have cl705 : col 41 = 0 → col 17 ≠ 0 → col 5 ≠ 1 → col 23 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl358 hu a0
    let p1 := fun hu => cl689 hu p0 a2
    let p2 := of_not_ne (fun hu => cl70 a1 p1 hu)
    let p3 := fun hu => cl370 hu a0
    let p4 := of_not_ne (fun hu => cl94 p3 a3 hu)
    cl333 p2 p4
  have cl706 : col 41 ≠ 1 → col 37 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl704 hu a0 a1 a2
    let p1 := fun hu => cl695 hu a2
    let p2 := of_not_ne (fun hu => cl34 a2 p1 hu)
    let p3 := fun hu => cl213 hu p2
    let p4 := of_not_ne (fun hu => cl14 hu p0 p3)
    let p5 := fun hu => cl190 hu p4
    let p6 := fun hu => cl697 hu a1 a2
    let p7 := fun hu => cl233 hu a1
    let p8 := fun hu => cl677 hu a2
    let p9 := fun hu => cl705 hu p6 p7 p8
    let p10 := of_not_ne (fun hu => cl166 p9 a0 hu)
    let p11 := of_not_ne (fun hu => cl679 p10 hu p8)
    let p12 := fun hu => cl57 hu p11
    let p13 := fun hu => cl615 hu a2
    let p14 := fun hu => cl670 hu p2 p12 p13
    cl6 p5 p14 p13
  have cl707 : col 37 = 1 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl706 hu a0 a1)
    let p1 := fun hu => cl169 p0 hu
    let p2 := fun hu => cl410 hu p0
    let p3 := fun hu => cl359 hu p0
    let p4 := fun hu => cl697 hu a0 a1
    let p5 := fun hu => cl233 hu a0
    let p6 := of_not_ne (fun hu => cl701 hu p3 p4 p5)
    let p7 := fun hu => cl355 p6 hu
    let p8 := fun hu => cl398 hu a0
    let p9 := of_not_ne (fun hu => cl114 p7 p8 hu)
    let p10 := fun hu => cl396 p9 hu
    let p11 := of_not_ne (fun hu => cl126 hu p2 p10)
    let p12 := fun hu => cl443 hu
    let p13 := fun hu => cl431 p0 hu
    let p14 := of_not_ne (fun hu => cl170 p12 p13 hu)
    let p15 := fun hu => cl414 hu p14
    let p16 := fun hu => cl383 hu a0
    let p17 := of_not_ne (fun hu => cl693 p11 p15 p16 hu)
    let p18 := fun hu => cl206 p17 hu
    let p19 := of_not_ne (fun hu => cl700 p11 hu p15 p16)
    let p20 := fun hu => cl343 p19 hu
    let p21 := fun hu => cl422 hu a0
    let p22 := of_not_ne (fun hu => cl142 p20 p21 hu)
    let p23 := fun hu => cl315 hu p22
    let p24 := of_not_ne (fun hu => cl62 hu p18 p23)
    let p25 := fun hu => cl214 hu p24
    let p26 := fun hu => cl695 hu a1
    let p27 := of_not_ne (fun hu => cl34 a1 p26 hu)
    let p28 := fun hu => cl213 hu p27
    let p29 := of_not_ne (fun hu => cl14 p25 hu p28)
    let p30 := fun hu => cl191 hu p29
    let p31 := fun hu => cl615 hu a1
    let p32 := of_not_ne (fun hu => cl6 hu p30 p31)
    let p33 := fun hu => cl178 hu p32
    let p34 := fun hu => cl183 hu p27
    let p35 := of_not_ne (fun hu => cl2 p33 hu p34)
    let p36 := fun hu => cl185 p35 hu
    let p37 := fun hu => cl587 hu p1 p36
    let p38 := fun hu => cl677 hu a1
    let p39 := fun hu => cl703 hu a0 a1
    let p40 := fun hu => cl258 p27 hu
    let p41 := of_not_ne (fun hu => cl162 hu p39 p40)
    let p42 := of_not_ne (fun hu => cl490 p41 hu p26 p33)
    let p43 := fun hu => cl306 p42 hu
    cl94 p37 p38 p43
  have cl708 : col 3 = 1 → col 41 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl191 hu a0
    let p1 := fun hu => cl615 hu a2
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl212 a0 hu
    let p4 := of_not_ne (fun hu => cl34 a2 p3 hu)
    let p5 := fun hu => cl169 a1 hu
    let p6 := fun hu => cl178 hu p2
    let p7 := fun hu => cl183 hu p4
    let p8 := of_not_ne (fun hu => cl2 p6 hu p7)
    let p9 := fun hu => cl185 p8 hu
    let p10 := fun hu => cl587 hu p5 p9
    let p11 := fun hu => cl371 hu a1
    let p12 := of_not_ne (fun hu => cl94 p10 p11 hu)
    let p13 := fun hu => cl306 hu p12
    let p14 := fun hu => cl490 hu p13 p3 p6
    let p15 := of_not_ne (fun hu => cl491 p4 p14 p13 hu p6)
    let p16 := fun hu => cl287 hu p15
    let p17 := fun hu => cl196 p2 hu
    let p18 := fun hu => cl674 hu p16 p17 p6 p4
    let p19 := fun hu => cl666 hu a2
    let p20 := of_not_ne (fun hu => cl619 p15 hu p13)
    let p21 := of_not_ne (fun hu => cl698 p13 p20 hu p11)
    let p22 := fun hu => cl334 p21 hu
    let p23 := fun hu => cl566 hu
    let p24 := of_not_ne (fun hu => cl174 p22 hu p23)
    let p25 := fun hu => cl428 hu p24
    let p26 := fun hu => cl359 hu a1
    let p27 := fun hu => cl71 p21 hu
    let p28 := of_not_ne (fun hu => cl613 p26 p10 p5 p27 hu)
    let p29 := fun hu => cl218 a0 hu
    let p30 := fun hu => cl17 a0 hu
    let p31 := fun hu => cl588 hu p19 p25 p28 p29 p30 a2
    let p32 := of_not_ne (fun hu => cl66 p31 hu p18)
    let p33 := fun hu => cl317 p32 hu
    let p34 := fun hu => cl707 hu a2
    let p35 := of_not_ne (fun hu => cl150 p19 p34 hu)
    let p36 := fun hu => cl363 hu p35
    let p37 := fun hu => cl215 a0 hu
    let p38 := of_not_ne (fun hu => cl669 p2 p18 hu p33 p36 p37)
    let p39 := fun hu => cl15 hu a0
    let p40 := of_not_ne (fun hu => cl540 p35 p33 hu p39 p37)
    cl160 p38 p40
  have cl709 : col 17 = 0 → col 1 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl331 a0 hu
    let p1 := fun hu => cl677 hu a2
    let p2 := of_not_ne (fun hu => cl94 p0 p1 hu)
    let p3 := fun hu => cl71 a0 hu
    let p4 := fun hu => cl334 a0 hu
    let p5 := fun hu => cl197 a1 hu
    let p6 := fun hu => cl565 p5 hu
    let p7 := of_not_ne (fun hu => cl174 p4 hu p6)
    let p8 := fun hu => cl293 hu p7
    let p9 := fun hu => cl9 a1 hu
    let p10 := fun hu => cl505 hu p9 p5
    let p11 := fun hu => cl695 hu a2
    let p12 := of_not_ne (fun hu => cl34 a2 p11 hu)
    let p13 := fun hu => cl213 hu p12
    cl629 p2 p3 p8 p10 a1 p13
  have cl710 : col 33 ≠ 0 → col 16 ≠ 1 → col 3 ≠ 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl695 hu a3
    let p1 := of_not_ne (fun hu => cl34 a3 p0 hu)
    let p2 := fun hu => cl213 hu p1
    let p3 := fun hu => cl615 hu a3
    let p4 := of_not_ne (fun hu => cl516 a2 p2 hu a0 p3)
    let p5 := fun hu => cl392 hu p4
    let p6 := fun hu => cl666 hu a3
    let p7 := fun hu => cl707 hu a3
    let p8 := of_not_ne (fun hu => cl150 p6 p7 hu)
    let p9 := fun hu => cl390 hu p8
    let p10 := of_not_ne (fun hu => cl110 hu p5 p9)
    let p11 := fun hu => cl316 hu p10
    let p12 := fun hu => cl416 hu p4
    let p13 := of_not_ne (fun hu => cl134 a0 p12 hu)
    let p14 := fun hu => cl321 hu p13
    cl66 p11 a1 p14
  have cl711 : col 23 ≠ 0 → col 41 = 1 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl708 hu a1 a2
    let p1 := fun hu => cl695 hu a2
    let p2 := of_not_ne (fun hu => cl34 a2 p1 hu)
    let p3 := fun hu => cl213 hu p2
    let p4 := of_not_ne (fun hu => cl14 hu p0 p3)
    let p5 := fun hu => cl190 hu p4
    let p6 := fun hu => cl615 hu a2
    let p7 := of_not_ne (fun hu => cl6 p5 hu p6)
    let p8 := fun hu => cl709 hu p7 a2
    let p9 := fun hu => cl359 hu a1
    let p10 := fun hu => cl169 a1 hu
    let p11 := fun hu => cl607 hu a0 p9 p10
    let p12 := of_not_ne (fun hu => cl70 p8 hu p11)
    let p13 := fun hu => cl335 p12 hu
    let p14 := fun hu => cl566 hu
    let p15 := of_not_ne (fun hu => cl174 hu p13 p14)
    let p16 := fun hu => cl427 hu p15
    let p17 := fun hu => cl666 hu a2
    let p18 := fun hu => cl707 hu a2
    let p19 := of_not_ne (fun hu => cl150 p17 p18 hu)
    let p20 := fun hu => cl426 p19 hu
    let p21 := of_not_ne (fun hu => cl154 p16 hu p20)
    let p22 := fun hu => cl323 hu p21
    let p23 := of_not_ne (fun hu => cl710 hu p22 p0 a2)
    let p24 := fun hu => cl385 hu p23
    let p25 := fun hu => cl319 hu p23
    let p26 := fun hu => cl371 hu a1
    let p27 := of_not_ne (fun hu => cl94 a0 p26 hu)
    let p28 := fun hu => cl306 hu p27
    let p29 := fun hu => cl329 p12 hu
    let p30 := fun hu => cl492 hu p28 p29
    let p31 := fun hu => cl686 hu p25 p9 p19 p30 p26
    let p32 := fun hu => cl197 p7 hu
    let p33 := fun hu => cl505 hu p6 p32
    cl106 p24 p31 p33
  have cl712 : col 38 = 1 → col 3 ≠ 1 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := of_not_ne (fun hu => cl710 hu p0 a1 a2)
    let p2 := fun hu => cl319 hu p1
    let p3 := of_not_ne (fun hu => cl66 p2 p0 hu)
    let p4 := fun hu => cl285 hu p3
    let p5 := fun hu => cl385 hu p1
    let p6 := fun hu => cl615 hu a2
    let p7 := fun hu => cl135 p1 hu
    let p8 := fun hu => cl505 hu p6 p7
    let p9 := of_not_ne (fun hu => cl106 p5 hu p8)
    let p10 := fun hu => cl290 hu p9
    let p11 := fun hu => cl155 hu a0
    cl647 p4 p0 p10 p11
  have cl713 : col 41 = 1 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl708 hu a0 a1
    let p1 := fun hu => cl712 hu p0 a1
    let p2 := fun hu => cl666 hu a1
    let p3 := fun hu => cl707 hu a1
    let p4 := of_not_ne (fun hu => cl150 p2 p3 hu)
    let p5 := fun hu => cl426 p4 hu
    let p6 := of_not_ne (fun hu => cl154 hu p1 p5)
    let p7 := fun hu => cl427 p6 hu
    let p8 := fun hu => cl566 hu
    let p9 := of_not_ne (fun hu => cl174 p7 hu p8)
    let p10 := fun hu => cl236 hu p9
    let p11 := fun hu => cl234 hu p4
    let p12 := of_not_ne (fun hu => cl22 hu p10 p11)
    let p13 := fun hu => cl359 hu a0
    let p14 := of_not_ne (fun hu => cl711 hu a0 a1)
    let p15 := fun hu => cl331 hu p14
    let p16 := of_not_ne (fun hu => cl701 hu p13 p15 p10)
    cl229 p12 p16
  have cl714 : col 3 ≠ 1 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl677 hu a1
    let p1 := fun hu => cl712 hu a0 a1
    let p2 := fun hu => cl666 hu a1
    let p3 := fun hu => cl707 hu a1
    let p4 := of_not_ne (fun hu => cl150 p2 p3 hu)
    let p5 := fun hu => cl426 p4 hu
    let p6 := of_not_ne (fun hu => cl154 hu p1 p5)
    let p7 := fun hu => cl427 p6 hu
    let p8 := fun hu => cl566 hu
    let p9 := of_not_ne (fun hu => cl174 p7 hu p8)
    let p10 := fun hu => cl335 hu p9
    let p11 := fun hu => cl293 hu p9
    let p12 := fun hu => cl615 hu a1
    let p13 := fun hu => cl695 hu a1
    let p14 := of_not_ne (fun hu => cl34 a1 p13 hu)
    let p15 := fun hu => cl213 hu p14
    let p16 := of_not_ne (fun hu => cl14 hu a0 p15)
    let p17 := fun hu => cl190 hu p16
    let p18 := of_not_ne (fun hu => cl6 p17 hu p12)
    let p19 := fun hu => cl197 p18 hu
    let p20 := fun hu => cl505 hu p12 p19
    let p21 := fun hu => cl629 hu p10 p11 p20 p18 p15
    let p22 := of_not_ne (fun hu => cl94 hu p0 p21)
    let p23 := fun hu => cl713 hu a1
    let p24 := fun hu => cl179 hu p18
    let p25 := fun hu => cl635 hu p24 p12
    let p26 := fun hu => cl679 hu p25 p0
    let p27 := of_not_ne (fun hu => cl166 hu p23 p26)
    cl370 p22 p27
  have cl715 : col 38 = 0 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl714 hu a1)
    let p1 := fun hu => cl191 hu p0
    let p2 := fun hu => cl615 hu a1
    let p3 := of_not_ne (fun hu => cl6 hu p1 p2)
    let p4 := fun hu => cl427 a0 hu
    let p5 := fun hu => cl566 hu
    let p6 := of_not_ne (fun hu => cl174 p4 hu p5)
    let p7 := fun hu => cl293 hu p6
    let p8 := fun hu => cl196 p3 hu
    let p9 := fun hu => cl178 hu p3
    let p10 := fun hu => cl695 hu a1
    let p11 := of_not_ne (fun hu => cl34 a1 p10 hu)
    let p12 := fun hu => cl674 hu p7 p8 p9 p11
    let p13 := fun hu => cl322 hu a0
    let p14 := of_not_ne (fun hu => cl66 p13 hu p12)
    let p15 := fun hu => cl317 p14 hu
    let p16 := fun hu => cl424 hu a0
    let p17 := fun hu => cl707 hu a1
    let p18 := of_not_ne (fun hu => cl150 p16 p17 hu)
    let p19 := fun hu => cl363 hu p18
    let p20 := fun hu => cl215 p0 hu
    let p21 := of_not_ne (fun hu => cl669 p3 p12 hu p15 p19 p20)
    let p22 := fun hu => cl15 hu p0
    let p23 := of_not_ne (fun hu => cl540 p18 p15 hu p22 p20)
    cl160 p21 p23
  have cl716 : col 41 = 2 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl715 hu a1
    let p1 := fun hu => cl666 hu a1
    let p2 := fun hu => cl707 hu a1
    let p3 := of_not_ne (fun hu => cl150 p1 p2 hu)
    let p4 := fun hu => cl426 p3 hu
    let p5 := of_not_ne (fun hu => cl154 p0 hu p4)
    let p6 := fun hu => cl428 p5 hu
    let p7 := fun hu => cl566 hu
    let p8 := of_not_ne (fun hu => cl174 hu p6 p7)
    let p9 := fun hu => cl235 hu p8
    let p10 := fun hu => cl360 hu a0
    let p11 := of_not_ne (fun hu => cl714 hu a1)
    let p12 := fun hu => cl17 p11 hu
    let p13 := of_not_ne (fun hu => cl592 a0 hu p3 p10 p12 a1)
    let p14 := fun hu => cl355 hu p13
    let p15 := of_not_ne (fun hu => cl82 p14 hu p10)
    let p16 := fun hu => cl230 hu p15
    let p17 := fun hu => cl234 hu p3
    cl22 p9 p16 p17
  have cl717 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl713 hu a0
    let p1 := fun hu => cl716 hu a0
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl370 hu p2
    let p4 := fun hu => cl677 hu a0
    let p5 := of_not_ne (fun hu => cl94 p3 p4 hu)
    let p6 := fun hu => cl306 hu p5
    let p7 := fun hu => cl695 hu a0
    let p8 := of_not_ne (fun hu => cl34 a0 p7 hu)
    let p9 := of_not_ne (fun hu => cl714 hu a0)
    let p10 := fun hu => cl191 hu p9
    let p11 := fun hu => cl615 hu a0
    let p12 := of_not_ne (fun hu => cl6 hu p10 p11)
    let p13 := fun hu => cl178 hu p12
    let p14 := fun hu => cl490 hu p6 p7 p13
    let p15 := of_not_ne (fun hu => cl491 p8 p14 p6 hu p13)
    let p16 := of_not_ne (fun hu => cl619 p15 hu p6)
    let p17 := of_not_ne (fun hu => cl698 p6 p16 hu p4)
    let p18 := fun hu => cl715 hu a0
    let p19 := fun hu => cl666 hu a0
    let p20 := fun hu => cl707 hu a0
    let p21 := of_not_ne (fun hu => cl150 p19 p20 hu)
    let p22 := fun hu => cl426 p21 hu
    let p23 := of_not_ne (fun hu => cl154 p18 hu p22)
    let p24 := fun hu => cl428 p23 hu
    let p25 := fun hu => cl566 hu
    let p26 := of_not_ne (fun hu => cl174 hu p24 p25)
    cl334 p17 p26
  have cl718 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl35 hu a0
    cl695 a0 p0
  have cl719 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl36 hu a0
    cl717 p0
  have cl720 : col 0 = 0 → False := fun a0 =>
    let p0 := fun hu => cl181 a0 hu
    cl717 p0
  have cl721 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl199 a0 hu
    cl717 p0
  have cl722 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl15 a0 hu
    let p1 := fun hu => cl211 a0 hu
    cl714 p0 p1
  have cl723 : col 40 = 0 → False := fun a0 =>
    let p0 := fun hu => cl256 hu a0
    cl717 p0
  have cl724 : col 2 ≠ 1 → col 31 ≠ 0 → col 37 = 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl721 hu
    let p1 := of_not_ne (fun hu => cl10 p0 a0 hu)
    let p2 := fun hu => cl207 p1 hu
    let p3 := of_not_ne (fun hu => cl62 hu a3 p2)
    let p4 := fun hu => cl384 hu a2
    let p5 := fun hu => cl683 hu a1 p4 a0
    let p6 := of_not_ne (fun hu => cl457 a2 p2 hu p5 a0)
    cl310 p3 p6
  have cl725 : col 16 ≠ 1 → col 33 ≠ 0 → col 16 ≠ 0 → col 22 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl287 hu a3
    let p1 := of_not_ne (fun hu => cl66 a2 a0 hu)
    let p2 := fun hu => cl285 hu p1
    let p3 := of_not_ne (fun hu => cl50 hu p0 p2)
    let p4 := of_not_ne (fun hu => cl479 a3 a0 a1 hu p2)
    cl289 p3 p4
  have cl726 : col 1 = 0 → col 16 ≠ 0 → col 22 = 1 → col 37 = 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl196 a0 hu
    let p1 := of_not_ne (fun hu => cl725 hu p0 a1 a2)
    let p2 := fun hu => cl69 p1 hu
    let p3 := fun hu => cl317 p1 hu
    let p4 := fun hu => cl363 hu a3
    let p5 := of_not_ne (fun hu => cl669 a0 p2 hu p3 p4 a4)
    let p6 := fun hu => cl190 a0 hu
    let p7 := of_not_ne (fun hu => cl540 a3 p3 hu p6 a4)
    cl160 p5 p7
  have cl727 : col 40 = 1 → col 37 = 2 → col 23 ≠ 0 → col 17 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl499 hu a0 a2 a3)
    let p1 := fun hu => cl287 hu p0
    let p2 := fun hu => cl329 hu p0
    let p3 := of_not_ne (fun hu => cl70 hu p2 a3)
    let p4 := fun hu => cl334 p3 hu
    let p5 := fun hu => cl543 p0 hu
    let p6 := of_not_ne (fun hu => cl174 p4 hu p5)
    let p7 := fun hu => cl428 hu p6
    let p8 := fun hu => cl426 a1 hu
    let p9 := of_not_ne (fun hu => cl154 hu p7 p8)
    let p10 := fun hu => cl322 hu p9
    let p11 := fun hu => cl722 hu
    let p12 := of_not_ne (fun hu => cl14 p11 hu a4)
    let p13 := fun hu => cl215 p12 hu
    let p14 := fun hu => cl726 hu p10 p0 a1 p13
    let p15 := fun hu => cl191 hu p12
    let p16 := of_not_ne (fun hu => cl6 p14 p15 hu)
    let p17 := fun hu => cl591 hu p10 p16
    let p18 := of_not_ne (fun hu => cl50 hu p1 p17)
    let p19 := fun hu => cl198 p16 hu
    let p20 := fun hu => cl485 hu p15 p19
    let p21 := fun hu => cl453 hu
    let p22 := fun hu => cl377 hu a0
    let p23 := of_not_ne (fun hu => cl98 p21 p22 hu)
    let p24 := fun hu => cl375 p23 hu
    let p25 := of_not_ne (fun hu => cl106 hu p20 p24)
    cl289 p18 p25
  have cl728 : col 37 = 2 → col 23 ≠ 0 → col 20 = 2 → col 41 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl723 hu
    let p2 := fun hu => cl327 hu a2
    let p3 := fun hu => cl727 hu a0 a1 p2 a4
    let p4 := of_not_ne (fun hu => cl162 p1 p3 hu)
    let p5 := fun hu => cl276 hu p4
    let p6 := of_not_ne (fun hu => cl42 p0 hu p5)
    let p7 := fun hu => cl203 hu p6
    let p8 := fun hu => cl722 hu
    let p9 := of_not_ne (fun hu => cl14 p8 hu a4)
    let p10 := fun hu => cl215 p9 hu
    let p11 := of_not_ne (fun hu => cl724 p7 hu a0 p10)
    let p12 := fun hu => cl443 hu
    let p13 := of_not_ne (fun hu => cl717 hu)
    let p14 := fun hu => cl153 hu a0
    let p15 := fun hu => cl231 hu a2
    let p16 := fun hu => cl484 p3 p10 p13 p14 hu p15
    let p17 := of_not_ne (fun hu => cl170 p12 hu p16)
    let p18 := fun hu => cl431 hu p17
    let p19 := of_not_ne (fun hu => cl166 hu p18 a3)
    cl409 p11 p19
  have cl729 : col 37 ≠ 1 → col 40 ≠ 1 → col 37 ≠ 2 → col 5 ≠ 2 → col 20 ≠ 1 → col 41 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl150 hu a0 a2)
    let p1 := fun hu => cl382 hu p0
    let p2 := of_not_ne (fun hu => cl666 p0 hu)
    let p3 := fun hu => cl659 hu a4 a5 p0
    let p4 := of_not_ne (fun hu => cl578 p2 hu p3 a3 a0 a6 a1)
    let p5 := fun hu => cl338 p4 hu
    let p6 := of_not_ne (fun hu => cl102 p1 p5 hu)
    let p7 := fun hu => cl441 hu
    let p8 := fun hu => cl723 hu
    let p9 := of_not_ne (fun hu => cl162 p8 a1 hu)
    let p10 := fun hu => cl276 hu p9
    let p11 := of_not_ne (fun hu => cl42 p7 hu p10)
    let p12 := fun hu => cl203 hu p11
    let p13 := fun hu => cl693 hu p3 p5 p12
    let p14 := fun hu => cl471 hu p0 a5 a3
    let p15 := of_not_ne (fun hu => cl126 p13 p14 hu)
    cl381 p6 p15
  have cl730 : col 40 ≠ 1 → col 37 ≠ 2 → col 20 ≠ 0 → col 20 ≠ 1 → col 41 ≠ 2 → col 3 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl82 a2 a3 hu)
    let p1 := fun hu => cl231 hu p0
    let p2 := fun hu => cl215 a5 hu
    let p3 := of_not_ne (fun hu => cl729 hu a0 a1 p1 a3 a4 p2)
    let p4 := fun hu => cl233 hu p3
    let p5 := of_not_ne (fun hu => cl22 hu p4 p1)
    let p6 := fun hu => cl235 p5 hu
    let p7 := fun hu => cl566 hu
    let p8 := of_not_ne (fun hu => cl174 p6 hu p7)
    let p9 := fun hu => cl293 hu p8
    let p10 := of_not_ne (fun hu => cl701 a2 a3 hu p4)
    let p11 := fun hu => cl328 p10 hu
    let p12 := fun hu => cl723 hu
    let p13 := of_not_ne (fun hu => cl162 p12 a0 hu)
    let p14 := fun hu => cl309 hu p13
    let p15 := fun hu => cl619 hu a0 p14
    let p16 := of_not_ne (fun hu => cl90 p11 p15 hu)
    let p17 := fun hu => cl288 hu p16
    let p18 := of_not_ne (fun hu => cl50 hu p9 p17)
    let p19 := fun hu => cl283 p18 hu
    let p20 := fun hu => cl218 a5 hu
    let p21 := fun hu => cl721 hu
    let p22 := fun hu => cl441 hu
    let p23 := fun hu => cl276 hu p13
    let p24 := of_not_ne (fun hu => cl42 p22 hu p23)
    let p25 := fun hu => cl203 hu p24
    let p26 := of_not_ne (fun hu => cl10 p21 p25 hu)
    let p27 := fun hu => cl207 p26 hu
    let p28 := fun hu => cl15 hu a5
    let p29 := fun hu => cl362 hu p3
    let p30 := fun hu => cl494 hu p27 p28 p29
    let p31 := of_not_ne (fun hu => cl158 hu p20 p30)
    let p32 := fun hu => cl391 hu p31
    let p33 := fun hu => cl389 hu p3
    let p34 := of_not_ne (fun hu => cl110 p32 p33 hu)
    let p35 := fun hu => cl318 hu p34
    let p36 := of_not_ne (fun hu => cl66 p19 hu p35)
    let p37 := fun hu => cl415 hu p31
    let p38 := fun hu => cl289 p18 hu
    let p39 := fun hu => cl453 hu
    let p40 := fun hu => cl378 hu p13
    let p41 := of_not_ne (fun hu => cl98 p39 hu p40)
    let p42 := fun hu => cl374 p41 hu
    let p43 := of_not_ne (fun hu => cl106 p38 p42 hu)
    let p44 := fun hu => cl387 p43 hu
    let p45 := of_not_ne (fun hu => cl134 p37 hu p44)
    cl320 p36 p45
  have cl731 : col 23 ≠ 0 → col 20 ≠ 0 → col 20 ≠ 1 → col 41 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl82 a1 a2 hu)
    let p1 := fun hu => cl728 hu a0 p0 a3 a4
    let p2 := fun hu => cl722 hu
    let p3 := of_not_ne (fun hu => cl14 p2 hu a4)
    let p4 := of_not_ne (fun hu => cl730 hu p1 a1 a2 a3 p3)
    let p5 := fun hu => cl719 hu
    let p6 := of_not_ne (fun hu => cl523 p4 p5 hu)
    let p7 := fun hu => cl13 p6 hu
    let p8 := fun hu => cl327 hu p0
    let p9 := of_not_ne (fun hu => cl499 hu p4 a0 p8)
    let p10 := fun hu => cl329 hu p9
    let p11 := of_not_ne (fun hu => cl70 hu p10 p8)
    let p12 := fun hu => cl334 p11 hu
    let p13 := fun hu => cl566 hu
    let p14 := of_not_ne (fun hu => cl174 p12 hu p13)
    let p15 := fun hu => cl236 hu p14
    let p16 := fun hu => cl231 hu p0
    let p17 := of_not_ne (fun hu => cl22 hu p15 p16)
    let p18 := fun hu => cl232 p17 hu
    let p19 := of_not_ne (fun hu => cl150 p18 hu p1)
    let p20 := fun hu => cl398 hu p19
    let p21 := fun hu => cl497 hu a1 p20 a3
    let p22 := fun hu => cl383 hu p19
    let p23 := fun hu => cl441 hu
    let p24 := fun hu => cl275 hu p4
    let p25 := of_not_ne (fun hu => cl42 p23 p24 hu)
    let p26 := fun hu => cl273 p25 hu
    let p27 := fun hu => cl500 hu p21 p22 p26
    let p28 := fun hu => cl422 hu p19
    let p29 := fun hu => cl721 hu
    let p30 := of_not_ne (fun hu => cl504 p7 p27 p28 hu p29)
    let p31 := fun hu => cl64 hu p30
    let p32 := fun hu => cl362 hu p19
    let p33 := fun hu => cl218 p3 hu
    let p34 := fun hu => cl718 hu
    let p35 := fun hu => cl720 hu
    let p36 := fun hu => cl501 a4 p31 hu p32 p33 p34 p35
    let p37 := fun hu => cl453 hu
    let p38 := fun hu => cl377 hu p4
    let p39 := of_not_ne (fun hu => cl98 p37 p38 hu)
    let p40 := fun hu => cl375 p39 hu
    let p41 := of_not_ne (fun hu => cl106 hu p36 p40)
    let p42 := fun hu => cl385 p41 hu
    let p43 := fun hu => cl312 p30 hu
    let p44 := of_not_ne (fun hu => cl86 hu p32 p43)
    let p45 := fun hu => cl364 p44 hu
    let p46 := fun hu => cl389 hu p19
    let p47 := of_not_ne (fun hu => cl158 p45 p33 hu)
    let p48 := fun hu => cl417 hu p47
    let p49 := fun hu => cl604 hu p45 p46 p48
    let p50 := of_not_ne (fun hu => cl725 hu p42 p49 p9)
    let p51 := of_not_ne (fun hu => cl134 p42 hu p48)
    cl320 p50 p51
  have cl732 : col 20 ≠ 0 → col 20 ≠ 1 → col 41 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl443 hu
    let p1 := of_not_ne (fun hu => cl731 hu a0 a1 a2 a3)
    let p2 := of_not_ne (fun hu => cl587 p1 a2 hu)
    let p3 := fun hu => cl299 p2 hu
    let p4 := fun hu => cl720 hu
    let p5 := fun hu => cl331 hu p1
    let p6 := of_not_ne (fun hu => cl701 a0 a1 p5 hu)
    let p7 := fun hu => cl233 p6 hu
    let p8 := of_not_ne (fun hu => cl82 a0 a1 hu)
    let p9 := fun hu => cl327 hu p8
    let p10 := of_not_ne (fun hu => cl70 p5 hu p9)
    let p11 := fun hu => cl329 p10 hu
    let p12 := fun hu => cl718 hu
    let p13 := fun hu => cl185 hu p2
    let p14 := fun hu => cl231 hu p8
    let p15 := fun hu => cl515 p4 p7 a3 p11 p12 p13 hu p14
    cl170 p0 p3 p15
  have cl733 : col 10 = 1 → col 32 ≠ 2 → col 31 ≠ 1 → col 28 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl203 hu a0
    let p1 := fun hu => cl465 hu p0 a1
    let p2 := fun hu => cl721 hu
    let p3 := of_not_ne (fun hu => cl10 p2 p0 hu)
    let p4 := fun hu => cl210 p3 hu
    let p5 := of_not_ne (fun hu => cl74 p1 hu p4)
    let p6 := fun hu => cl338 p5 hu
    let p7 := fun hu => cl272 a0 hu
    let p8 := of_not_ne (fun hu => cl130 hu p7 a1)
    let p9 := fun hu => cl406 hu p8
    let p10 := of_not_ne (fun hu => cl126 p9 a2 hu)
    let p11 := fun hu => cl381 hu p10
    let p12 := of_not_ne (fun hu => cl102 hu p6 p11)
    let p13 := fun hu => cl382 p12 hu
    let p14 := fun hu => cl396 hu p10
    let p15 := of_not_ne (fun hu => cl114 a3 hu p14)
    let p16 := fun hu => cl398 p15 hu
    let p17 := fun hu => cl724 p0 p9 hu a4
    cl150 p13 p16 p17
  have cl734 : col 20 = 0 → col 41 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl358 a0 hu
    let p1 := of_not_ne (fun hu => cl166 p0 hu a1)
    let p2 := fun hu => cl371 hu p1
    let p3 := fun hu => cl723 hu
    let p4 := fun hu => cl441 hu
    let p5 := fun hu => cl443 hu
    let p6 := fun hu => cl431 p1 hu
    let p7 := of_not_ne (fun hu => cl170 p5 p6 hu)
    let p8 := fun hu => cl414 hu p7
    let p9 := fun hu => cl410 hu p1
    let p10 := fun hu => cl355 a0 hu
    let p11 := fun hu => cl733 hu p8 p9 p10 a2
    let p12 := of_not_ne (fun hu => cl42 p4 p11 hu)
    let p13 := fun hu => cl276 p12 hu
    let p14 := of_not_ne (fun hu => cl162 p3 hu p13)
    let p15 := fun hu => cl325 hu a0
    let p16 := of_not_ne (fun hu => cl698 hu p14 p15 p2)
    let p17 := fun hu => cl306 p16 hu
    let p18 := of_not_ne (fun hu => cl94 hu p2 p17)
    let p19 := fun hu => cl720 hu
    let p20 := fun hu => cl189 hu p16
    let p21 := of_not_ne (fun hu => cl2 p19 hu p20)
    let p22 := fun hu => cl185 p21 hu
    cl587 p18 a1 p22
  have cl735 : col 12 = 2 → col 16 ≠ 0 → col 27 ≠ 2 → col 21 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl722 hu
    let p1 := of_not_ne (fun hu => cl14 p0 hu a4)
    let p2 := fun hu => cl191 hu p1
    let p3 := fun hu => cl591 a0 a1 hu
    let p4 := of_not_ne (fun hu => cl6 hu p2 p3)
    let p5 := fun hu => cl285 a0 hu
    let p6 := of_not_ne (fun hu => cl66 a1 hu p5)
    let p7 := fun hu => cl317 p6 hu
    let p8 := of_not_ne (fun hu => cl110 hu p7 a2)
    let p9 := fun hu => cl391 p8 hu
    let p10 := fun hu => cl215 p1 hu
    cl669 p4 p5 p9 p7 a3 p10
  have cl736 : col 37 = 2 → col 23 = 1 → col 24 = 2 → col 41 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl667 a0 a3 hu a1)
    let p1 := fun hu => cl322 hu p0
    let p2 := fun hu => cl427 p0 hu
    let p3 := fun hu => cl363 hu a0
    let p4 := fun hu => cl559 p3 hu
    let p5 := of_not_ne (fun hu => cl174 p2 hu p4)
    let p6 := fun hu => cl293 hu p5
    let p7 := fun hu => cl390 hu a0
    let p8 := fun hu => cl735 hu p1 p7 p3 a4
    let p9 := of_not_ne (fun hu => cl50 hu p6 p8)
    let p10 := fun hu => cl286 p9 hu
    let p11 := fun hu => cl369 hu a2
    let p12 := of_not_ne (fun hu => cl90 p10 hu p11)
    let p13 := fun hu => cl722 hu
    let p14 := of_not_ne (fun hu => cl14 p13 hu a4)
    let p15 := fun hu => cl215 p14 hu
    let p16 := fun hu => cl726 hu p1 p12 a0 p15
    let p17 := fun hu => cl616 a1 p11 hu a4
    let p18 := of_not_ne (fun hu => cl6 p16 p17 hu)
    let p19 := fun hu => cl437 hu
    let p20 := fun hu => cl289 p9 hu
    let p21 := fun hu => cl375 a2 hu
    let p22 := of_not_ne (fun hu => cl106 p20 hu p21)
    let p23 := fun hu => cl227 hu p22
    let p24 := of_not_ne (fun hu => cl18 p19 p23 hu)
    cl195 p18 p24
  have cl737 : col 37 = 1 → col 10 = 2 → col 32 ≠ 2 → col 31 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl383 hu a0
    let p1 := fun hu => cl500 hu a3 p0 a2
    let p2 := fun hu => cl204 hu a1
    let p3 := fun hu => cl422 hu a0
    let p4 := fun hu => cl498 hu p1 p2 p3
    let p5 := fun hu => cl362 hu a0
    let p6 := fun hu => cl722 hu
    let p7 := of_not_ne (fun hu => cl14 p6 hu a4)
    let p8 := fun hu => cl218 p7 hu
    let p9 := fun hu => cl718 hu
    let p10 := fun hu => cl720 hu
    let p11 := fun hu => cl501 a4 p4 hu p5 p8 p9 p10
    let p12 := fun hu => cl453 hu
    let p13 := fun hu => cl723 hu
    let p14 := fun hu => cl276 a1 hu
    let p15 := of_not_ne (fun hu => cl162 p13 hu p14)
    let p16 := fun hu => cl377 hu p15
    let p17 := of_not_ne (fun hu => cl98 p12 p16 hu)
    let p18 := fun hu => cl375 p17 hu
    let p19 := of_not_ne (fun hu => cl106 hu p11 p18)
    let p20 := fun hu => cl289 hu p19
    let p21 := fun hu => cl721 hu
    let p22 := of_not_ne (fun hu => cl504 p2 p1 p3 hu p21)
    let p23 := fun hu => cl312 p22 hu
    let p24 := of_not_ne (fun hu => cl86 hu p5 p23)
    let p25 := fun hu => cl364 p24 hu
    let p26 := fun hu => cl389 hu a0
    let p27 := of_not_ne (fun hu => cl158 p25 p8 hu)
    let p28 := fun hu => cl417 hu p27
    let p29 := fun hu => cl604 hu p25 p26 p28
    let p30 := fun hu => cl393 hu p27
    let p31 := fun hu => cl735 hu p29 p30 p23 a4
    let p32 := of_not_ne (fun hu => cl50 p20 hu p31)
    let p33 := fun hu => cl293 p32 hu
    let p34 := fun hu => cl566 hu
    let p35 := of_not_ne (fun hu => cl174 hu p33 p34)
    let p36 := fun hu => cl427 hu p35
    let p37 := fun hu => cl425 a0 hu
    let p38 := fun hu => cl284 p32 hu
    let p39 := of_not_ne (fun hu => cl66 p29 p38 hu)
    let p40 := fun hu => cl324 p39 hu
    cl154 p36 p37 p40
  have cl738 : col 37 = 2 → col 40 = 1 → col 41 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl722 hu
    let p1 := of_not_ne (fun hu => cl14 p0 hu a3)
    let p2 := fun hu => cl215 p1 hu
    let p3 := fun hu => cl734 hu a2 p2
    let p4 := of_not_ne (fun hu => cl732 p3 hu a2 a3)
    let p5 := fun hu => cl359 p4 hu
    let p6 := of_not_ne (fun hu => cl166 hu p5 a2)
    let p7 := fun hu => cl230 hu p4
    let p8 := fun hu => cl453 hu
    let p9 := fun hu => cl377 hu a1
    let p10 := of_not_ne (fun hu => cl98 p8 p9 hu)
    let p11 := fun hu => cl736 a0 hu p10 a2 a3
    let p12 := of_not_ne (fun hu => cl705 p6 hu p7 p11)
    let p13 := fun hu => cl370 hu p6
    let p14 := of_not_ne (fun hu => cl727 a1 a0 p13 hu a3)
    cl72 p12 p14
  have cl739 : col 10 = 2 → col 32 ≠ 2 → col 41 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl721 hu
    let p1 := fun hu => cl204 hu a0
    let p2 := of_not_ne (fun hu => cl10 p0 hu p1)
    let p3 := fun hu => cl206 p2 hu
    let p4 := fun hu => cl734 hu a2 p3
    let p5 := of_not_ne (fun hu => cl732 p4 hu a2 a3)
    let p6 := fun hu => cl356 p5 hu
    let p7 := fun hu => cl497 hu p4 p6 a2
    let p8 := fun hu => cl737 hu a0 a1 p7 a3
    let p9 := fun hu => cl723 hu
    let p10 := fun hu => cl276 a0 hu
    let p11 := of_not_ne (fun hu => cl162 p9 hu p10)
    let p12 := fun hu => cl738 hu p11 a2 a3
    let p13 := of_not_ne (fun hu => cl150 hu p8 p12)
    let p14 := fun hu => cl397 hu p13
    let p15 := of_not_ne (fun hu => cl114 p14 p6 hu)
    let p16 := fun hu => cl396 p15 hu
    let p17 := of_not_ne (fun hu => cl126 p7 hu p16)
    let p18 := fun hu => cl209 p2 hu
    let p19 := of_not_ne (fun hu => cl549 p18 p8 p16 p14 p1 hu)
    cl407 p17 p19
  have cl740 : col 17 ≠ 0 → col 40 ≠ 1 → col 41 = 0 → col 17 ≠ 1 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl705 a2 a0 a4 hu)
    let p1 := fun hu => cl305 hu p0
    let p2 := fun hu => cl723 hu
    let p3 := of_not_ne (fun hu => cl162 p2 a1 hu)
    let p4 := fun hu => cl309 hu p3
    let p5 := of_not_ne (fun hu => cl58 hu p1 p4)
    let p6 := fun hu => cl619 hu a1 p4
    let p7 := of_not_ne (fun hu => cl70 a0 a3 hu)
    let p8 := fun hu => cl330 p7 hu
    let p9 := of_not_ne (fun hu => cl90 hu p6 p8)
    cl301 p5 p9
  have cl741 : col 37 = 0 → col 33 ≠ 2 → col 22 = 2 → col 17 ≠ 1 → col 39 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl424 a0 hu
    let p1 := of_not_ne (fun hu => cl625 a2 a3 hu p0)
    let p2 := fun hu => cl320 p1 hu
    let p3 := of_not_ne (fun hu => cl134 hu p2 a1)
    let p4 := fun hu => cl415 p3 hu
    let p5 := fun hu => cl388 hu a0
    let p6 := fun hu => cl317 p1 hu
    let p7 := of_not_ne (fun hu => cl110 p5 p6 hu)
    let p8 := fun hu => cl393 p7 hu
    cl158 p4 a4 p8
  have cl742 : col 10 = 1 → col 41 = 0 → col 31 ≠ 0 → col 17 ≠ 1 → col 5 ≠ 1 → col 3 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl275 a0 hu
    let p1 := of_not_ne (fun hu => cl740 hu p0 a1 a3 a4)
    let p2 := fun hu => cl334 p1 hu
    let p3 := fun hu => cl566 hu
    let p4 := of_not_ne (fun hu => cl174 p2 hu p3)
    let p5 := fun hu => cl293 hu p4
    let p6 := fun hu => cl328 p1 hu
    let p7 := fun hu => cl723 hu
    let p8 := of_not_ne (fun hu => cl162 p7 p0 hu)
    let p9 := fun hu => cl309 hu p8
    let p10 := fun hu => cl619 hu p0 p9
    let p11 := of_not_ne (fun hu => cl90 p6 p10 hu)
    let p12 := fun hu => cl288 hu p11
    let p13 := of_not_ne (fun hu => cl50 hu p5 p12)
    let p14 := fun hu => cl283 p13 hu
    let p15 := fun hu => cl218 a5 hu
    let p16 := fun hu => cl721 hu
    let p17 := fun hu => cl203 hu a0
    let p18 := of_not_ne (fun hu => cl10 p16 p17 hu)
    let p19 := fun hu => cl207 p18 hu
    let p20 := fun hu => cl15 hu a5
    let p21 := fun hu => cl289 p13 hu
    let p22 := fun hu => cl453 hu
    let p23 := fun hu => cl378 hu p8
    let p24 := of_not_ne (fun hu => cl98 p22 hu p23)
    let p25 := fun hu => cl374 p24 hu
    let p26 := of_not_ne (fun hu => cl106 p21 p25 hu)
    let p27 := fun hu => cl387 p26 hu
    let p28 := fun hu => cl741 hu p27 p11 a3 p15
    let p29 := fun hu => cl215 a5 hu
    let p30 := fun hu => cl724 p17 a2 hu p29
    let p31 := of_not_ne (fun hu => cl150 p28 hu p30)
    let p32 := fun hu => cl362 hu p31
    let p33 := fun hu => cl494 hu p19 p20 p32
    let p34 := of_not_ne (fun hu => cl158 hu p15 p33)
    let p35 := fun hu => cl415 hu p34
    let p36 := of_not_ne (fun hu => cl134 p35 hu p27)
    let p37 := fun hu => cl320 hu p36
    let p38 := fun hu => cl391 hu p34
    let p39 := fun hu => cl389 hu p31
    let p40 := of_not_ne (fun hu => cl110 p38 p39 hu)
    let p41 := fun hu => cl318 hu p40
    cl66 p14 p37 p41
  have cl743 : col 41 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl722 hu
    let p2 := of_not_ne (fun hu => cl14 p1 hu a1)
    let p3 := fun hu => cl215 p2 hu
    let p4 := fun hu => cl734 hu a0 p3
    let p5 := of_not_ne (fun hu => cl732 p4 hu a0 a1)
    let p6 := fun hu => cl359 p5 hu
    let p7 := of_not_ne (fun hu => cl166 hu p6 a0)
    let p8 := fun hu => cl356 p5 hu
    let p9 := fun hu => cl497 hu p4 p8 a0
    let p10 := fun hu => cl326 hu p5
    let p11 := fun hu => cl230 hu p5
    let p12 := fun hu => cl742 hu p7 p9 p10 p11 p2
    let p13 := of_not_ne (fun hu => cl42 p0 p12 hu)
    let p14 := fun hu => cl273 p13 hu
    cl739 p13 p14 a0 a1
  have cl744 : col 10 = 2 → col 5 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl443 hu
    let p1 := of_not_ne (fun hu => cl743 hu a2)
    let p2 := fun hu => cl432 p1 hu
    let p3 := of_not_ne (fun hu => cl170 p0 hu p2)
    let p4 := fun hu => cl413 hu p3
    let p5 := fun hu => cl273 a0 hu
    let p6 := of_not_ne (fun hu => cl130 hu p4 p5)
    let p7 := fun hu => cl411 hu p1
    let p8 := fun hu => cl721 hu
    let p9 := fun hu => cl204 hu a0
    let p10 := of_not_ne (fun hu => cl10 p8 hu p9)
    let p11 := fun hu => cl209 p10 hu
    let p12 := of_not_ne (fun hu => cl546 p6 p7 p11 hu)
    let p13 := fun hu => cl382 p12 hu
    let p14 := fun hu => cl406 hu p6
    let p15 := fun hu => cl737 hu a0 p5 p14 a2
    let p16 := of_not_ne (fun hu => cl150 p13 p15 hu)
    let p17 := fun hu => cl234 hu p16
    let p18 := of_not_ne (fun hu => cl22 hu a1 p17)
    let p19 := fun hu => cl235 p18 hu
    let p20 := fun hu => cl566 hu
    let p21 := of_not_ne (fun hu => cl174 p19 hu p20)
    let p22 := fun hu => cl428 hu p21
    let p23 := fun hu => cl426 p16 hu
    let p24 := of_not_ne (fun hu => cl154 hu p22 p23)
    let p25 := fun hu => cl322 hu p24
    let p26 := fun hu => cl293 hu p21
    let p27 := fun hu => cl390 hu p16
    let p28 := fun hu => cl206 p10 hu
    let p29 := fun hu => cl598 hu p9 p28 p13 p4
    let p30 := fun hu => cl735 hu p25 p27 p29 a2
    let p31 := of_not_ne (fun hu => cl50 hu p26 p30)
    let p32 := fun hu => cl286 p31 hu
    let p33 := fun hu => cl453 hu
    let p34 := fun hu => cl723 hu
    let p35 := fun hu => cl276 a0 hu
    let p36 := of_not_ne (fun hu => cl162 p34 hu p35)
    let p37 := fun hu => cl377 hu p36
    let p38 := of_not_ne (fun hu => cl98 p33 p37 hu)
    let p39 := fun hu => cl369 hu p38
    let p40 := of_not_ne (fun hu => cl90 p32 hu p39)
    let p41 := fun hu => cl726 hu p25 p40 p16 p28
    let p42 := fun hu => cl722 hu
    let p43 := of_not_ne (fun hu => cl14 p42 hu a2)
    let p44 := fun hu => cl191 hu p43
    let p45 := of_not_ne (fun hu => cl6 p41 p44 hu)
    let p46 := fun hu => cl437 hu
    let p47 := fun hu => cl289 p31 hu
    let p48 := fun hu => cl375 p38 hu
    let p49 := of_not_ne (fun hu => cl106 p47 hu p48)
    let p50 := fun hu => cl227 hu p49
    let p51 := of_not_ne (fun hu => cl18 p46 p50 hu)
    cl195 p45 p51
  have cl745 : col 14 = 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl720 hu
    let p1 := fun hu => cl188 hu a0
    let p2 := of_not_ne (fun hu => cl2 p0 p1 hu)
    let p3 := fun hu => cl305 a0 hu
    let p4 := of_not_ne (fun hu => cl679 a1 hu p3)
    cl186 p2 p4
  have cl747 : col 37 = 2 → col 2 ≠ 1 → col 28 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl399 hu a0
    let p1 := of_not_ne (fun hu => cl114 hu a2 p0)
    let p2 := of_not_ne (fun hu => cl724 a1 hu a0 a3)
    cl394 p1 p2
  have cl748 : col 20 = 1 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl326 hu a0
    let p1 := of_not_ne (fun hu => cl743 hu a1)
    let p2 := fun hu => cl745 hu p1
    let p3 := fun hu => cl723 hu
    let p4 := fun hu => cl441 hu
    let p5 := fun hu => cl230 hu a0
    let p6 := fun hu => cl744 hu p5 a1
    let p7 := of_not_ne (fun hu => cl42 p4 hu p6)
    let p8 := fun hu => cl275 p7 hu
    let p9 := of_not_ne (fun hu => cl162 p3 p8 hu)
    let p10 := fun hu => cl309 hu p9
    let p11 := of_not_ne (fun hu => cl58 hu p2 p10)
    let p12 := fun hu => cl301 p11 hu
    let p13 := fun hu => cl619 hu p8 p10
    let p14 := of_not_ne (fun hu => cl90 p12 p13 hu)
    let p15 := fun hu => cl330 hu p14
    let p16 := of_not_ne (fun hu => cl70 hu p0 p15)
    let p17 := fun hu => cl334 p16 hu
    let p18 := fun hu => cl566 hu
    let p19 := of_not_ne (fun hu => cl174 p17 hu p18)
    let p20 := fun hu => cl293 hu p19
    let p21 := fun hu => cl288 hu p14
    let p22 := of_not_ne (fun hu => cl50 hu p20 p21)
    let p23 := fun hu => cl283 p22 hu
    let p24 := fun hu => cl722 hu
    let p25 := of_not_ne (fun hu => cl14 p24 hu a1)
    let p26 := fun hu => cl218 p25 hu
    let p27 := fun hu => cl721 hu
    let p28 := fun hu => cl203 hu p7
    let p29 := of_not_ne (fun hu => cl10 p27 p28 hu)
    let p30 := fun hu => cl207 p29 hu
    let p31 := fun hu => cl289 p22 hu
    let p32 := fun hu => cl453 hu
    let p33 := fun hu => cl378 hu p9
    let p34 := of_not_ne (fun hu => cl98 p32 hu p33)
    let p35 := fun hu => cl374 p34 hu
    let p36 := of_not_ne (fun hu => cl106 p31 p35 hu)
    let p37 := fun hu => cl387 p36 hu
    let p38 := fun hu => cl741 hu p37 p14 p0 p26
    let p39 := fun hu => cl356 a0 hu
    let p40 := fun hu => cl215 p25 hu
    let p41 := fun hu => cl747 hu p28 p39 p40
    let p42 := of_not_ne (fun hu => cl150 p38 hu p41)
    let p43 := fun hu => cl362 hu p42
    let p44 := fun hu => cl494 hu p30 p24 p43
    let p45 := of_not_ne (fun hu => cl158 hu p26 p44)
    let p46 := fun hu => cl415 hu p45
    let p47 := of_not_ne (fun hu => cl134 p46 hu p37)
    let p48 := fun hu => cl320 hu p47
    let p49 := fun hu => cl391 hu p45
    let p50 := fun hu => cl389 hu p42
    let p51 := of_not_ne (fun hu => cl110 p49 p50 hu)
    let p52 := fun hu => cl318 hu p51
    cl66 p23 p48 p52
  have cl749 : col 0 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl2 hu a0 a1)
    let p1 := fun hu => cl181 p0 hu
    cl717 p1
  have cl750 : col 2 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl10 hu a0 a1)
    let p1 := fun hu => cl199 p0 hu
    cl717 p1
  have cl755 : col 10 ≠ 1 → col 10 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl42 hu a0 a1)
    cl441 p0
  have cl756 : col 24 ≠ 1 → col 24 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl98 hu a0 a1)
    let p1 := fun hu => cl277 hu p0
    cl451 p1
  have cl758 : col 40 ≠ 1 → col 40 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl162 hu a0 a1)
    let p1 := fun hu => cl256 hu p0
    cl717 p1
  have cl759 : col 42 ≠ 1 → col 42 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl170 hu a0 a1)
    cl443 p0
  have cl760 : col 43 ≠ 1 → col 43 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl174 a1 a0 hu)
    cl566 p0
  have cl767 : col 37 ≠ 1 → col 5 ≠ 2 → col 42 = 2 → col 39 ≠ 1 → col 40 ≠ 1 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl489 a5 a4 a0 a3 hu a2 a1)
    cl718 p0
  have cl770 : col 15 ≠ 2 → col 35 ≠ 1 → col 2 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl504 a2 a3 a1 a0 hu)
    cl721 p0
  have cl772 : col 39 = 1 → col 21 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl510 a0 a1 a2 hu)
    cl722 p0
  have cl775 : col 40 = 1 → col 2 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl523 a0 hu a1)
    cl719 p0
  have cl776 : col 39 ≠ 2 → col 27 ≠ 1 → col 37 = 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl540 a2 a1 a0 hu a3)
    cl722 p0
  have cl780 : col 40 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl748 hu a1
    let p1 := of_not_ne (fun hu => cl743 hu a1)
    let p2 := fun hu => cl360 hu p1
    let p3 := of_not_ne (fun hu => cl82 hu p0 p2)
    let p4 := fun hu => cl325 hu p3
    let p5 := fun hu => cl745 hu p1
    let p6 := of_not_ne (fun hu => cl758 a0 hu)
    let p7 := fun hu => cl309 hu p6
    let p8 := of_not_ne (fun hu => cl58 hu p5 p7)
    let p9 := fun hu => cl304 p8 hu
    let p10 := fun hu => cl372 hu p1
    let p11 := of_not_ne (fun hu => cl94 p9 hu p10)
    let p12 := fun hu => cl332 hu p11
    let p13 := fun hu => cl301 p8 hu
    let p14 := fun hu => cl619 hu a0 p7
    let p15 := of_not_ne (fun hu => cl90 p13 p14 hu)
    let p16 := fun hu => cl330 hu p15
    cl70 p4 p12 p16
  have cl781 : col 3 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl780 hu a0)
    let p1 := fun hu => cl275 hu p0
    let p2 := of_not_ne (fun hu => cl755 p1 hu)
    let p3 := of_not_ne (fun hu => cl744 p2 hu a0)
    let p4 := of_not_ne (fun hu => cl775 p0 hu)
    let p5 := fun hu => cl209 p4 hu
    let p6 := of_not_ne (fun hu => cl743 hu a0)
    let p7 := fun hu => cl411 hu p6
    let p8 := fun hu => cl748 hu a0
    let p9 := fun hu => cl360 hu p6
    let p10 := of_not_ne (fun hu => cl82 hu p8 p9)
    let p11 := fun hu => cl355 p10 hu
    let p12 := fun hu => cl13 p4 hu
    let p13 := fun hu => cl432 p6 hu
    let p14 := of_not_ne (fun hu => cl759 hu p13)
    let p15 := fun hu => cl413 hu p14
    let p16 := of_not_ne (fun hu => cl549 p5 hu p7 p11 p12 p15)
    cl233 p3 p16
  have cl782 : col 3 = 1 → False := fun a0 =>
    let p0 := fun hu => cl17 a0 hu
    cl781 p0
  have cl783 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl192 a0 hu
    cl781 p0
  have cl784 : col 15 = 2 → False := fun a0 =>
    let p0 := fun hu => cl216 hu a0
    cl781 p0
  have cl785 : col 39 = 2 → False := fun a0 =>
    let p0 := fun hu => cl219 hu a0
    cl781 p0
  have cl786 : col 37 = 1 → col 41 ≠ 1 → col 10 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl784 hu
    let p1 := fun hu => cl422 hu a0
    let p2 := fun hu => cl204 hu a2
    let p3 := of_not_ne (fun hu => cl770 p0 p1 p2 hu)
    let p4 := fun hu => cl383 hu a0
    let p5 := fun hu => cl273 a2 hu
    let p6 := of_not_ne (fun hu => cl500 p3 hu p4 p5)
    let p7 := fun hu => cl409 p6 hu
    let p8 := of_not_ne (fun hu => cl166 p7 a1 hu)
    let p9 := fun hu => cl340 p3 hu
    let p10 := of_not_ne (fun hu => cl130 p9 hu p5)
    let p11 := fun hu => cl413 p10 hu
    let p12 := of_not_ne (fun hu => cl759 p11 hu)
    cl432 p8 p12
  have cl787 : col 31 = 0 → col 37 = 0 → col 37 ≠ 1 → col 41 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl750 hu a4)
    let p1 := fun hu => cl209 p0 hu
    let p2 := fun hu => cl128 a0 hu
    let p3 := fun hu => cl394 hu a0
    let p4 := of_not_ne (fun hu => cl549 p1 a2 p2 p3 a4 hu)
    let p5 := fun hu => cl409 a0 hu
    let p6 := of_not_ne (fun hu => cl166 p5 a3 hu)
    let p7 := fun hu => cl432 p6 hu
    let p8 := of_not_ne (fun hu => cl759 hu p7)
    cl413 p4 p8
  have cl788 : col 37 = 0 → col 37 ≠ 1 → col 20 ≠ 2 → col 41 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl787 hu a0 a1 a3 a4
    let p1 := fun hu => cl397 hu a0
    let p2 := fun hu => cl574 hu a3 p0 a2
    let p3 := of_not_ne (fun hu => cl114 p1 p2 hu)
    let p4 := fun hu => cl396 p3 hu
    let p5 := of_not_ne (fun hu => cl126 p0 hu p4)
    let p6 := of_not_ne (fun hu => cl750 hu a4)
    let p7 := fun hu => cl209 p6 hu
    let p8 := of_not_ne (fun hu => cl549 p7 a1 p4 p1 a4 hu)
    cl407 p5 p8
  have cl789 : col 17 ≠ 0 → col 14 ≠ 2 → col 10 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl204 hu a2
    let p1 := of_not_ne (fun hu => cl750 hu p0)
    let p2 := fun hu => cl209 p1 hu
    let p3 := fun hu => cl276 a2 hu
    let p4 := of_not_ne (fun hu => cl758 hu p3)
    let p5 := of_not_ne (fun hu => cl698 a1 p4 a0 hu)
    let p6 := fun hu => cl371 p5 hu
    let p7 := fun hu => cl786 hu p6 a2
    let p8 := of_not_ne (fun hu => cl492 p4 a1 hu)
    let p9 := fun hu => cl329 hu p8
    let p10 := of_not_ne (fun hu => cl70 a0 p9 hu)
    let p11 := fun hu => cl327 p10 hu
    let p12 := fun hu => cl788 hu p7 p11 p6 p0
    let p13 := of_not_ne (fun hu => cl150 p12 p7 hu)
    let p14 := fun hu => cl785 hu
    let p15 := fun hu => cl206 p1 hu
    let p16 := of_not_ne (fun hu => cl776 p14 hu p13 p15)
    let p17 := fun hu => cl317 hu p16
    let p18 := fun hu => cl363 hu p13
    let p19 := fun hu => cl772 hu p18 p15
    let p20 := of_not_ne (fun hu => cl158 hu p19 p14)
    let p21 := fun hu => cl415 hu p20
    let p22 := of_not_ne (fun hu => cl725 p17 p21 hu p8)
    let p23 := fun hu => cl322 p22 hu
    let p24 := of_not_ne (fun hu => cl667 p13 hu p23 p5)
    let p25 := fun hu => cl411 hu p24
    let p26 := fun hu => cl432 p24 hu
    let p27 := of_not_ne (fun hu => cl759 hu p26)
    let p28 := fun hu => cl413 hu p27
    let p29 := of_not_ne (fun hu => cl549 p2 p7 p25 hu p0 p28)
    let p30 := fun hu => cl355 hu p29
    let p31 := fun hu => cl426 p13 hu
    let p32 := of_not_ne (fun hu => cl154 p23 hu p31)
    let p33 := fun hu => cl428 p32 hu
    let p34 := of_not_ne (fun hu => cl760 p33 hu)
    let p35 := fun hu => cl235 hu p34
    let p36 := fun hu => cl234 hu p13
    let p37 := of_not_ne (fun hu => cl22 p35 hu p36)
    let p38 := fun hu => cl230 p37 hu
    cl82 p30 p38 p11
  have cl790 : col 37 = 2 → col 38 ≠ 1 → col 22 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl363 hu a0
    let p1 := fun hu => cl772 hu p0 a3
    let p2 := fun hu => cl785 hu
    let p3 := of_not_ne (fun hu => cl158 hu p1 p2)
    let p4 := fun hu => cl415 hu p3
    let p5 := fun hu => cl426 a0 hu
    let p6 := of_not_ne (fun hu => cl154 hu a1 p5)
    let p7 := fun hu => cl322 hu p6
    let p8 := of_not_ne (fun hu => cl725 hu p4 p7 a2)
    let p9 := of_not_ne (fun hu => cl776 p2 hu a0 a3)
    cl317 p8 p9
  have cl791 : col 41 ≠ 1 → col 14 ≠ 2 → col 10 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl786 hu a0 a2
    let p1 := of_not_ne (fun hu => cl789 hu a1 a2)
    let p2 := fun hu => cl334 p1 hu
    let p3 := of_not_ne (fun hu => cl760 hu p2)
    let p4 := fun hu => cl428 hu p3
    let p5 := fun hu => cl276 a2 hu
    let p6 := of_not_ne (fun hu => cl758 hu p5)
    let p7 := of_not_ne (fun hu => cl492 p6 a1 hu)
    let p8 := fun hu => cl204 hu a2
    let p9 := of_not_ne (fun hu => cl750 hu p8)
    let p10 := fun hu => cl206 p9 hu
    let p11 := fun hu => cl790 hu p4 p7 p10
    let p12 := of_not_ne (fun hu => cl150 hu p0 p11)
    let p13 := fun hu => cl232 hu p12
    let p14 := fun hu => cl236 hu p3
    let p15 := of_not_ne (fun hu => cl22 p13 p14 hu)
    let p16 := of_not_ne (fun hu => cl788 p12 p0 hu a0 p8)
    cl231 p15 p16
  have cl792 : col 14 ≠ 2 → col 10 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl204 hu a1
    let p1 := of_not_ne (fun hu => cl750 hu p0)
    let p2 := fun hu => cl206 p1 hu
    let p3 := fun hu => cl784 hu
    let p4 := of_not_ne (fun hu => cl62 hu p2 p3)
    let p5 := of_not_ne (fun hu => cl789 hu a0 a1)
    let p6 := fun hu => cl331 p5 hu
    let p7 := of_not_ne (fun hu => cl791 hu a0 a1)
    let p8 := fun hu => cl371 hu p7
    let p9 := of_not_ne (fun hu => cl94 p6 p8 hu)
    let p10 := fun hu => cl169 p7 hu
    let p11 := fun hu => cl276 a1 hu
    let p12 := of_not_ne (fun hu => cl758 hu p11)
    let p13 := fun hu => cl661 p9 p10 p0 p12 p2 hu
    let p14 := fun hu => cl334 p5 hu
    let p15 := of_not_ne (fun hu => cl760 hu p14)
    let p16 := fun hu => cl428 hu p15
    let p17 := of_not_ne (fun hu => cl492 p12 a0 hu)
    let p18 := fun hu => cl790 hu p16 p17 p2
    let p19 := of_not_ne (fun hu => cl150 p13 hu p18)
    let p20 := fun hu => cl422 hu p19
    let p21 := of_not_ne (fun hu => cl498 p4 hu p0 p20)
    let p22 := fun hu => cl325 p5 hu
    let p23 := fun hu => cl398 hu p19
    let p24 := fun hu => cl497 hu p22 p23 p10
    let p25 := fun hu => cl383 hu p19
    let p26 := fun hu => cl273 a1 hu
    cl500 p21 p24 p25 p26
  have cl793 : col 37 = 1 → col 10 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl784 hu
    let p1 := fun hu => cl422 hu a0
    let p2 := fun hu => cl204 hu a1
    let p3 := of_not_ne (fun hu => cl770 p0 p1 p2 hu)
    let p4 := of_not_ne (fun hu => cl786 a0 hu a1)
    let p5 := fun hu => cl169 p4 hu
    let p6 := of_not_ne (fun hu => cl750 hu p2)
    let p7 := fun hu => cl206 p6 hu
    let p8 := fun hu => cl734 hu p5 p7
    let p9 := fun hu => cl398 hu a0
    let p10 := fun hu => cl497 hu p8 p9 p5
    let p11 := fun hu => cl383 hu a0
    let p12 := fun hu => cl273 a1 hu
    cl500 p3 p10 p11 p12
  have cl794 : col 41 = 1 → col 14 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl371 hu a0
    let p1 := fun hu => cl306 a1 hu
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl169 a0 hu
    let p4 := fun hu => cl189 hu a1
    let p5 := of_not_ne (fun hu => cl749 hu p4)
    let p6 := fun hu => cl185 p5 hu
    cl587 p2 p3 p6
  have cl795 : col 37 = 2 → col 41 ≠ 2 → col 10 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl785 hu
    let p1 := fun hu => cl204 hu a2
    let p2 := of_not_ne (fun hu => cl750 hu p1)
    let p3 := fun hu => cl206 p2 hu
    let p4 := of_not_ne (fun hu => cl776 p0 hu a0 p3)
    let p5 := fun hu => cl317 hu p4
    let p6 := fun hu => cl363 hu a0
    let p7 := fun hu => cl772 hu p6 p3
    let p8 := of_not_ne (fun hu => cl158 hu p7 p0)
    let p9 := fun hu => cl415 hu p8
    let p10 := of_not_ne (fun hu => cl792 hu a2)
    let p11 := fun hu => cl794 hu p10
    let p12 := of_not_ne (fun hu => cl166 hu p11 a1)
    let p13 := fun hu => cl370 hu p12
    let p14 := fun hu => cl306 p10 hu
    let p15 := of_not_ne (fun hu => cl94 p13 hu p14)
    let p16 := of_not_ne (fun hu => cl667 a0 a1 hu p15)
    let p17 := fun hu => cl322 hu p16
    let p18 := fun hu => cl725 p5 p9 p17 hu
    let p19 := fun hu => cl303 p10 hu
    let p20 := of_not_ne (fun hu => cl90 hu p18 p19)
    let p21 := fun hu => cl286 hu p20
    let p22 := fun hu => cl427 p16 hu
    let p23 := of_not_ne (fun hu => cl760 hu p22)
    let p24 := fun hu => cl293 hu p23
    let p25 := of_not_ne (fun hu => cl66 p17 p5 hu)
    let p26 := fun hu => cl285 hu p25
    cl50 p21 p24 p26
  have cl796 : col 41 ≠ 2 → col 10 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl793 hu a1
    let p1 := fun hu => cl795 hu a0 a1
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := of_not_ne (fun hu => cl792 hu a1)
    let p4 := fun hu => cl794 hu p3
    let p5 := of_not_ne (fun hu => cl166 hu p4 a0)
    let p6 := fun hu => cl358 hu p5
    let p7 := fun hu => cl204 hu a1
    let p8 := of_not_ne (fun hu => cl788 p2 p0 hu p4 p7)
    let p9 := fun hu => cl231 hu p8
    let p10 := of_not_ne (fun hu => cl467 p2 p6 hu p9)
    let p11 := fun hu => cl370 hu p5
    let p12 := fun hu => cl306 p3 hu
    let p13 := of_not_ne (fun hu => cl94 p11 hu p12)
    let p14 := fun hu => cl332 hu p13
    let p15 := fun hu => cl232 hu p2
    cl663 p10 a0 p4 p14 p11 p15
  have cl797 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl793 hu a0
    let p1 := of_not_ne (fun hu => cl796 hu a0)
    let p2 := fun hu => cl360 hu p1
    let p3 := of_not_ne (fun hu => cl792 hu a0)
    let p4 := fun hu => cl794 hu p3
    let p5 := fun hu => cl204 hu a0
    let p6 := fun hu => cl788 hu p0 p2 p4 p5
    let p7 := of_not_ne (fun hu => cl150 p6 p0 hu)
    let p8 := of_not_ne (fun hu => cl750 hu p5)
    let p9 := fun hu => cl209 p8 hu
    let p10 := fun hu => cl411 hu p1
    let p11 := fun hu => cl432 p1 hu
    let p12 := of_not_ne (fun hu => cl759 hu p11)
    let p13 := fun hu => cl413 hu p12
    let p14 := of_not_ne (fun hu => cl549 p9 p0 p10 hu p5 p13)
    let p15 := fun hu => cl355 hu p14
    let p16 := of_not_ne (fun hu => cl82 p15 hu p2)
    let p17 := fun hu => cl230 hu p16
    let p18 := fun hu => cl234 hu p7
    let p19 := of_not_ne (fun hu => cl22 hu p17 p18)
    let p20 := fun hu => cl235 p19 hu
    let p21 := of_not_ne (fun hu => cl760 hu p20)
    let p22 := fun hu => cl428 hu p21
    let p23 := fun hu => cl206 p8 hu
    let p24 := fun hu => cl790 p7 p22 hu p23
    let p25 := fun hu => cl303 p3 hu
    let p26 := of_not_ne (fun hu => cl90 hu p24 p25)
    let p27 := fun hu => cl286 hu p26
    let p28 := fun hu => cl293 hu p21
    let p29 := of_not_ne (fun hu => cl50 p27 p28 hu)
    let p30 := fun hu => cl426 p7 hu
    let p31 := of_not_ne (fun hu => cl154 hu p22 p30)
    let p32 := fun hu => cl322 hu p31
    let p33 := fun hu => cl785 hu
    let p34 := of_not_ne (fun hu => cl776 p33 hu p7 p23)
    let p35 := fun hu => cl317 hu p34
    let p36 := of_not_ne (fun hu => cl66 p32 p35 hu)
    cl285 p29 p36
  have cl798 : col 10 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl755 a0 hu)
    cl797 p0
  have cl799 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl203 a0 hu
    let p1 := of_not_ne (fun hu => cl755 p0 hu)
    cl797 p1
  have cl800 : col 32 = 1 → False := fun a0 =>
    let p0 := fun hu => cl272 hu a0
    let p1 := of_not_ne (fun hu => cl755 p0 hu)
    cl797 p1
  have cl801 : col 40 = 1 → False := fun a0 =>
    let p0 := fun hu => cl275 hu a0
    let p1 := of_not_ne (fun hu => cl755 p0 hu)
    cl797 p1
  have cl803 : col 40 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl758 hu a0)
    let p1 := of_not_ne (fun hu => cl775 p0 hu)
    cl799 p1
  have cl805 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl309 a0 hu
    let p1 := of_not_ne (fun hu => cl758 hu p0)
    let p2 := of_not_ne (fun hu => cl775 p1 hu)
    cl799 p2
  have cl806 : col 24 = 2 → False := fun a0 =>
    let p0 := fun hu => cl378 a0 hu
    let p1 := of_not_ne (fun hu => cl758 hu p0)
    let p2 := of_not_ne (fun hu => cl775 p1 hu)
    cl799 p2
  have cl807 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl368 a0 hu
    let p1 := of_not_ne (fun hu => cl756 p0 hu)
    cl806 p1
  have cl809 : col 26 = 1 → False := fun a0 =>
    let p0 := fun hu => cl374 hu a0
    let p1 := of_not_ne (fun hu => cl756 p0 hu)
    cl806 p1
  have cl810 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl745 hu a0
    let p1 := fun hu => cl805 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl304 p2 hu
    let p4 := fun hu => cl372 hu a0
    let p5 := of_not_ne (fun hu => cl94 p3 hu p4)
    let p6 := fun hu => cl332 hu p5
    let p7 := fun hu => cl301 p2 hu
    let p8 := fun hu => cl807 hu
    let p9 := of_not_ne (fun hu => cl90 p7 p8 hu)
    let p10 := fun hu => cl330 hu p9
    let p11 := of_not_ne (fun hu => cl70 hu p6 p10)
    let p12 := fun hu => cl334 p11 hu
    let p13 := of_not_ne (fun hu => cl760 hu p12)
    let p14 := fun hu => cl293 hu p13
    let p15 := fun hu => cl288 hu p9
    let p16 := of_not_ne (fun hu => cl50 hu p14 p15)
    let p17 := fun hu => cl289 p16 hu
    let p18 := fun hu => cl809 hu
    let p19 := of_not_ne (fun hu => cl106 p17 p18 hu)
    let p20 := fun hu => cl783 hu
    let p21 := of_not_ne (fun hu => cl638 p19 p14 hu p20)
    let p22 := fun hu => cl424 hu p21
    let p23 := fun hu => cl782 hu
    let p24 := fun hu => cl694 p14 p9 hu p23 p20
    let p25 := of_not_ne (fun hu => cl150 p22 p24 hu)
    let p26 := fun hu => cl799 hu
    let p27 := fun hu => cl325 p11 hu
    let p28 := fun hu => cl360 hu a0
    let p29 := of_not_ne (fun hu => cl82 p27 hu p28)
    let p30 := fun hu => cl356 p29 hu
    let p31 := of_not_ne (fun hu => cl747 p25 p26 p30 hu)
    let p32 := of_not_ne (fun hu => cl505 p19 p20 hu)
    let p33 := fun hu => cl416 p32 hu
    let p34 := fun hu => cl785 hu
    let p35 := of_not_ne (fun hu => cl158 hu p33 p34)
    let p36 := fun hu => cl364 hu p35
    let p37 := fun hu => cl363 hu p25
    let p38 := of_not_ne (fun hu => cl86 p36 hu p37)
    cl311 p31 p38
  have cl811 : col 23 = 1 → False := fun a0 =>
    let p0 := fun hu => cl332 hu a0
    let p1 := fun hu => cl305 hu a0
    let p2 := fun hu => cl805 hu
    let p3 := of_not_ne (fun hu => cl58 hu p1 p2)
    let p4 := fun hu => cl301 p3 hu
    let p5 := fun hu => cl807 hu
    let p6 := of_not_ne (fun hu => cl90 p4 p5 hu)
    let p7 := fun hu => cl330 hu p6
    let p8 := of_not_ne (fun hu => cl70 hu p0 p7)
    let p9 := fun hu => cl334 p8 hu
    let p10 := of_not_ne (fun hu => cl760 hu p9)
    let p11 := fun hu => cl293 hu p10
    let p12 := fun hu => cl288 hu p6
    let p13 := of_not_ne (fun hu => cl50 hu p11 p12)
    let p14 := fun hu => cl289 p13 hu
    let p15 := fun hu => cl809 hu
    let p16 := of_not_ne (fun hu => cl106 p14 p15 hu)
    let p17 := fun hu => cl783 hu
    let p18 := of_not_ne (fun hu => cl638 p16 p11 hu p17)
    let p19 := fun hu => cl424 hu p18
    let p20 := fun hu => cl782 hu
    let p21 := fun hu => cl694 p11 p6 hu p20 p17
    let p22 := of_not_ne (fun hu => cl150 p19 p21 hu)
    let p23 := fun hu => cl784 hu
    let p24 := of_not_ne (fun hu => cl505 p16 p17 hu)
    let p25 := fun hu => cl416 p24 hu
    let p26 := fun hu => cl785 hu
    let p27 := of_not_ne (fun hu => cl158 hu p25 p26)
    let p28 := fun hu => cl364 hu p27
    let p29 := fun hu => cl799 hu
    let p30 := of_not_ne (fun hu => cl457 p22 p23 p28 hu p29)
    let p31 := fun hu => cl371 a0 hu
    let p32 := fun hu => cl810 hu
    let p33 := of_not_ne (fun hu => cl166 hu p31 p32)
    let p34 := fun hu => cl409 hu p33
    let p35 := fun hu => cl384 hu p22
    cl683 p30 p34 p35 p29
  have cl812 : col 41 = 0 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl809 hu
    let p1 := fun hu => cl783 hu
    let p2 := fun hu => cl784 hu
    let p3 := fun hu => cl409 hu a0
    let p4 := fun hu => cl384 hu a1
    let p5 := fun hu => cl799 hu
    let p6 := fun hu => cl683 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => cl457 a1 p2 hu p6 p5)
    let p8 := fun hu => cl364 p7 hu
    let p9 := fun hu => cl785 hu
    let p10 := of_not_ne (fun hu => cl158 p8 hu p9)
    let p11 := fun hu => cl416 hu p10
    let p12 := fun hu => cl505 hu p1 p11
    let p13 := of_not_ne (fun hu => cl106 hu p0 p12)
    let p14 := fun hu => cl289 hu p13
    let p15 := fun hu => cl392 hu p10
    let p16 := fun hu => cl390 hu a1
    let p17 := of_not_ne (fun hu => cl110 hu p15 p16)
    let p18 := fun hu => cl316 hu p17
    let p19 := fun hu => cl385 p13 hu
    let p20 := of_not_ne (fun hu => cl134 p19 p11 hu)
    let p21 := fun hu => cl321 hu p20
    let p22 := of_not_ne (fun hu => cl66 p18 hu p21)
    let p23 := fun hu => cl284 hu p22
    let p24 := of_not_ne (fun hu => cl50 p14 p23 hu)
    let p25 := fun hu => cl288 p24 hu
    let p26 := fun hu => cl801 hu
    let p27 := fun hu => cl811 hu
    let p28 := fun hu => cl692 hu p25 p26 p27
    let p29 := of_not_ne (fun hu => cl705 a0 p28 hu p27)
    let p30 := fun hu => cl323 p22 hu
    let p31 := fun hu => cl426 a1 hu
    let p32 := of_not_ne (fun hu => cl154 hu p30 p31)
    let p33 := fun hu => cl427 p32 hu
    let p34 := of_not_ne (fun hu => cl760 hu p33)
    cl236 p29 p34
  have cl813 : col 37 = 2 → col 37 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl234 hu a0
    let p1 := fun hu => cl812 hu a0
    let p2 := fun hu => cl810 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl431 p3 hu
    let p5 := of_not_ne (fun hu => cl759 p4 hu)
    let p6 := fun hu => cl801 hu
    let p7 := of_not_ne (fun hu => cl803 hu)
    let p8 := of_not_ne (fun hu => cl767 a1 p0 p5 hu p6 p7)
    let p9 := fun hu => cl410 hu p3
    let p10 := fun hu => cl799 hu
    let p11 := fun hu => cl414 hu p5
    let p12 := of_not_ne (fun hu => cl464 p8 a1 hu p9 p10 p11)
    let p13 := fun hu => cl316 hu p12
    let p14 := fun hu => cl809 hu
    let p15 := fun hu => cl783 hu
    let p16 := fun hu => cl416 hu p8
    let p17 := fun hu => cl505 hu p15 p16
    let p18 := of_not_ne (fun hu => cl106 hu p14 p17)
    let p19 := fun hu => cl385 p18 hu
    let p20 := of_not_ne (fun hu => cl134 p19 p16 hu)
    let p21 := fun hu => cl321 hu p20
    let p22 := of_not_ne (fun hu => cl66 p13 hu p21)
    let p23 := fun hu => cl323 p22 hu
    let p24 := fun hu => cl426 a0 hu
    let p25 := of_not_ne (fun hu => cl154 hu p23 p24)
    let p26 := fun hu => cl427 p25 hu
    let p27 := of_not_ne (fun hu => cl760 hu p26)
    let p28 := fun hu => cl236 hu p27
    let p29 := of_not_ne (fun hu => cl22 hu p28 p0)
    let p30 := fun hu => cl359 hu p3
    let p31 := fun hu => cl289 hu p18
    let p32 := fun hu => cl284 hu p22
    let p33 := of_not_ne (fun hu => cl50 p31 p32 hu)
    let p34 := fun hu => cl288 p33 hu
    let p35 := fun hu => cl811 hu
    let p36 := fun hu => cl692 hu p34 p6 p35
    let p37 := of_not_ne (fun hu => cl701 hu p30 p36 p28)
    cl229 p29 p37
  have cl814 : col 41 = 1 → col 37 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl359 hu a0
    let p1 := fun hu => cl169 a0 hu
    let p2 := fun hu => cl659 hu p0 p1 a1
    let p3 := fun hu => cl410 hu a0
    let p4 := fun hu => cl397 hu a1
    let p5 := fun hu => cl621 a0 hu a1
    let p6 := fun hu => cl733 hu p2 p3 p4 p5
    let p7 := of_not_ne (fun hu => cl755 p6 hu)
    let p8 := of_not_ne (fun hu => cl792 hu p7)
    cl794 a0 p8
  have cl815 : col 31 ≠ 2 → col 37 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl814 hu a1
    let p1 := fun hu => cl810 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl370 hu p2
    let p4 := fun hu => cl811 hu
    let p5 := of_not_ne (fun hu => cl94 p3 p4 hu)
    let p6 := of_not_ne (fun hu => cl620 p2 hu p1 a0 a1)
    let p7 := fun hu => cl230 hu p6
    let p8 := of_not_ne (fun hu => cl705 p2 hu p7 p4)
    let p9 := fun hu => cl334 p8 hu
    let p10 := of_not_ne (fun hu => cl760 hu p9)
    let p11 := fun hu => cl293 hu p10
    let p12 := fun hu => cl801 hu
    let p13 := of_not_ne (fun hu => cl633 p5 hu p11 p12 a0 p0 a1)
    let p14 := fun hu => cl424 a1 hu
    let p15 := fun hu => cl783 hu
    cl638 p13 p11 p14 p15
  have cl816 : col 37 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl798 hu)
    let p1 := of_not_ne (fun hu => cl815 hu a0)
    let p2 := fun hu => cl408 p1 hu
    let p3 := fun hu => cl129 hu p1
    let p4 := fun hu => cl397 hu a0
    let p5 := fun hu => cl628 p1 hu a0
    cl733 p0 p2 p3 p4 p5
  have cl817 : col 37 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl816 hu
    let p1 := fun hu => cl813 hu a0
    cl150 p0 a0 p1
  have cl819 : col 5 = 1 → False := fun a0 =>
    let p0 := fun hu => cl233 a0 hu
    cl817 p0
  have cl823 : col 28 = 1 → False := fun a0 =>
    let p0 := fun hu => cl398 a0 hu
    cl817 p0
  have cl826 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl334 a0 hu
    let p1 := of_not_ne (fun hu => cl760 hu p0)
    let p2 := fun hu => cl293 hu p1
    let p3 := fun hu => cl328 a0 hu
    let p4 := fun hu => cl807 hu
    let p5 := of_not_ne (fun hu => cl90 p3 p4 hu)
    let p6 := of_not_ne (fun hu => cl817 hu)
    let p7 := fun hu => cl782 hu
    let p8 := fun hu => cl783 hu
    cl694 p2 p5 p6 p7 p8
  have cl827 : col 41 = 0 → False := fun a0 =>
    let p0 := fun hu => cl826 hu
    let p1 := fun hu => cl819 hu
    let p2 := fun hu => cl811 hu
    cl705 a0 p0 p1 p2
  have cl828 : col 41 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl827 hu
    let p1 := fun hu => cl810 hu
    cl166 p0 a0 p1
  have cl829 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl359 a0 hu
    cl828 p0
  have cl830 : col 31 = 1 → False := fun a0 =>
    let p0 := fun hu => cl410 a0 hu
    cl828 p0
  have cl831 : col 42 = 1 → False := fun a0 =>
    let p0 := fun hu => cl431 hu a0
    cl828 p0
  have cl832 : col 20 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl829 hu
    let p1 := fun hu => cl826 hu
    let p2 := fun hu => cl819 hu
    cl701 a0 p0 p1 p2
  have cl836 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl355 hu a0
    cl832 p0
  have cl839 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl414 a0 hu
    let p1 := of_not_ne (fun hu => cl759 hu p0)
    cl831 p1
  have cl841 : col 28 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl836 hu
    let p1 := fun hu => cl823 hu
    cl114 p0 p1 a0
  have cl844 : col 32 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl800 hu
    let p1 := fun hu => cl839 hu
    cl130 a0 p0 p1
  have cl845 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl406 a0 hu
    cl844 p0
  have cl846 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl396 hu a0
    cl841 p0
  have cl848 : False := 
    let p0 := fun hu => cl845 hu
    let p1 := fun hu => cl830 hu
    let p2 := fun hu => cl846 hu
    cl126 p0 p1 p2
  exact cl848
