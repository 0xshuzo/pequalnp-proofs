import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27477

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

end PEqualNP.Outside.L_lib_27477

open PEqualNP.Outside.L_lib_27477 in
theorem PEqualNP.Outside.L_lib_27477 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 14), (0, 21), (0, 35), (1, 13), (1, 25), (1, 28), (1, 34), (2, 9), (2, 19), (2, 37), (3, 5), (3, 20), (3, 28), (4, 11), (4, 22), (4, 37), (5, 8), (5, 15), (5, 21), (6, 11), (6, 20), (6, 22), (6, 23), (6, 29), (6, 32), (7, 8), (7, 9), (7, 13), (7, 34), (8, 24), (8, 36), (9, 12), (9, 16), (9, 31), (9, 36), (10, 26), (10, 27), (10, 38), (10, 39), (11, 17), (11, 18), (12, 13), (12, 37), (13, 33), (14, 28), (14, 30), (14, 34), (15, 20), (15, 23), (15, 24), (16, 31), (17, 25), (17, 37), (18, 20), (18, 25), (18, 28), (19, 27), (19, 36), (19, 38), (21, 27), (21, 36), (22, 26), (22, 39), (23, 30), (23, 39), (24, 30), (24, 34), (25, 33), (26, 37), (27, 35), (29, 32), (30, 35), (33, 37), (35, 39), (37, 38)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 6) (col0 29) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 14), (0, 21), (0, 35), (1, 13), (1, 25), (1, 28), (1, 34), (2, 9), (2, 19), (2, 37), (3, 5), (3, 20), (3, 28), (4, 11), (4, 22), (4, 37), (5, 8), (5, 15), (5, 21), (6, 11), (6, 20), (6, 22), (6, 23), (6, 29), (6, 32), (7, 8), (7, 9), (7, 13), (7, 34), (8, 24), (8, 36), (9, 12), (9, 16), (9, 31), (9, 36), (10, 26), (10, 27), (10, 38), (10, 39), (11, 17), (11, 18), (12, 13), (12, 37), (13, 33), (14, 28), (14, 30), (14, 34), (15, 20), (15, 23), (15, 24), (16, 31), (17, 25), (17, 37), (18, 20), (18, 25), (18, 28), (19, 27), (19, 36), (19, 38), (21, 27), (21, 36), (22, 26), (22, 39), (23, 30), (23, 39), (24, 30), (24, 34), (25, 33), (26, 37), (27, 35), (29, 32), (30, 35), (33, 37), (35, 39), (37, 38)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 6) (col0 29) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 6 = 0 := perm_left (col0 6) (col0 29)
  have cv0 : col 29 = 1 := perm_right (col0 6) (col0 29) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e26, h⟩ := peel h
  have ⟨e27, h⟩ := peel h
  have ⟨e28, h⟩ := peel h
  have ⟨e29, h⟩ := peel h
  have ⟨e30, h⟩ := peel h
  have ⟨e31, h⟩ := peel h
  have ⟨e32, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e72, h⟩ := peel h
  have ⟨e73, h⟩ := peel h
  have ⟨e74, h⟩ := peel h
  have e75 := (peel h).1
  have cl0 : col 6 ≠ 0 → False := fun h => h cu0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl3 : col 0 = 0 → col 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl7 : col 1 = 0 → col 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl12 : col 2 = 0 → col 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl15 : col 3 = 0 → col 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl21 : col 4 = 1 → col 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl24 : col 5 = 0 → col 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl25 : col 5 = 1 → col 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl32 : col 7 = 0 → col 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl39 : col 9 = 0 → col 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl40 : col 9 = 0 → col 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl41 : col 9 = 1 → col 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl51 : col 12 = 0 → col 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl56 : col 13 = 0 → col 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl59 : col 14 = 0 → col 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl60 : col 14 = 0 → col 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl61 : col 14 = 1 → col 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl63 : col 15 = 0 → col 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl73 : col 17 = 1 → col 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl77 : col 18 = 1 → col 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl80 : col 19 = 0 → col 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl81 : col 19 = 1 → col 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl87 : col 21 = 0 → col 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl88 : col 21 = 0 → col 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl89 : col 21 = 1 → col 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl104 : col 25 = 0 → col 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl111 : col 27 = 0 → col 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl116 : col 28 = 0 → col 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl123 : col 30 = 0 → col 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl137 : col 33 = 1 → col 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl139 : col 34 = 0 → col 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl141 : col 34 = 1 → col 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl145 : col 35 = 1 → col 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl147 : col 36 = 0 → col 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl148 : col 36 = 0 → col 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl149 : col 36 = 1 → col 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl152 : col 37 = 0 → col 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl155 : col 38 = 0 → col 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 0 = 0 → col 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl163 : col 0 = 1 → col 3 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl164 : col 0 = 2 → col 3 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl165 : col 0 = 0 → col 14 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl166 : col 0 = 1 → col 14 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl167 : col 0 = 2 → col 14 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl168 : col 0 = 0 → col 21 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl169 : col 0 = 1 → col 21 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl170 : col 0 = 2 → col 21 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl171 : col 0 = 0 → col 35 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl172 : col 0 = 1 → col 35 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl173 : col 0 = 2 → col 35 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl174 : col 1 = 0 → col 13 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl175 : col 1 = 1 → col 13 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl176 : col 1 = 2 → col 13 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl177 : col 1 = 0 → col 25 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl178 : col 1 = 1 → col 25 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl179 : col 1 = 2 → col 25 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl180 : col 1 = 0 → col 28 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl181 : col 1 = 1 → col 28 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl182 : col 1 = 2 → col 28 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl183 : col 1 = 0 → col 34 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl184 : col 1 = 1 → col 34 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl185 : col 1 = 2 → col 34 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl186 : col 2 = 0 → col 9 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl187 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl188 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl189 : col 2 = 0 → col 19 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl190 : col 2 = 1 → col 19 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl191 : col 2 = 2 → col 19 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl192 : col 2 = 0 → col 37 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl193 : col 2 = 1 → col 37 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl194 : col 2 = 2 → col 37 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl195 : col 3 = 0 → col 5 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl196 : col 3 = 1 → col 5 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl197 : col 3 = 2 → col 5 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl199 : col 3 = 1 → col 20 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl200 : col 3 = 2 → col 20 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl201 : col 3 = 0 → col 28 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl202 : col 3 = 1 → col 28 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl203 : col 3 = 2 → col 28 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl205 : col 4 = 1 → col 11 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl206 : col 4 = 2 → col 11 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl208 : col 4 = 1 → col 22 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl209 : col 4 = 2 → col 22 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl210 : col 4 = 0 → col 37 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl213 : col 5 = 0 → col 8 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl214 : col 5 = 1 → col 8 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl215 : col 5 = 2 → col 8 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl216 : col 5 = 0 → col 15 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl217 : col 5 = 1 → col 15 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl218 : col 5 = 2 → col 15 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl219 : col 5 = 0 → col 21 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl220 : col 5 = 1 → col 21 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl221 : col 5 = 2 → col 21 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl222 : col 6 = 0 → col 11 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl225 : col 6 = 0 → col 20 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl228 : col 6 = 0 → col 22 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl231 : col 6 = 0 → col 23 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl240 : col 7 = 0 → col 8 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl241 : col 7 = 1 → col 8 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl242 : col 7 = 2 → col 8 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl243 : col 7 = 0 → col 9 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl244 : col 7 = 1 → col 9 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl245 : col 7 = 2 → col 9 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl246 : col 7 = 0 → col 13 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl247 : col 7 = 1 → col 13 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl248 : col 7 = 2 → col 13 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl249 : col 7 = 0 → col 34 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl250 : col 7 = 1 → col 34 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl251 : col 7 = 2 → col 34 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl252 : col 8 = 0 → col 24 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl253 : col 8 = 1 → col 24 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl254 : col 8 = 2 → col 24 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl255 : col 8 = 0 → col 36 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl256 : col 8 = 1 → col 36 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl257 : col 8 = 2 → col 36 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl258 : col 9 = 0 → col 12 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl259 : col 9 = 1 → col 12 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl260 : col 9 = 2 → col 12 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl267 : col 9 = 0 → col 36 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl268 : col 9 = 1 → col 36 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl269 : col 9 = 2 → col 36 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl270 : col 10 = 0 → col 26 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl271 : col 10 = 1 → col 26 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl272 : col 10 = 2 → col 26 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl273 : col 10 = 0 → col 27 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl274 : col 10 = 1 → col 27 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl275 : col 10 = 2 → col 27 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl276 : col 10 = 0 → col 38 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl277 : col 10 = 1 → col 38 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl278 : col 10 = 2 → col 38 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl279 : col 10 = 0 → col 39 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl280 : col 10 = 1 → col 39 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl281 : col 10 = 2 → col 39 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl283 : col 11 = 1 → col 17 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl284 : col 11 = 2 → col 17 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl286 : col 11 = 1 → col 18 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl287 : col 11 = 2 → col 18 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl288 : col 12 = 0 → col 13 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl289 : col 12 = 1 → col 13 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl290 : col 12 = 2 → col 13 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl291 : col 12 = 0 → col 37 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl292 : col 12 = 1 → col 37 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl293 : col 12 = 2 → col 37 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl294 : col 13 = 0 → col 33 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl295 : col 13 = 1 → col 33 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl296 : col 13 = 2 → col 33 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl297 : col 14 = 0 → col 28 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl298 : col 14 = 1 → col 28 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl299 : col 14 = 2 → col 28 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl300 : col 14 = 0 → col 30 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl301 : col 14 = 1 → col 30 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl302 : col 14 = 2 → col 30 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl303 : col 14 = 0 → col 34 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl304 : col 14 = 1 → col 34 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl305 : col 14 = 2 → col 34 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl307 : col 15 = 1 → col 20 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl308 : col 15 = 2 → col 20 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl310 : col 15 = 1 → col 23 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl311 : col 15 = 2 → col 23 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl312 : col 15 = 0 → col 24 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl313 : col 15 = 1 → col 24 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl314 : col 15 = 2 → col 24 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl318 : col 17 = 0 → col 25 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl319 : col 17 = 1 → col 25 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl320 : col 17 = 2 → col 25 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl321 : col 17 = 0 → col 37 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl322 : col 17 = 1 → col 37 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl323 : col 17 = 2 → col 37 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl325 : col 18 = 1 → col 20 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl326 : col 18 = 2 → col 20 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl327 : col 18 = 0 → col 25 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl328 : col 18 = 1 → col 25 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl329 : col 18 = 2 → col 25 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl330 : col 18 = 0 → col 28 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl331 : col 18 = 1 → col 28 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl332 : col 18 = 2 → col 28 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl333 : col 19 = 0 → col 27 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl334 : col 19 = 1 → col 27 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl335 : col 19 = 2 → col 27 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl336 : col 19 = 0 → col 36 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl337 : col 19 = 1 → col 36 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl338 : col 19 = 2 → col 36 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl339 : col 19 = 0 → col 38 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl340 : col 19 = 1 → col 38 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl341 : col 19 = 2 → col 38 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl342 : col 21 = 0 → col 27 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl343 : col 21 = 1 → col 27 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl344 : col 21 = 2 → col 27 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl345 : col 21 = 0 → col 36 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl346 : col 21 = 1 → col 36 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl347 : col 21 = 2 → col 36 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl349 : col 22 = 1 → col 26 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl350 : col 22 = 2 → col 26 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl352 : col 22 = 1 → col 39 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl353 : col 22 = 2 → col 39 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl355 : col 23 = 1 → col 30 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl356 : col 23 = 2 → col 30 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl358 : col 23 = 1 → col 39 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl359 : col 23 = 2 → col 39 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl360 : col 24 = 0 → col 30 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl361 : col 24 = 1 → col 30 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl362 : col 24 = 2 → col 30 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl363 : col 24 = 0 → col 34 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl364 : col 24 = 1 → col 34 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl365 : col 24 = 2 → col 34 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl366 : col 25 = 0 → col 33 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl367 : col 25 = 1 → col 33 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl368 : col 25 = 2 → col 33 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl369 : col 26 = 0 → col 37 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl370 : col 26 = 1 → col 37 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl371 : col 26 = 2 → col 37 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl372 : col 27 = 0 → col 35 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl373 : col 27 = 1 → col 35 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl374 : col 27 = 2 → col 35 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl378 : col 30 = 0 → col 35 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl379 : col 30 = 1 → col 35 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl380 : col 30 = 2 → col 35 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl381 : col 33 = 0 → col 37 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl382 : col 33 = 1 → col 37 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl383 : col 33 = 2 → col 37 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl384 : col 35 = 0 → col 39 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl385 : col 35 = 1 → col 39 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl386 : col 35 = 2 → col 39 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl387 : col 37 = 0 → col 38 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl388 : col 37 = 1 → col 38 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl389 : col 37 = 2 → col 38 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl394 : col 11 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl222 p0 a0
  have cl395 : col 20 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl225 p0 a0
  have cl396 : col 22 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl228 p0 a0
  have cl397 : col 23 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl231 p0 a0
  have cl401 : col 8 = 1 → col 3 ≠ 2 → col 24 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl214 hu a0
    let p1 := fun hu => cl253 a0 hu
    let p2 := of_not_ne (fun hu => cl98 hu p1 a2)
    let p3 := fun hu => cl312 hu p2
    let p4 := of_not_ne (fun hu => cl62 p3 a3 hu)
    let p5 := fun hu => cl218 hu p4
    let p6 := of_not_ne (fun hu => cl22 hu p0 p5)
    let p7 := fun hu => cl195 hu p6
    let p8 := fun hu => cl395 hu
    let p9 := fun hu => cl308 p4 hu
    let p10 := of_not_ne (fun hu => cl82 p8 hu p9)
    let p11 := fun hu => cl199 hu p10
    cl14 p7 p11 a1
  have cl402 : col 28 = 2 → col 33 = 2 → col 34 = 2 → col 8 ≠ 2 → col 17 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl203 hu a0
    let p2 := fun hu => cl365 hu a2
    let p3 := fun hu => cl401 hu p1 p2 a5
    let p4 := of_not_ne (fun hu => cl34 hu p3 a3)
    let p5 := fun hu => cl240 hu p4
    let p6 := fun hu => cl251 hu a2
    let p7 := of_not_ne (fun hu => cl30 p5 hu p6)
    let p8 := fun hu => cl247 p7 hu
    let p9 := fun hu => cl296 hu a1
    let p10 := of_not_ne (fun hu => cl54 hu p8 p9)
    let p11 := fun hu => cl174 hu p10
    let p12 := fun hu => cl182 hu a0
    let p13 := of_not_ne (fun hu => cl6 p11 hu p12)
    let p14 := fun hu => cl178 p13 hu
    let p15 := fun hu => cl368 hu a1
    let p16 := of_not_ne (fun hu => cl102 hu p14 p15)
    let p17 := fun hu => cl327 hu p16
    let p18 := fun hu => cl332 hu a0
    let p19 := of_not_ne (fun hu => cl74 p17 hu p18)
    let p20 := fun hu => cl286 hu p19
    let p21 := fun hu => cl318 hu p16
    let p22 := of_not_ne (fun hu => cl70 p21 a4 hu)
    let p23 := fun hu => cl284 hu p22
    cl46 p0 p20 p23
  have cl403 : col 8 = 0 → col 28 ≠ 2 → col 25 ≠ 2 → col 13 ≠ 2 → col 34 = 2 → col 0 ≠ 1 → col 21 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl240 hu a0
    let p1 := fun hu => cl251 hu a4
    let p2 := of_not_ne (fun hu => cl30 p0 hu p1)
    let p3 := fun hu => cl247 p2 hu
    let p4 := of_not_ne (fun hu => cl54 hu p3 a3)
    let p5 := fun hu => cl174 hu p4
    let p6 := fun hu => cl185 hu a4
    let p7 := of_not_ne (fun hu => cl6 p5 hu p6)
    let p8 := fun hu => cl181 p7 hu
    let p9 := of_not_ne (fun hu => cl114 hu p8 a1)
    let p10 := fun hu => cl201 hu p9
    let p11 := fun hu => cl395 hu
    let p12 := fun hu => cl178 p7 hu
    let p13 := of_not_ne (fun hu => cl102 hu p12 a2)
    let p14 := fun hu => cl327 hu p13
    let p15 := fun hu => cl394 hu
    let p16 := fun hu => cl318 hu p13
    let p17 := of_not_ne (fun hu => cl70 p16 a7 hu)
    let p18 := fun hu => cl284 hu p17
    let p19 := of_not_ne (fun hu => cl46 p15 hu p18)
    let p20 := fun hu => cl286 p19 hu
    let p21 := of_not_ne (fun hu => cl74 p14 p20 hu)
    let p22 := fun hu => cl326 p21 hu
    let p23 := of_not_ne (fun hu => cl82 p11 hu p22)
    let p24 := fun hu => cl199 hu p23
    let p25 := of_not_ne (fun hu => cl14 p10 p24 hu)
    let p26 := fun hu => cl164 hu p25
    let p27 := of_not_ne (fun hu => cl2 hu a5 p26)
    let p28 := fun hu => cl168 p27 hu
    let p29 := fun hu => cl213 hu a0
    let p30 := fun hu => cl197 p25 hu
    let p31 := of_not_ne (fun hu => cl22 p29 hu p30)
    let p32 := fun hu => cl220 p31 hu
    cl86 p28 p32 a6
  have cl404 : col 33 = 2 → col 34 = 2 → col 0 ≠ 1 → col 36 = 2 → col 17 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl257 hu a3
    let p1 := fun hu => cl402 hu a0 a1 p0 a4 a5
    let p2 := fun hu => cl368 hu a0
    let p3 := fun hu => cl296 hu a0
    let p4 := fun hu => cl347 hu a3
    let p5 := fun hu => cl403 hu p1 p2 p3 a1 a2 p4 a4
    let p6 := of_not_ne (fun hu => cl34 p5 hu p0)
    let p7 := fun hu => cl241 hu p6
    let p8 := fun hu => cl251 hu a1
    let p9 := of_not_ne (fun hu => cl30 hu p7 p8)
    let p10 := fun hu => cl246 p9 hu
    let p11 := of_not_ne (fun hu => cl54 p10 hu p3)
    let p12 := fun hu => cl175 hu p11
    let p13 := fun hu => cl185 hu a1
    let p14 := of_not_ne (fun hu => cl6 hu p12 p13)
    let p15 := fun hu => cl180 p14 hu
    let p16 := fun hu => cl365 hu a1
    let p17 := of_not_ne (fun hu => cl401 p6 hu p16 a5)
    let p18 := fun hu => cl164 hu p17
    let p19 := of_not_ne (fun hu => cl2 hu a2 p18)
    let p20 := fun hu => cl165 p19 hu
    let p21 := fun hu => cl305 hu a1
    let p22 := of_not_ne (fun hu => cl58 p20 hu p21)
    let p23 := fun hu => cl298 p22 hu
    cl114 p15 p23 p1
  have cl405 : col 3 = 2 → col 28 ≠ 2 → col 25 ≠ 0 → col 14 ≠ 2 → col 1 ≠ 2 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl164 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a5 p0)
    let p2 := fun hu => cl165 p1 hu
    let p3 := of_not_ne (fun hu => cl58 p2 hu a3)
    let p4 := fun hu => cl298 p3 hu
    let p5 := of_not_ne (fun hu => cl114 hu p4 a1)
    let p6 := fun hu => cl180 hu p5
    let p7 := of_not_ne (fun hu => cl6 p6 hu a4)
    let p8 := fun hu => cl178 p7 hu
    let p9 := fun hu => cl330 hu p5
    let p10 := fun hu => cl395 hu
    let p11 := fun hu => cl200 a0 hu
    let p12 := of_not_ne (fun hu => cl82 p10 hu p11)
    let p13 := fun hu => cl325 hu p12
    let p14 := of_not_ne (fun hu => cl74 p9 p13 hu)
    let p15 := fun hu => cl329 p14 hu
    cl102 a2 p8 p15
  have cl406 : col 7 = 1 → col 13 ≠ 0 → col 9 ≠ 2 → col 12 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl244 a0 hu
    let p1 := of_not_ne (fun hu => cl38 hu p0 a2)
    let p2 := fun hu => cl258 p1 hu
    let p3 := fun hu => cl247 a0 hu
    let p4 := of_not_ne (fun hu => cl54 a1 p3 hu)
    let p5 := fun hu => cl290 hu p4
    cl50 p2 a3 p5
  have cl407 : col 34 = 2 → col 0 ≠ 1 → col 36 = 2 → col 37 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl382 hu a3
    let p1 := fun hu => cl322 hu a3
    let p2 := fun hu => cl404 hu a0 a1 a2 p1 a4
    let p3 := of_not_ne (fun hu => cl134 hu p0 p2)
    let p4 := fun hu => cl294 hu p3
    let p5 := fun hu => cl269 hu a2
    let p6 := fun hu => cl292 hu a3
    let p7 := fun hu => cl406 hu p4 p5 p6
    let p8 := fun hu => cl251 hu a0
    let p9 := of_not_ne (fun hu => cl30 hu p7 p8)
    let p10 := fun hu => cl240 p9 hu
    let p11 := fun hu => cl257 hu a2
    let p12 := of_not_ne (fun hu => cl34 p10 hu p11)
    let p13 := fun hu => cl365 hu a0
    let p14 := of_not_ne (fun hu => cl401 p12 hu p13 a4)
    let p15 := fun hu => cl366 hu p3
    let p16 := fun hu => cl305 hu a0
    let p17 := fun hu => cl185 hu a0
    let p18 := of_not_ne (fun hu => cl405 p14 hu p15 p16 p17 a1)
    cl203 p14 p18
  have cl408 : col 3 = 2 → col 14 ≠ 1 → col 24 ≠ 1 → col 5 ≠ 1 → col 0 ≠ 1 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl197 a0 hu
    let p1 := of_not_ne (fun hu => cl22 hu a3 p0)
    let p2 := fun hu => cl216 p1 hu
    let p3 := fun hu => cl310 hu a5
    let p4 := of_not_ne (fun hu => cl62 p2 p3 hu)
    let p5 := fun hu => cl314 p4 hu
    let p6 := of_not_ne (fun hu => cl98 hu a2 p5)
    let p7 := fun hu => cl355 a5 hu
    let p8 := fun hu => cl164 hu a0
    let p9 := of_not_ne (fun hu => cl2 hu a4 p8)
    let p10 := fun hu => cl165 p9 hu
    let p11 := of_not_ne (fun hu => cl58 p10 a1 hu)
    let p12 := fun hu => cl302 p11 hu
    let p13 := of_not_ne (fun hu => cl122 hu p7 p12)
    cl360 p6 p13
  have cl409 : col 28 = 0 → col 18 ≠ 2 → col 1 ≠ 1 → col 25 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl330 hu a0
    let p1 := of_not_ne (fun hu => cl74 p0 hu a1)
    let p2 := fun hu => cl328 p1 hu
    let p3 := fun hu => cl180 hu a0
    let p4 := of_not_ne (fun hu => cl6 p3 a2 hu)
    let p5 := fun hu => cl179 p4 hu
    cl102 a3 p2 p5
  have cl410 : col 7 = 0 → col 25 ≠ 0 → col 34 ≠ 2 → col 0 ≠ 1 → col 8 ≠ 2 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl355 a5 hu
    let p1 := fun hu => cl240 a0 hu
    let p2 := of_not_ne (fun hu => cl34 p1 hu a4)
    let p3 := fun hu => cl249 a0 hu
    let p4 := of_not_ne (fun hu => cl138 p3 hu a2)
    let p5 := fun hu => cl304 hu p4
    let p6 := fun hu => cl253 p2 hu
    let p7 := fun hu => cl214 hu p2
    let p8 := fun hu => cl408 hu p5 p6 p7 a3 a5
    let p9 := fun hu => cl310 hu a5
    let p10 := of_not_ne (fun hu => cl401 p2 p8 hu p9)
    let p11 := fun hu => cl362 p10 hu
    let p12 := of_not_ne (fun hu => cl122 hu p0 p11)
    let p13 := fun hu => cl300 hu p12
    let p14 := of_not_ne (fun hu => cl58 p13 p5 hu)
    let p15 := fun hu => cl167 hu p14
    let p16 := of_not_ne (fun hu => cl2 hu a3 p15)
    let p17 := fun hu => cl162 p16 hu
    let p18 := of_not_ne (fun hu => cl14 p17 hu p8)
    let p19 := fun hu => cl202 p18 hu
    let p20 := fun hu => cl299 p14 hu
    let p21 := of_not_ne (fun hu => cl114 hu p19 p20)
    let p22 := fun hu => cl395 hu
    let p23 := fun hu => cl199 p18 hu
    let p24 := of_not_ne (fun hu => cl82 p22 p23 hu)
    let p25 := fun hu => cl326 hu p24
    let p26 := fun hu => cl184 hu p4
    cl409 p21 p25 p26 a1
  have cl411 : col 28 = 0 → col 34 = 1 → col 1 ≠ 1 → col 25 ≠ 0 → col 0 ≠ 1 → col 21 ≠ 2 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl201 hu a0
    let p1 := fun hu => cl395 hu
    let p2 := of_not_ne (fun hu => cl409 a0 hu a2 a3)
    let p3 := fun hu => cl326 p2 hu
    let p4 := of_not_ne (fun hu => cl82 p1 hu p3)
    let p5 := fun hu => cl199 hu p4
    let p6 := of_not_ne (fun hu => cl14 p0 p5 hu)
    let p7 := fun hu => cl304 hu a1
    let p8 := fun hu => cl364 hu a1
    let p9 := fun hu => cl297 hu a0
    let p10 := of_not_ne (fun hu => cl58 p9 p7 hu)
    let p11 := fun hu => cl167 hu p10
    let p12 := of_not_ne (fun hu => cl2 hu a4 p11)
    let p13 := fun hu => cl168 p12 hu
    let p14 := of_not_ne (fun hu => cl86 p13 hu a5)
    let p15 := fun hu => cl220 hu p14
    cl408 p6 p7 p8 p15 a4 a6
  have cl412 : col 3 = 2 → col 34 = 1 → col 0 ≠ 1 → col 21 ≠ 2 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl164 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a2 p0)
    let p2 := fun hu => cl168 p1 hu
    let p3 := fun hu => cl304 hu a1
    let p4 := fun hu => cl364 hu a1
    let p5 := of_not_ne (fun hu => cl408 a0 p3 p4 hu a2 a4)
    let p6 := fun hu => cl220 p5 hu
    cl86 p2 p6 a3
  have cl413 : col 24 ≠ 2 → col 3 ≠ 2 → col 24 ≠ 1 → col 8 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl98 hu a2 a0)
    let p1 := fun hu => cl252 hu p0
    let p2 := fun hu => cl401 hu a1 a0 a4
    cl34 p1 p2 a3
  have cl414 : col 34 = 1 → col 1 ≠ 1 → col 25 ≠ 0 → col 0 ≠ 1 → col 36 = 2 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl355 a5 hu
    let p1 := fun hu => cl347 hu a4
    let p2 := fun hu => cl412 hu a0 a3 p1 a5
    let p3 := fun hu => cl364 hu a0
    let p4 := fun hu => cl257 hu a4
    let p5 := fun hu => cl310 hu a5
    let p6 := of_not_ne (fun hu => cl413 hu p2 p3 p4 p5)
    let p7 := fun hu => cl362 p6 hu
    let p8 := of_not_ne (fun hu => cl122 hu p0 p7)
    let p9 := fun hu => cl300 hu p8
    let p10 := fun hu => cl304 hu a0
    let p11 := of_not_ne (fun hu => cl58 p9 p10 hu)
    let p12 := fun hu => cl167 hu p11
    let p13 := of_not_ne (fun hu => cl2 hu a3 p12)
    let p14 := fun hu => cl162 p13 hu
    let p15 := fun hu => cl411 hu a0 a1 a2 a3 p1 a5
    let p16 := fun hu => cl299 p11 hu
    let p17 := of_not_ne (fun hu => cl114 p15 hu p16)
    let p18 := fun hu => cl202 hu p17
    cl14 p14 p18 p2
  have cl415 : col 3 = 1 → col 28 ≠ 2 → col 1 ≠ 1 → col 25 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl202 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a1)
    let p2 := fun hu => cl395 hu
    let p3 := fun hu => cl199 a0 hu
    let p4 := of_not_ne (fun hu => cl82 p2 p3 hu)
    let p5 := fun hu => cl326 hu p4
    cl409 p1 p5 a2 a3
  have cl416 : col 3 = 0 → col 28 ≠ 2 → col 14 ≠ 0 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl201 a0 hu
    let p1 := of_not_ne (fun hu => cl114 p0 hu a1)
    let p2 := fun hu => cl298 hu p1
    let p3 := fun hu => cl162 hu a0
    let p4 := of_not_ne (fun hu => cl2 p3 a3 hu)
    let p5 := fun hu => cl167 p4 hu
    cl58 a2 p2 p5
  have cl417 : col 33 = 0 → col 34 ≠ 2 → col 0 ≠ 1 → col 36 = 2 → col 12 ≠ 1 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl294 hu a0
    let p1 := fun hu => cl366 hu a0
    let p2 := fun hu => cl257 hu a3
    let p3 := fun hu => cl410 hu p1 a1 a2 p2 a5
    let p4 := fun hu => cl269 hu a3
    let p5 := fun hu => cl406 hu p0 p4 a4
    let p6 := of_not_ne (fun hu => cl30 p3 p5 hu)
    let p7 := fun hu => cl248 p6 hu
    let p8 := of_not_ne (fun hu => cl54 p0 hu p7)
    let p9 := fun hu => cl175 hu p8
    let p10 := fun hu => cl414 hu p9 p1 a2 a3 a5
    let p11 := of_not_ne (fun hu => cl138 hu p10 a1)
    let p12 := fun hu => cl363 hu p11
    let p13 := fun hu => cl183 hu p11
    let p14 := of_not_ne (fun hu => cl6 p13 p9 hu)
    let p15 := fun hu => cl182 p14 hu
    let p16 := fun hu => cl303 hu p11
    let p17 := fun hu => cl416 hu p15 p16 a2
    let p18 := fun hu => cl415 hu p15 p9 p1
    let p19 := of_not_ne (fun hu => cl14 p17 p18 hu)
    let p20 := fun hu => cl164 hu p19
    let p21 := of_not_ne (fun hu => cl2 hu a2 p20)
    let p22 := fun hu => cl168 p21 hu
    let p23 := fun hu => cl347 hu a3
    let p24 := of_not_ne (fun hu => cl86 p22 hu p23)
    let p25 := fun hu => cl220 hu p24
    let p26 := fun hu => cl197 p19 hu
    let p27 := of_not_ne (fun hu => cl22 hu p25 p26)
    let p28 := fun hu => cl213 p27 hu
    let p29 := of_not_ne (fun hu => cl34 p28 hu p2)
    let p30 := fun hu => cl253 p29 hu
    let p31 := fun hu => cl216 p27 hu
    let p32 := fun hu => cl310 hu a5
    let p33 := of_not_ne (fun hu => cl62 p31 p32 hu)
    let p34 := fun hu => cl314 p33 hu
    cl98 p12 p30 p34
  have cl418 : col 3 = 2 → col 34 ≠ 2 → col 0 ≠ 1 → col 36 = 2 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl347 hu a3
    let p1 := fun hu => cl412 a0 hu a2 p0 a4
    let p2 := of_not_ne (fun hu => cl138 hu p1 a1)
    let p3 := fun hu => cl363 hu p2
    let p4 := fun hu => cl164 hu a0
    let p5 := of_not_ne (fun hu => cl2 hu a2 p4)
    let p6 := fun hu => cl168 p5 hu
    let p7 := of_not_ne (fun hu => cl86 p6 hu p0)
    let p8 := fun hu => cl220 hu p7
    let p9 := fun hu => cl197 a0 hu
    let p10 := of_not_ne (fun hu => cl22 hu p8 p9)
    let p11 := fun hu => cl213 p10 hu
    let p12 := fun hu => cl257 hu a3
    let p13 := of_not_ne (fun hu => cl34 p11 hu p12)
    let p14 := fun hu => cl253 p13 hu
    let p15 := fun hu => cl216 p10 hu
    let p16 := fun hu => cl310 hu a4
    let p17 := of_not_ne (fun hu => cl62 p15 p16 hu)
    let p18 := fun hu => cl314 p17 hu
    cl98 p3 p14 p18
  have cl419 : col 18 = 1 → col 25 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl328 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu p0 a1)
    let p2 := fun hu => cl318 hu p1
    let p3 := fun hu => cl394 hu
    let p4 := fun hu => cl286 hu a0
    let p5 := of_not_ne (fun hu => cl46 p3 p4 hu)
    let p6 := fun hu => cl284 p5 hu
    cl70 p2 a2 p6
  have cl420 : col 3 = 1 → col 18 ≠ 1 → col 25 ≠ 2 → col 34 ≠ 2 → col 0 ≠ 1 → col 36 = 2 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl395 hu
    let p1 := fun hu => cl199 a0 hu
    let p2 := of_not_ne (fun hu => cl82 p0 p1 hu)
    let p3 := fun hu => cl326 hu p2
    let p4 := of_not_ne (fun hu => cl74 hu a1 p3)
    let p5 := fun hu => cl327 p4 hu
    let p6 := of_not_ne (fun hu => cl102 p5 hu a2)
    let p7 := fun hu => cl178 hu p6
    let p8 := fun hu => cl330 p4 hu
    let p9 := fun hu => cl202 a0 hu
    let p10 := of_not_ne (fun hu => cl114 p8 p9 hu)
    let p11 := fun hu => cl182 hu p10
    let p12 := of_not_ne (fun hu => cl6 hu p7 p11)
    let p13 := fun hu => cl414 hu p7 p5 a4 a5 a6
    let p14 := of_not_ne (fun hu => cl138 hu p13 a3)
    cl183 p12 p14
  have cl421 : col 25 ≠ 0 → col 3 = 0 → col 25 ≠ 2 → col 34 ≠ 2 → col 0 ≠ 1 → col 36 = 2 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl102 a0 hu a2)
    let p1 := fun hu => cl178 hu p0
    let p2 := fun hu => cl414 hu p1 a0 a4 a5 a6
    let p3 := of_not_ne (fun hu => cl138 hu p2 a3)
    let p4 := fun hu => cl183 hu p3
    let p5 := of_not_ne (fun hu => cl6 p4 p1 hu)
    let p6 := fun hu => cl303 hu p3
    let p7 := of_not_ne (fun hu => cl416 a1 hu p6 a4)
    cl182 p5 p7
  have cl422 : col 0 ≠ 1 → col 36 = 2 → col 37 = 1 → col 23 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl310 hu a3
    let p1 := fun hu => cl407 hu a0 a1 a2 p0
    let p2 := fun hu => cl292 hu a2
    let p3 := fun hu => cl417 hu p1 a0 a1 p2 a3
    let p4 := fun hu => cl382 hu a2
    let p5 := of_not_ne (fun hu => cl134 p3 p4 hu)
    let p6 := fun hu => cl368 hu p5
    let p7 := fun hu => cl322 hu a2
    let p8 := fun hu => cl419 hu p6 p7
    let p9 := fun hu => cl420 hu p8 p6 p1 a0 a1 a3
    let p10 := fun hu => cl418 hu p1 a0 a1 a3
    let p11 := of_not_ne (fun hu => cl14 hu p9 p10)
    let p12 := of_not_ne (fun hu => cl421 hu p11 p6 p1 a0 a1 a3)
    let p13 := fun hu => cl327 hu p12
    let p14 := of_not_ne (fun hu => cl74 p13 p8 hu)
    let p15 := fun hu => cl332 p14 hu
    let p16 := of_not_ne (fun hu => cl416 p11 p15 hu a0)
    let p17 := fun hu => cl300 p16 hu
    let p18 := fun hu => cl355 a3 hu
    let p19 := of_not_ne (fun hu => cl122 p17 p18 hu)
    let p20 := fun hu => cl362 hu p19
    let p21 := fun hu => cl303 p16 hu
    let p22 := of_not_ne (fun hu => cl138 p21 hu p1)
    let p23 := fun hu => cl364 hu p22
    let p24 := fun hu => cl257 hu a1
    cl413 p20 p10 p23 p24 p0
  have cl423 : col 24 ≠ 1 → col 24 ≠ 2 → col 5 ≠ 0 → col 8 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl98 hu a0 a1)
    let p1 := fun hu => cl252 hu p0
    let p2 := of_not_ne (fun hu => cl34 p1 hu a3)
    let p3 := fun hu => cl214 hu p2
    let p4 := of_not_ne (fun hu => cl413 a1 hu a0 a3 a4)
    let p5 := fun hu => cl197 p4 hu
    cl22 a2 p3 p5
  have cl424 : col 36 = 2 → col 37 = 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl397 hu
    let p1 := fun hu => cl359 hu a2
    let p2 := of_not_ne (fun hu => cl94 p0 hu p1)
    let p3 := of_not_ne (fun hu => cl422 hu a0 a1 p2)
    let p4 := fun hu => cl166 p3 hu
    let p5 := fun hu => cl172 p3 hu
    let p6 := fun hu => cl386 hu a2
    let p7 := of_not_ne (fun hu => cl142 hu p5 p6)
    let p8 := fun hu => cl378 hu p7
    let p9 := fun hu => cl355 p2 hu
    let p10 := of_not_ne (fun hu => cl122 p8 p9 hu)
    let p11 := fun hu => cl302 hu p10
    let p12 := of_not_ne (fun hu => cl58 hu p4 p11)
    let p13 := fun hu => cl297 p12 hu
    let p14 := fun hu => cl362 hu p10
    let p15 := fun hu => cl169 p3 hu
    let p16 := fun hu => cl347 hu a0
    let p17 := of_not_ne (fun hu => cl86 hu p15 p16)
    let p18 := fun hu => cl219 hu p17
    let p19 := fun hu => cl257 hu a0
    let p20 := fun hu => cl310 hu p2
    let p21 := of_not_ne (fun hu => cl423 hu p14 p18 p19 p20)
    let p22 := fun hu => cl253 hu p21
    let p23 := of_not_ne (fun hu => cl34 hu p22 p19)
    let p24 := fun hu => cl240 hu p23
    let p25 := fun hu => cl303 p12 hu
    let p26 := fun hu => cl364 p21 hu
    let p27 := of_not_ne (fun hu => cl138 p25 p26 hu)
    let p28 := fun hu => cl251 hu p27
    let p29 := of_not_ne (fun hu => cl30 p24 hu p28)
    let p30 := fun hu => cl269 hu a0
    let p31 := fun hu => cl292 hu a1
    let p32 := of_not_ne (fun hu => cl406 p29 hu p30 p31)
    let p33 := fun hu => cl174 hu p32
    let p34 := fun hu => cl185 hu p27
    let p35 := of_not_ne (fun hu => cl6 p33 hu p34)
    let p36 := fun hu => cl181 p35 hu
    let p37 := fun hu => cl294 p32 hu
    let p38 := fun hu => cl382 hu a1
    let p39 := of_not_ne (fun hu => cl134 p37 p38 hu)
    let p40 := fun hu => cl322 hu a1
    let p41 := fun hu => cl402 hu p39 p27 p19 p40 p20
    cl114 p13 p36 p41
  have cl425 : col 14 = 0 → col 33 = 2 → col 9 ≠ 2 → col 7 ≠ 0 → col 8 ≠ 2 → col 34 ≠ 1 → col 37 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl297 a0 hu
    let p1 := fun hu => cl303 a0 hu
    let p2 := of_not_ne (fun hu => cl138 p1 a5 hu)
    let p3 := fun hu => cl322 hu a6
    let p4 := fun hu => cl402 hu a1 p2 a4 p3 a7
    let p5 := of_not_ne (fun hu => cl114 p0 hu p4)
    let p6 := fun hu => cl181 hu p5
    let p7 := fun hu => cl185 hu p2
    let p8 := of_not_ne (fun hu => cl6 hu p6 p7)
    let p9 := fun hu => cl251 hu p2
    let p10 := of_not_ne (fun hu => cl30 a3 hu p9)
    let p11 := fun hu => cl292 hu a6
    let p12 := of_not_ne (fun hu => cl406 p10 hu a2 p11)
    cl174 p8 p12
  have cl426 : col 34 = 2 → col 0 ≠ 1 → col 33 = 2 → col 21 ≠ 2 → col 13 ≠ 2 → col 8 = 0 → col 8 ≠ 2 → col 17 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl402 hu a2 a0 a6 a7 a8
    let p1 := fun hu => cl368 hu a2
    cl403 a5 p0 p1 a4 a0 a1 a3 a7
  have cl427 : col 28 = 2 → col 1 ≠ 0 → col 18 ≠ 1 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl332 hu a0
    let p1 := of_not_ne (fun hu => cl74 hu a2 p0)
    let p2 := fun hu => cl327 p1 hu
    let p3 := fun hu => cl182 hu a0
    let p4 := of_not_ne (fun hu => cl6 a1 hu p3)
    let p5 := fun hu => cl178 p4 hu
    cl102 p2 p5 a3
  have cl428 : col 33 = 2 → col 21 = 0 → col 14 ≠ 2 → col 13 ≠ 2 → col 9 ≠ 2 → col 8 = 0 → col 8 ≠ 2 → col 34 ≠ 1 → col 37 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl395 hu
    let p1 := fun hu => cl240 hu a5
    let p2 := fun hu => cl425 hu a0 a4 p1 a6 a7 a8 a9
    let p3 := of_not_ne (fun hu => cl58 p2 hu a2)
    let p4 := fun hu => cl298 p3 hu
    let p5 := fun hu => cl166 hu p3
    let p6 := fun hu => cl88 a1 hu
    let p7 := fun hu => cl322 hu a8
    let p8 := fun hu => cl426 hu p5 a0 p6 a3 a5 a6 p7 a9
    let p9 := of_not_ne (fun hu => cl138 hu a7 p8)
    let p10 := fun hu => cl183 hu p9
    let p11 := fun hu => cl368 hu a0
    let p12 := fun hu => cl419 hu p11 p7
    let p13 := fun hu => cl427 hu p10 p12 p11
    let p14 := of_not_ne (fun hu => cl114 hu p4 p13)
    let p15 := fun hu => cl201 hu p14
    let p16 := fun hu => cl168 hu a1
    let p17 := of_not_ne (fun hu => cl2 p16 p5 hu)
    let p18 := fun hu => cl164 p17 hu
    let p19 := of_not_ne (fun hu => cl14 p15 hu p18)
    let p20 := fun hu => cl199 p19 hu
    let p21 := fun hu => cl330 hu p14
    let p22 := of_not_ne (fun hu => cl74 p21 p12 hu)
    let p23 := fun hu => cl326 p22 hu
    cl82 p0 p20 p23
  have cl429 : col 21 = 0 → col 14 ≠ 2 → col 13 ≠ 2 → col 9 ≠ 2 → col 8 = 0 → col 8 ≠ 2 → col 34 ≠ 1 → col 37 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl168 hu a0
    let p1 := fun hu => cl240 hu a4
    let p2 := fun hu => cl382 hu a7
    let p3 := fun hu => cl428 hu a0 a1 a2 a3 a4 a5 a6 a7 a8
    let p4 := of_not_ne (fun hu => cl134 hu p2 p3)
    let p5 := fun hu => cl294 hu p4
    let p6 := fun hu => cl292 hu a7
    let p7 := fun hu => cl406 hu p5 a3 p6
    let p8 := of_not_ne (fun hu => cl30 p1 p7 hu)
    let p9 := fun hu => cl251 p8 hu
    let p10 := of_not_ne (fun hu => cl138 hu a6 p9)
    let p11 := fun hu => cl303 hu p10
    let p12 := of_not_ne (fun hu => cl58 p11 hu a1)
    let p13 := fun hu => cl166 hu p12
    let p14 := of_not_ne (fun hu => cl2 p0 p13 hu)
    let p15 := fun hu => cl183 hu p10
    let p16 := of_not_ne (fun hu => cl54 p5 hu a2)
    let p17 := fun hu => cl175 hu p16
    let p18 := of_not_ne (fun hu => cl6 p15 p17 hu)
    let p19 := fun hu => cl182 p18 hu
    let p20 := fun hu => cl416 hu p19 p11 p13
    let p21 := fun hu => cl366 hu p4
    let p22 := fun hu => cl415 hu p19 p17 p21
    let p23 := of_not_ne (fun hu => cl14 p20 p22 hu)
    cl164 p14 p23
  have cl430 : col 14 = 0 → col 9 ≠ 2 → col 7 ≠ 0 → col 8 ≠ 2 → col 34 ≠ 1 → col 37 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl382 hu a5
    let p1 := fun hu => cl425 a0 hu a1 a2 a3 a4 a5 a6
    let p2 := of_not_ne (fun hu => cl134 hu p0 p1)
    let p3 := fun hu => cl294 hu p2
    let p4 := fun hu => cl292 hu a5
    let p5 := fun hu => cl406 hu p3 a1 p4
    let p6 := fun hu => cl303 a0 hu
    let p7 := of_not_ne (fun hu => cl138 p6 a4 hu)
    let p8 := fun hu => cl251 hu p7
    cl30 a2 p5 p8
  have cl431 : col 14 = 2 → col 27 ≠ 0 → col 21 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl397 hu
    let p1 := fun hu => cl359 hu a3
    let p2 := of_not_ne (fun hu => cl94 p0 hu p1)
    let p3 := fun hu => cl355 p2 hu
    let p4 := fun hu => cl302 a0 hu
    let p5 := of_not_ne (fun hu => cl122 hu p3 p4)
    let p6 := fun hu => cl378 p5 hu
    let p7 := fun hu => cl386 hu a3
    let p8 := of_not_ne (fun hu => cl142 p6 hu p7)
    let p9 := fun hu => cl172 hu p8
    let p10 := fun hu => cl167 hu a0
    let p11 := of_not_ne (fun hu => cl2 hu p9 p10)
    let p12 := fun hu => cl168 p11 hu
    let p13 := fun hu => cl373 hu p8
    let p14 := of_not_ne (fun hu => cl110 a1 p13 hu)
    let p15 := fun hu => cl344 hu p14
    cl86 p12 a2 p15
  have cl432 : col 8 ≠ 2 → col 8 ≠ 1 → col 34 ≠ 1 → col 37 = 1 → col 19 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl34 hu a1 a0)
    let p1 := fun hu => cl255 p0 hu
    let p2 := fun hu => cl424 hu a3 a5
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl337 hu p3
    let p5 := of_not_ne (fun hu => cl78 hu p4 a4)
    let p6 := fun hu => cl189 hu p5
    let p7 := fun hu => cl193 hu a3
    let p8 := of_not_ne (fun hu => cl10 p6 p7 hu)
    let p9 := fun hu => cl188 p8 hu
    let p10 := fun hu => cl240 hu p0
    let p11 := fun hu => cl397 hu
    let p12 := fun hu => cl359 hu a5
    let p13 := of_not_ne (fun hu => cl94 p11 hu p12)
    let p14 := fun hu => cl310 hu p13
    let p15 := fun hu => cl430 hu p9 p10 a0 a2 a3 p14
    let p16 := fun hu => cl333 p5 hu
    let p17 := fun hu => cl346 hu p3
    let p18 := fun hu => cl431 hu p16 p17 a5
    let p19 := of_not_ne (fun hu => cl58 p15 hu p18)
    let p20 := fun hu => cl166 hu p19
    let p21 := fun hu => cl268 hu p3
    let p22 := of_not_ne (fun hu => cl38 hu p21 p9)
    let p23 := fun hu => cl258 p22 hu
    let p24 := fun hu => cl292 hu a3
    let p25 := of_not_ne (fun hu => cl50 p23 p24 hu)
    let p26 := fun hu => cl290 p25 hu
    let p27 := fun hu => cl429 hu p18 p26 p9 p0 a0 a2 a3 p14
    let p28 := of_not_ne (fun hu => cl86 p27 p17 hu)
    let p29 := fun hu => cl170 hu p28
    let p30 := of_not_ne (fun hu => cl2 hu p20 p29)
    let p31 := fun hu => cl171 p30 hu
    let p32 := fun hu => cl344 p28 hu
    let p33 := of_not_ne (fun hu => cl110 p16 hu p32)
    let p34 := fun hu => cl373 p33 hu
    let p35 := fun hu => cl386 hu a5
    cl142 p31 p34 p35
  have cl433 : col 3 = 1 → col 5 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl196 a0 hu
    let p1 := of_not_ne (fun hu => cl22 hu p0 a1)
    let p2 := fun hu => cl216 p1 hu
    let p3 := fun hu => cl395 hu
    let p4 := fun hu => cl199 a0 hu
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    let p6 := fun hu => cl308 hu p5
    cl62 p2 a2 p6
  have cl434 : col 13 = 2 → col 3 = 2 → col 14 = 1 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl203 a1 hu
    let p1 := fun hu => cl61 a2 hu
    let p2 := fun hu => cl176 hu a0
    let p3 := fun hu => cl166 hu a2
    let p4 := of_not_ne (fun hu => cl405 a1 p0 hu p1 p2 p3)
    let p5 := fun hu => cl296 a0 hu
    let p6 := of_not_ne (fun hu => cl134 hu a3 p5)
    cl366 p4 p6
  have cl435 : col 33 = 0 → col 13 ≠ 2 → col 3 = 2 → col 14 = 1 → col 7 ≠ 2 → col 34 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl294 hu a0
    let p1 := of_not_ne (fun hu => cl54 p0 hu a1)
    let p2 := fun hu => cl247 hu p1
    let p3 := of_not_ne (fun hu => cl30 hu p2 a4)
    let p4 := fun hu => cl203 a2 hu
    let p5 := fun hu => cl366 hu a0
    let p6 := fun hu => cl61 a3 hu
    let p7 := fun hu => cl166 hu a3
    let p8 := of_not_ne (fun hu => cl405 a2 p4 p5 p6 hu p7)
    let p9 := fun hu => cl185 p8 hu
    let p10 := of_not_ne (fun hu => cl138 hu a5 p9)
    cl249 p3 p10
  have cl436 : col 13 = 1 → col 1 ≠ 0 → col 7 ≠ 2 → col 34 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl247 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu p0 a2)
    let p2 := fun hu => cl249 p1 hu
    let p3 := fun hu => cl175 hu a0
    let p4 := of_not_ne (fun hu => cl6 a1 p3 hu)
    let p5 := fun hu => cl185 p4 hu
    cl138 p2 a3 p5
  have cl437 : col 0 = 0 → col 21 ≠ 0 → col 14 = 1 → col 3 ≠ 1 → col 7 ≠ 2 → col 34 ≠ 1 → col 36 ≠ 2 → col 33 ≠ 1 → col 12 ≠ 1 → col 19 ≠ 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl298 a2 hu
    let p1 := fun hu => cl162 a0 hu
    let p2 := of_not_ne (fun hu => cl14 p1 a3 hu)
    let p3 := fun hu => cl203 p2 hu
    let p4 := of_not_ne (fun hu => cl114 hu p0 p3)
    let p5 := fun hu => cl180 hu p4
    let p6 := fun hu => cl436 hu p5 a4 a5
    let p7 := fun hu => cl434 hu p2 a2 a7
    let p8 := of_not_ne (fun hu => cl54 hu p6 p7)
    let p9 := fun hu => cl246 hu p8
    let p10 := of_not_ne (fun hu => cl30 p9 hu a4)
    let p11 := fun hu => cl244 p10 hu
    let p12 := fun hu => cl288 hu p8
    let p13 := of_not_ne (fun hu => cl50 p12 a8 hu)
    let p14 := fun hu => cl260 hu p13
    let p15 := of_not_ne (fun hu => cl38 hu p11 p14)
    let p16 := fun hu => cl267 p15 hu
    let p17 := of_not_ne (fun hu => cl146 p16 hu a6)
    let p18 := fun hu => cl337 hu p17
    let p19 := of_not_ne (fun hu => cl78 hu p18 a9)
    let p20 := fun hu => cl333 p19 hu
    let p21 := fun hu => cl171 a0 hu
    let p22 := of_not_ne (fun hu => cl142 p21 hu a10)
    let p23 := fun hu => cl373 hu p22
    let p24 := fun hu => cl346 hu p17
    let p25 := of_not_ne (fun hu => cl86 a1 p24 hu)
    let p26 := fun hu => cl344 p25 hu
    cl110 p20 p23 p26
  have cl438 : col 21 ≠ 0 → col 14 = 1 → col 3 ≠ 1 → col 7 ≠ 2 → col 5 ≠ 2 → col 34 ≠ 1 → col 36 ≠ 2 → col 33 ≠ 1 → col 12 ≠ 1 → col 19 ≠ 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl437 hu a0 a1 a2 a3 a5 a6 a7 a8 a9 a10
    let p1 := fun hu => cl166 hu a1
    let p2 := of_not_ne (fun hu => cl2 p0 p1 hu)
    let p3 := fun hu => cl164 p2 hu
    let p4 := of_not_ne (fun hu => cl14 hu a2 p3)
    let p5 := fun hu => cl195 p4 hu
    let p6 := fun hu => cl170 p2 hu
    let p7 := of_not_ne (fun hu => cl86 a0 hu p6)
    let p8 := fun hu => cl220 hu p7
    cl22 p5 p8 a4
  have cl439 : col 14 = 1 → col 3 ≠ 1 → col 7 ≠ 2 → col 5 ≠ 2 → col 34 ≠ 1 → col 36 ≠ 2 → col 33 ≠ 1 → col 17 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 1 → col 19 ≠ 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := of_not_ne (fun hu => cl438 hu a0 a1 a2 a3 a4 a5 a6 a8 a10 a11)
    let p1 := fun hu => cl168 hu p0
    let p2 := fun hu => cl166 hu a0
    let p3 := of_not_ne (fun hu => cl2 p1 p2 hu)
    let p4 := fun hu => cl164 p3 hu
    let p5 := of_not_ne (fun hu => cl14 hu a1 p4)
    let p6 := fun hu => cl59 hu a0
    let p7 := of_not_ne (fun hu => cl416 p5 hu p6 p2)
    let p8 := fun hu => cl345 p0 hu
    let p9 := of_not_ne (fun hu => cl146 p8 hu a5)
    let p10 := fun hu => cl268 hu p9
    let p11 := fun hu => cl337 hu p9
    let p12 := of_not_ne (fun hu => cl78 hu p11 a10)
    let p13 := fun hu => cl189 hu p12
    let p14 := of_not_ne (fun hu => cl10 p13 a9 hu)
    let p15 := fun hu => cl188 p14 hu
    let p16 := of_not_ne (fun hu => cl38 hu p10 p15)
    let p17 := fun hu => cl243 hu p16
    let p18 := of_not_ne (fun hu => cl30 p17 hu a2)
    let p19 := of_not_ne (fun hu => cl406 p18 hu p15 a8)
    let p20 := fun hu => cl174 hu p19
    let p21 := fun hu => cl294 p19 hu
    let p22 := of_not_ne (fun hu => cl134 p21 a6 hu)
    let p23 := fun hu => cl368 hu p22
    let p24 := fun hu => cl419 hu p23 a7
    cl427 p7 p20 p24 p23
  have cl440 : col 0 = 2 → col 21 ≠ 1 → col 28 ≠ 0 → col 14 ≠ 1 → col 7 ≠ 2 → col 34 ≠ 1 → col 36 ≠ 2 → col 33 ≠ 1 → col 17 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl170 a0 hu
    let p1 := of_not_ne (fun hu => cl86 hu a1 p0)
    let p2 := fun hu => cl345 p1 hu
    let p3 := of_not_ne (fun hu => cl146 p2 hu a6)
    let p4 := fun hu => cl268 hu p3
    let p5 := fun hu => cl337 hu p3
    let p6 := of_not_ne (fun hu => cl78 hu p5 a11)
    let p7 := fun hu => cl189 hu p6
    let p8 := of_not_ne (fun hu => cl10 p7 a10 hu)
    let p9 := fun hu => cl188 p8 hu
    let p10 := of_not_ne (fun hu => cl38 hu p4 p9)
    let p11 := fun hu => cl243 hu p10
    let p12 := of_not_ne (fun hu => cl30 p11 hu a4)
    let p13 := of_not_ne (fun hu => cl406 p12 hu p9 a9)
    let p14 := fun hu => cl174 hu p13
    let p15 := fun hu => cl167 a0 hu
    let p16 := of_not_ne (fun hu => cl58 hu a3 p15)
    let p17 := fun hu => cl303 p16 hu
    let p18 := of_not_ne (fun hu => cl138 p17 a5 hu)
    let p19 := fun hu => cl185 hu p18
    let p20 := of_not_ne (fun hu => cl6 p14 hu p19)
    let p21 := fun hu => cl181 p20 hu
    let p22 := fun hu => cl294 p13 hu
    let p23 := of_not_ne (fun hu => cl134 p22 a7 hu)
    let p24 := fun hu => cl368 hu p23
    let p25 := fun hu => cl419 hu p24 a8
    let p26 := fun hu => cl427 hu p14 p25 p24
    cl114 a2 p21 p26
  have cl441 : col 13 = 0 → col 1 ≠ 2 → col 28 ≠ 0 → col 37 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl174 hu a0
    let p1 := of_not_ne (fun hu => cl6 p0 hu a1)
    let p2 := fun hu => cl181 p1 hu
    let p3 := fun hu => cl294 a0 hu
    let p4 := fun hu => cl382 hu a3
    let p5 := of_not_ne (fun hu => cl134 p3 p4 hu)
    let p6 := fun hu => cl368 hu p5
    let p7 := fun hu => cl322 hu a3
    let p8 := fun hu => cl419 hu p6 p7
    let p9 := fun hu => cl427 hu p0 p8 p6
    cl114 a2 p2 p9
  have cl442 : col 19 = 1 → col 27 ≠ 0 → col 21 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl337 a0 hu
    let p1 := of_not_ne (fun hu => cl146 hu p0 a3)
    let p2 := fun hu => cl345 hu p1
    let p3 := fun hu => cl334 a0 hu
    let p4 := of_not_ne (fun hu => cl110 a1 p3 hu)
    let p5 := fun hu => cl344 hu p4
    cl86 p2 a2 p5
  have cl443 : col 3 = 0 → col 8 = 2 → col 34 ≠ 1 → col 37 = 1 → col 19 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl162 hu a0
    let p1 := fun hu => cl195 a0 hu
    let p2 := fun hu => cl215 hu a1
    let p3 := of_not_ne (fun hu => cl22 p1 hu p2)
    let p4 := fun hu => cl220 p3 hu
    let p5 := fun hu => cl201 a0 hu
    let p6 := fun hu => cl15 a0 hu
    let p7 := fun hu => cl242 hu a1
    let p8 := fun hu => cl257 a1 hu
    let p9 := fun hu => cl382 hu a3
    let p10 := fun hu => cl322 hu a3
    let p11 := fun hu => cl292 hu a3
    let p12 := fun hu => cl193 hu a3
    let p13 := fun hu => cl386 hu a5
    let p14 := fun hu => cl439 hu p6 p7 p2 a2 p8 p9 p10 p11 p12 a4 p13
    let p15 := fun hu => cl440 hu p4 p5 p14 p7 a2 p8 p9 p10 p11 p12 a4
    let p16 := of_not_ne (fun hu => cl2 p0 hu p15)
    let p17 := fun hu => cl172 p16 hu
    let p18 := of_not_ne (fun hu => cl142 hu p17 p13)
    let p19 := fun hu => cl372 hu p18
    let p20 := fun hu => cl442 hu p19 p4 p8
    let p21 := of_not_ne (fun hu => cl78 hu p20 a4)
    let p22 := fun hu => cl336 p21 hu
    let p23 := of_not_ne (fun hu => cl146 p22 hu p8)
    let p24 := fun hu => cl268 hu p23
    let p25 := fun hu => cl189 hu p21
    let p26 := of_not_ne (fun hu => cl10 p25 p12 hu)
    let p27 := fun hu => cl188 p26 hu
    let p28 := of_not_ne (fun hu => cl38 hu p24 p27)
    let p29 := fun hu => cl243 hu p28
    let p30 := fun hu => cl431 hu p19 p4 a5
    let p31 := of_not_ne (fun hu => cl58 hu p14 p30)
    let p32 := fun hu => cl303 p31 hu
    let p33 := of_not_ne (fun hu => cl138 p32 a2 hu)
    let p34 := fun hu => cl185 hu p33
    let p35 := fun hu => cl441 hu p34 p5 a3
    let p36 := fun hu => cl406 hu p35 p27 p11
    cl30 p29 p36 p7
  have cl444 : col 36 = 1 → col 8 = 2 → col 34 ≠ 1 → col 37 = 1 → col 19 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl268 hu a0
    let p1 := fun hu => cl337 hu a0
    let p2 := of_not_ne (fun hu => cl78 hu p1 a4)
    let p3 := fun hu => cl189 hu p2
    let p4 := fun hu => cl193 hu a3
    let p5 := of_not_ne (fun hu => cl10 p3 p4 hu)
    let p6 := fun hu => cl188 p5 hu
    let p7 := of_not_ne (fun hu => cl38 hu p0 p6)
    let p8 := fun hu => cl243 hu p7
    let p9 := fun hu => cl242 hu a1
    let p10 := of_not_ne (fun hu => cl30 p8 hu p9)
    let p11 := fun hu => cl215 hu a1
    let p12 := fun hu => cl397 hu
    let p13 := fun hu => cl359 hu a5
    let p14 := of_not_ne (fun hu => cl94 p12 hu p13)
    let p15 := fun hu => cl310 hu p14
    let p16 := fun hu => cl433 hu p11 p15
    let p17 := fun hu => cl149 a0 hu
    let p18 := fun hu => cl382 hu a3
    let p19 := fun hu => cl322 hu a3
    let p20 := fun hu => cl292 hu a3
    let p21 := fun hu => cl386 hu a5
    let p22 := fun hu => cl439 hu p16 p9 p11 a2 p17 p18 p19 p20 p4 a4 p21
    let p23 := fun hu => cl333 p2 hu
    let p24 := fun hu => cl346 hu a0
    let p25 := fun hu => cl431 hu p23 p24 a5
    let p26 := of_not_ne (fun hu => cl58 hu p22 p25)
    let p27 := fun hu => cl303 p26 hu
    let p28 := of_not_ne (fun hu => cl138 p27 a2 hu)
    let p29 := fun hu => cl185 hu p28
    let p30 := fun hu => cl297 p26 hu
    let p31 := fun hu => cl441 hu p29 p30 a3
    cl406 p10 p31 p6 p20
  have cl445 : col 34 = 0 → col 9 ≠ 0 → col 18 ≠ 1 → col 28 ≠ 2 → col 7 ≠ 2 → col 34 ≠ 1 → col 37 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl183 hu a0
    let p1 := fun hu => cl292 hu a6
    let p2 := fun hu => cl249 hu a0
    let p3 := of_not_ne (fun hu => cl30 p2 hu a4)
    let p4 := fun hu => cl244 p3 hu
    let p5 := of_not_ne (fun hu => cl38 a1 p4 hu)
    let p6 := fun hu => cl260 p5 hu
    let p7 := of_not_ne (fun hu => cl50 hu p1 p6)
    let p8 := fun hu => cl288 p7 hu
    let p9 := fun hu => cl436 hu p0 a4 a5
    let p10 := of_not_ne (fun hu => cl54 p8 p9 hu)
    let p11 := fun hu => cl176 hu p10
    let p12 := of_not_ne (fun hu => cl6 p0 hu p11)
    let p13 := fun hu => cl181 p12 hu
    let p14 := of_not_ne (fun hu => cl114 hu p13 a3)
    let p15 := fun hu => cl330 hu p14
    let p16 := fun hu => cl382 hu a6
    let p17 := fun hu => cl296 p10 hu
    let p18 := of_not_ne (fun hu => cl134 hu p16 p17)
    let p19 := fun hu => cl366 hu p18
    let p20 := fun hu => cl178 p12 hu
    let p21 := of_not_ne (fun hu => cl102 p19 p20 hu)
    let p22 := fun hu => cl329 hu p21
    cl74 p15 a2 p22
  have cl446 : col 8 = 2 → col 34 ≠ 1 → col 37 = 1 → col 19 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl444 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl257 a0 hu
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl336 hu p2
    let p4 := of_not_ne (fun hu => cl78 p3 hu a3)
    let p5 := fun hu => cl345 hu p2
    let p6 := fun hu => cl215 hu a0
    let p7 := fun hu => cl397 hu
    let p8 := fun hu => cl359 hu a4
    let p9 := of_not_ne (fun hu => cl94 p7 hu p8)
    let p10 := fun hu => cl310 hu p9
    let p11 := fun hu => cl433 hu p6 p10
    let p12 := fun hu => cl242 hu a0
    let p13 := fun hu => cl382 hu a2
    let p14 := fun hu => cl292 hu a2
    let p15 := fun hu => cl386 hu a4
    let p16 := fun hu => cl438 p5 hu p11 p12 p6 a1 p1 p13 p14 a3 p15
    let p17 := fun hu => cl267 hu p2
    let p18 := fun hu => cl395 hu
    let p19 := fun hu => cl443 hu a0 a1 a2 a3 a4
    let p20 := of_not_ne (fun hu => cl14 p19 p11 hu)
    let p21 := fun hu => cl200 p20 hu
    let p22 := of_not_ne (fun hu => cl82 p18 hu p21)
    let p23 := fun hu => cl325 hu p22
    let p24 := fun hu => cl203 p20 hu
    let p25 := fun hu => cl445 hu p17 p23 p24 p12 a1 a2
    let p26 := of_not_ne (fun hu => cl138 p25 a1 hu)
    let p27 := fun hu => cl305 hu p26
    let p28 := of_not_ne (fun hu => cl58 hu p16 p27)
    let p29 := fun hu => cl165 hu p28
    let p30 := fun hu => cl164 hu p20
    let p31 := of_not_ne (fun hu => cl2 p29 hu p30)
    let p32 := fun hu => cl169 p31 hu
    let p33 := of_not_ne (fun hu => cl442 p4 hu p32 p1)
    let p34 := fun hu => cl172 p31 hu
    let p35 := of_not_ne (fun hu => cl142 hu p34 p15)
    cl372 p33 p35
  have cl447 : col 0 = 1 → col 19 = 1 → col 36 ≠ 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl169 a0 hu
    let p1 := of_not_ne (fun hu => cl442 a1 hu p0 a2)
    let p2 := fun hu => cl172 a0 hu
    let p3 := of_not_ne (fun hu => cl142 hu p2 a3)
    cl372 p1 p3
  have cl448 : col 3 = 2 → col 34 ≠ 1 → col 37 = 1 → col 19 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl446 hu a1 a2 a3 a4
    let p1 := of_not_ne (fun hu => cl432 p0 hu a1 a2 a3 a4)
    let p2 := fun hu => cl256 p1 hu
    let p3 := fun hu => cl424 hu a2 a4
    let p4 := of_not_ne (fun hu => cl146 hu p2 p3)
    let p5 := fun hu => cl336 hu p4
    let p6 := of_not_ne (fun hu => cl78 p5 hu a3)
    let p7 := fun hu => cl386 hu a4
    let p8 := fun hu => cl447 hu p6 p3 p7
    let p9 := fun hu => cl164 hu a0
    let p10 := of_not_ne (fun hu => cl2 hu p8 p9)
    let p11 := fun hu => cl214 hu p1
    let p12 := fun hu => cl197 a0 hu
    let p13 := of_not_ne (fun hu => cl22 hu p11 p12)
    let p14 := fun hu => cl219 p13 hu
    let p15 := fun hu => cl253 p1 hu
    let p16 := fun hu => cl397 hu
    let p17 := fun hu => cl359 hu a4
    let p18 := of_not_ne (fun hu => cl94 p16 hu p17)
    let p19 := of_not_ne (fun hu => cl408 a0 hu p15 p11 p8 p18)
    let p20 := fun hu => cl17 hu a0
    let p21 := fun hu => cl382 hu a2
    let p22 := fun hu => cl292 hu a2
    let p23 := of_not_ne (fun hu => cl437 p10 p14 p19 p20 hu a1 p3 p21 p22 a3 p7)
    let p24 := fun hu => cl216 p13 hu
    let p25 := fun hu => cl395 hu
    let p26 := fun hu => cl200 a0 hu
    let p27 := of_not_ne (fun hu => cl82 p25 hu p26)
    let p28 := fun hu => cl307 hu p27
    let p29 := of_not_ne (fun hu => cl62 p24 p28 hu)
    let p30 := fun hu => cl314 p29 hu
    let p31 := of_not_ne (fun hu => cl98 hu p15 p30)
    let p32 := fun hu => cl363 p31 hu
    let p33 := of_not_ne (fun hu => cl138 p32 a1 hu)
    cl251 p23 p33
  have cl449 : col 3 = 0 → col 13 ≠ 2 → col 1 ≠ 0 → col 14 ≠ 0 → col 0 ≠ 1 → col 37 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl416 a0 hu a3 a4)
    let p1 := fun hu => cl182 hu p0
    let p2 := of_not_ne (fun hu => cl6 a2 hu p1)
    let p3 := fun hu => cl201 a0 hu
    let p4 := fun hu => cl441 hu p1 p3 a5
    let p5 := of_not_ne (fun hu => cl54 p4 hu a1)
    cl175 p2 p5
  have cl450 : col 28 = 2 → col 13 ≠ 2 → col 1 ≠ 0 → col 37 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl182 hu a0
    let p1 := of_not_ne (fun hu => cl6 a2 hu p0)
    let p2 := fun hu => cl116 hu a0
    let p3 := fun hu => cl441 hu p0 p2 a3
    let p4 := of_not_ne (fun hu => cl54 p3 hu a1)
    cl175 p1 p4
  have cl451 : col 25 = 2 → col 28 ≠ 2 → col 3 = 1 → col 13 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl368 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu a4 p0)
    let p2 := fun hu => cl294 hu p1
    let p3 := fun hu => cl104 hu a0
    let p4 := of_not_ne (fun hu => cl415 a2 a1 hu p3)
    let p5 := fun hu => cl175 p4 hu
    cl54 p2 p5 a3
  have cl452 : col 34 ≠ 1 → col 37 = 1 → col 19 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl446 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => cl432 p0 hu a0 a1 a2 a3)
    let p2 := fun hu => cl448 hu a0 a1 a2 a3
    let p3 := fun hu => cl397 hu
    let p4 := fun hu => cl359 hu a3
    let p5 := of_not_ne (fun hu => cl94 p3 hu p4)
    let p6 := fun hu => cl310 hu p5
    let p7 := of_not_ne (fun hu => cl401 p1 p2 hu p6)
    let p8 := fun hu => cl365 p7 hu
    let p9 := of_not_ne (fun hu => cl138 hu a0 p8)
    let p10 := fun hu => cl249 hu p9
    let p11 := fun hu => cl241 hu p1
    let p12 := of_not_ne (fun hu => cl30 p10 p11 hu)
    let p13 := fun hu => cl248 p12 hu
    let p14 := fun hu => cl183 hu p9
    let p15 := fun hu => cl355 p5 hu
    let p16 := fun hu => cl362 p7 hu
    let p17 := of_not_ne (fun hu => cl122 hu p15 p16)
    let p18 := fun hu => cl300 hu p17
    let p19 := fun hu => cl256 p1 hu
    let p20 := fun hu => cl424 hu a1 a3
    let p21 := of_not_ne (fun hu => cl146 hu p19 p20)
    let p22 := fun hu => cl336 hu p21
    let p23 := of_not_ne (fun hu => cl78 p22 hu a2)
    let p24 := fun hu => cl386 hu a3
    let p25 := fun hu => cl447 hu p23 p20 p24
    let p26 := fun hu => cl449 hu p13 p14 p18 p25 a1
    let p27 := of_not_ne (fun hu => cl14 p26 hu p2)
    let p28 := fun hu => cl202 p27 hu
    let p29 := fun hu => cl450 hu p13 p14 a1
    let p30 := of_not_ne (fun hu => cl114 hu p28 p29)
    let p31 := fun hu => cl330 hu p30
    let p32 := fun hu => cl382 hu a1
    let p33 := fun hu => cl451 hu p29 p27 p13 p32
    let p34 := fun hu => cl322 hu a1
    let p35 := fun hu => cl419 hu p33 p34
    let p36 := fun hu => cl395 hu
    let p37 := fun hu => cl199 p27 hu
    let p38 := of_not_ne (fun hu => cl82 p36 p37 hu)
    let p39 := fun hu => cl326 hu p38
    cl74 p31 p35 p39
  have cl453 : col 3 = 1 → col 18 ≠ 1 → col 28 ≠ 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl415 a0 a2 a3 hu)
    let p1 := fun hu => cl327 hu p0
    let p2 := fun hu => cl395 hu
    let p3 := fun hu => cl199 a0 hu
    let p4 := of_not_ne (fun hu => cl82 p2 p3 hu)
    let p5 := fun hu => cl326 hu p4
    cl74 p1 a1 p5
  have cl454 : col 3 ≠ 2 → col 3 ≠ 1 → col 28 ≠ 2 → col 8 ≠ 2 → col 24 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl14 hu a1 a0)
    let p1 := fun hu => cl397 hu
    let p2 := fun hu => cl359 hu a5
    let p3 := of_not_ne (fun hu => cl94 p1 hu p2)
    let p4 := fun hu => cl355 p3 hu
    let p5 := fun hu => cl310 hu p3
    let p6 := of_not_ne (fun hu => cl413 hu a0 a4 a3 p5)
    let p7 := fun hu => cl362 p6 hu
    let p8 := of_not_ne (fun hu => cl122 hu p4 p7)
    let p9 := fun hu => cl300 hu p8
    let p10 := of_not_ne (fun hu => cl416 p0 a2 p9 hu)
    let p11 := fun hu => cl378 p8 hu
    let p12 := fun hu => cl386 hu a5
    let p13 := of_not_ne (fun hu => cl142 p11 hu p12)
    cl172 p10 p13
  have cl455 : col 0 = 1 → col 8 ≠ 2 → col 37 = 1 → col 19 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl452 hu a2 a3 a4)
    let p1 := fun hu => cl364 hu p0
    let p2 := fun hu => cl172 a0 hu
    let p3 := fun hu => cl386 hu a4
    let p4 := of_not_ne (fun hu => cl142 hu p2 p3)
    let p5 := fun hu => cl378 hu p4
    let p6 := fun hu => cl397 hu
    let p7 := fun hu => cl359 hu a4
    let p8 := of_not_ne (fun hu => cl94 p6 hu p7)
    let p9 := fun hu => cl355 p8 hu
    let p10 := of_not_ne (fun hu => cl122 p5 p9 hu)
    let p11 := fun hu => cl362 hu p10
    let p12 := fun hu => cl310 hu p8
    let p13 := of_not_ne (fun hu => cl423 p1 p11 hu a1 p12)
    let p14 := fun hu => cl424 hu a2 a4
    let p15 := fun hu => cl447 a0 hu p14 p3
    let p16 := of_not_ne (fun hu => cl78 hu p15 a3)
    let p17 := fun hu => cl336 p16 hu
    let p18 := of_not_ne (fun hu => cl146 p17 hu p14)
    let p19 := fun hu => cl256 hu p18
    let p20 := of_not_ne (fun hu => cl34 hu p19 a1)
    cl213 p13 p20
  have cl456 : col 3 = 2 → col 8 ≠ 2 → col 37 = 1 → col 19 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl455 hu a1 a2 a3 a4
    let p1 := fun hu => cl164 hu a0
    let p2 := of_not_ne (fun hu => cl2 hu p0 p1)
    let p3 := fun hu => cl165 p2 hu
    let p4 := of_not_ne (fun hu => cl452 hu a2 a3 a4)
    let p5 := fun hu => cl304 hu p4
    let p6 := of_not_ne (fun hu => cl58 p3 p5 hu)
    let p7 := fun hu => cl397 hu
    let p8 := fun hu => cl359 hu a4
    let p9 := of_not_ne (fun hu => cl94 p7 hu p8)
    let p10 := of_not_ne (fun hu => cl412 a0 p4 p0 hu p9)
    let p11 := fun hu => cl89 hu p10
    let p12 := of_not_ne (fun hu => cl431 p6 hu p11 a4)
    let p13 := fun hu => cl333 hu p12
    let p14 := of_not_ne (fun hu => cl78 p13 hu a3)
    let p15 := fun hu => cl364 hu p4
    let p16 := of_not_ne (fun hu => cl408 a0 p5 p15 hu p0 p9)
    let p17 := fun hu => cl214 p16 hu
    let p18 := of_not_ne (fun hu => cl34 hu p17 a1)
    let p19 := fun hu => cl255 p18 hu
    let p20 := fun hu => cl424 hu a2 a4
    let p21 := of_not_ne (fun hu => cl146 p19 hu p20)
    cl337 p14 p21
  have cl457 : col 28 ≠ 2 → col 3 ≠ 2 → col 13 ≠ 2 → col 8 ≠ 2 → col 24 ≠ 1 → col 1 ≠ 1 → col 33 ≠ 1 → col 17 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl454 a1 hu a0 a3 a4 a8)
    let p1 := of_not_ne (fun hu => cl453 p0 hu a0 a5)
    let p2 := fun hu => cl451 hu a0 p0 a2 a6
    cl419 p1 p2 a7
  have cl458 : col 7 = 2 → col 37 = 1 → col 19 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl452 hu a1 a2 a3)
    let p1 := fun hu => cl304 hu p0
    let p2 := fun hu => cl242 a0 hu
    let p3 := fun hu => cl456 hu p2 a1 a2 a3
    let p4 := fun hu => cl248 a0 hu
    let p5 := fun hu => cl364 hu p0
    let p6 := fun hu => cl184 hu p0
    let p7 := fun hu => cl382 hu a1
    let p8 := fun hu => cl322 hu a1
    let p9 := of_not_ne (fun hu => cl457 hu p3 p4 p2 p5 p6 p7 p8 a3)
    let p10 := fun hu => cl299 hu p9
    let p11 := of_not_ne (fun hu => cl58 hu p1 p10)
    let p12 := fun hu => cl397 hu
    let p13 := fun hu => cl359 hu a3
    let p14 := of_not_ne (fun hu => cl94 p12 hu p13)
    let p15 := fun hu => cl355 p14 hu
    let p16 := fun hu => cl310 hu p14
    let p17 := of_not_ne (fun hu => cl413 hu p3 p5 p2 p16)
    let p18 := fun hu => cl362 p17 hu
    let p19 := of_not_ne (fun hu => cl122 hu p15 p18)
    cl300 p11 p19
  have cl459 : col 8 ≠ 2 → col 37 = 1 → col 19 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl456 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => cl452 hu a1 a2 a3)
    let p2 := fun hu => cl250 hu p1
    let p3 := fun hu => cl458 hu a1 a2 a3
    let p4 := of_not_ne (fun hu => cl30 hu p2 p3)
    let p5 := fun hu => cl141 p1 hu
    let p6 := fun hu => cl455 hu a0 a1 a2 a3
    let p7 := fun hu => cl397 hu
    let p8 := fun hu => cl359 hu a3
    let p9 := of_not_ne (fun hu => cl94 p7 hu p8)
    let p10 := of_not_ne (fun hu => cl410 p4 hu p5 p6 a0 p9)
    let p11 := fun hu => cl104 p10 hu
    let p12 := fun hu => cl322 hu a1
    let p13 := fun hu => cl419 hu p11 p12
    let p14 := fun hu => cl177 hu p10
    let p15 := fun hu => cl427 hu p14 p13 p11
    let p16 := fun hu => cl184 hu p1
    let p17 := fun hu => cl453 hu p13 p15 p16
    let p18 := fun hu => cl364 hu p1
    cl454 p0 p17 p15 a0 p18 a3
  have cl460 : col 21 = 0 → col 21 ≠ 1 → col 9 ≠ 0 → col 36 ≠ 2 → col 2 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl342 a0 hu
    let p1 := fun hu => cl442 hu p0 a1 a3
    let p2 := of_not_ne (fun hu => cl78 hu p1 a5)
    let p3 := fun hu => cl189 hu p2
    let p4 := of_not_ne (fun hu => cl10 p3 a4 hu)
    let p5 := fun hu => cl345 a0 hu
    let p6 := of_not_ne (fun hu => cl146 p5 hu a3)
    let p7 := fun hu => cl268 hu p6
    let p8 := of_not_ne (fun hu => cl38 a2 p7 hu)
    cl188 p4 p8
  have cl461 : col 19 = 0 → col 9 ≠ 0 → col 36 ≠ 2 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl336 a0 hu
    let p1 := of_not_ne (fun hu => cl146 p0 hu a2)
    let p2 := fun hu => cl268 hu p1
    let p3 := fun hu => cl189 hu a0
    let p4 := of_not_ne (fun hu => cl10 p3 a3 hu)
    let p5 := fun hu => cl188 p4 hu
    cl38 a1 p2 p5
  have cl462 : col 37 = 1 → col 19 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl459 hu a0 a1 a2)
    let p1 := fun hu => cl215 hu p0
    let p2 := fun hu => cl397 hu
    let p3 := fun hu => cl359 hu a2
    let p4 := of_not_ne (fun hu => cl94 p2 hu p3)
    let p5 := fun hu => cl310 hu p4
    let p6 := fun hu => cl433 hu p1 p5
    let p7 := of_not_ne (fun hu => cl452 hu a0 a1 a2)
    let p8 := fun hu => cl304 hu p7
    let p9 := fun hu => cl364 hu p7
    let p10 := fun hu => cl254 p0 hu
    let p11 := of_not_ne (fun hu => cl98 hu p9 p10)
    let p12 := fun hu => cl360 p11 hu
    let p13 := fun hu => cl355 p4 hu
    let p14 := of_not_ne (fun hu => cl122 p12 p13 hu)
    let p15 := fun hu => cl302 hu p14
    let p16 := of_not_ne (fun hu => cl58 hu p8 p15)
    let p17 := fun hu => cl165 hu p16
    let p18 := fun hu => cl250 hu p7
    let p19 := fun hu => cl458 hu a0 a1 a2
    let p20 := of_not_ne (fun hu => cl30 hu p18 p19)
    let p21 := fun hu => cl243 p20 hu
    let p22 := fun hu => cl424 hu a0 a2
    let p23 := fun hu => cl193 hu a0
    let p24 := fun hu => cl461 hu p21 p22 p23
    let p25 := of_not_ne (fun hu => cl78 p24 hu a1)
    let p26 := fun hu => cl386 hu a2
    let p27 := fun hu => cl447 hu p25 p22 p26
    let p28 := of_not_ne (fun hu => cl2 p17 p27 hu)
    let p29 := fun hu => cl164 p28 hu
    let p30 := of_not_ne (fun hu => cl14 hu p6 p29)
    let p31 := fun hu => cl195 p30 hu
    let p32 := fun hu => cl337 p25 hu
    let p33 := of_not_ne (fun hu => cl146 hu p32 p22)
    let p34 := fun hu => cl345 hu p33
    let p35 := fun hu => cl170 p28 hu
    let p36 := of_not_ne (fun hu => cl86 p34 hu p35)
    let p37 := fun hu => cl220 hu p36
    cl22 p31 p37 p1
  have cl464 : col 5 = 2 → col 13 ≠ 2 → col 0 ≠ 1 → col 7 = 0 → col 37 = 0 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl197 hu a0
    let p1 := fun hu => cl394 hu
    let p2 := fun hu => cl210 hu a4
    let p3 := fun hu => cl396 hu
    let p4 := fun hu => cl353 hu a5
    let p5 := of_not_ne (fun hu => cl90 p3 hu p4)
    let p6 := fun hu => cl208 hu p5
    let p7 := of_not_ne (fun hu => cl18 p2 p6 hu)
    let p8 := fun hu => cl206 p7 hu
    let p9 := of_not_ne (fun hu => cl46 p1 hu p8)
    let p10 := fun hu => cl286 p9 hu
    let p11 := fun hu => cl240 a3 hu
    let p12 := fun hu => cl215 a0 hu
    let p13 := of_not_ne (fun hu => cl34 p11 hu p12)
    let p14 := fun hu => cl397 hu
    let p15 := fun hu => cl359 hu a5
    let p16 := of_not_ne (fun hu => cl94 p14 hu p15)
    let p17 := fun hu => cl310 hu p16
    let p18 := of_not_ne (fun hu => cl401 p13 p0 hu p17)
    let p19 := fun hu => cl365 p18 hu
    let p20 := of_not_ne (fun hu => cl410 a3 hu p19 a2 p12 p16)
    let p21 := fun hu => cl177 hu p20
    let p22 := fun hu => cl381 hu a4
    let p23 := fun hu => cl246 a3 hu
    let p24 := of_not_ne (fun hu => cl54 p23 hu a1)
    let p25 := fun hu => cl295 p24 hu
    let p26 := of_not_ne (fun hu => cl134 p22 p25 hu)
    let p27 := fun hu => cl368 hu p26
    let p28 := fun hu => cl427 hu p21 p10 p27
    let p29 := fun hu => cl175 hu p24
    let p30 := fun hu => cl453 hu p10 p28 p29
    let p31 := fun hu => cl253 p13 hu
    cl454 p0 p30 p28 p12 p31 a5
  have cl465 : col 14 = 1 → col 3 ≠ 1 → col 5 ≠ 2 → col 33 ≠ 1 → col 12 ≠ 1 → col 21 ≠ 0 → col 36 ≠ 2 → col 7 ≠ 2 → col 19 ≠ 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl304 a0 hu
    cl438 a5 a0 a1 a7 a2 p0 a6 a3 a4 a8 a9
  have cl466 : col 5 ≠ 1 → col 19 = 1 → col 36 ≠ 2 → col 7 = 0 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl386 hu a5
    let p1 := fun hu => cl447 hu a1 a2 p0
    let p2 := fun hu => cl81 a1 hu
    let p3 := fun hu => cl462 hu p2 a5
    let p4 := fun hu => cl389 hu a4
    let p5 := of_not_ne (fun hu => cl150 hu p3 p4)
    let p6 := fun hu => cl291 hu p5
    let p7 := fun hu => cl243 a3 hu
    let p8 := fun hu => cl192 hu p5
    let p9 := fun hu => cl190 hu a1
    let p10 := of_not_ne (fun hu => cl10 p8 p9 hu)
    let p11 := fun hu => cl188 p10 hu
    let p12 := of_not_ne (fun hu => cl38 p7 hu p11)
    let p13 := fun hu => cl259 p12 hu
    let p14 := of_not_ne (fun hu => cl50 p6 p13 hu)
    let p15 := fun hu => cl290 p14 hu
    let p16 := fun hu => cl464 hu p15 p1 a3 p5 a5
    let p17 := of_not_ne (fun hu => cl22 hu a0 p16)
    let p18 := fun hu => cl195 hu p17
    let p19 := fun hu => cl397 hu
    let p20 := fun hu => cl359 hu a5
    let p21 := of_not_ne (fun hu => cl94 p19 hu p20)
    let p22 := fun hu => cl310 hu p21
    let p23 := fun hu => cl433 hu p16 p22
    let p24 := of_not_ne (fun hu => cl14 p18 p23 hu)
    let p25 := fun hu => cl164 hu p24
    let p26 := of_not_ne (fun hu => cl2 hu p1 p25)
    let p27 := fun hu => cl165 p26 hu
    let p28 := fun hu => cl246 a3 hu
    let p29 := of_not_ne (fun hu => cl54 p28 hu p15)
    let p30 := fun hu => cl295 p29 hu
    let p31 := fun hu => cl337 a1 hu
    let p32 := of_not_ne (fun hu => cl146 hu p31 a2)
    let p33 := fun hu => cl345 hu p32
    let p34 := fun hu => cl32 a3 hu
    let p35 := fun hu => cl465 hu p23 p16 p30 p13 p33 a2 p34 p2 p0
    let p36 := of_not_ne (fun hu => cl58 p27 p35 hu)
    let p37 := fun hu => cl249 a3 hu
    let p38 := of_not_ne (fun hu => cl408 p24 p35 hu a0 p1 p21)
    let p39 := fun hu => cl364 p38 hu
    let p40 := of_not_ne (fun hu => cl138 p37 p39 hu)
    cl305 p36 p40
  have cl467 : col 19 = 1 → col 36 ≠ 2 → col 7 = 0 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl397 hu
    let p1 := fun hu => cl359 hu a4
    let p2 := of_not_ne (fun hu => cl94 p0 hu p1)
    let p3 := fun hu => cl355 p2 hu
    let p4 := fun hu => cl386 hu a4
    let p5 := fun hu => cl447 hu a0 a1 p4
    let p6 := fun hu => cl337 a0 hu
    let p7 := of_not_ne (fun hu => cl146 hu p6 a1)
    let p8 := fun hu => cl345 hu p7
    let p9 := of_not_ne (fun hu => cl466 hu a0 a1 a2 a3 a4)
    let p10 := fun hu => cl220 p9 hu
    let p11 := of_not_ne (fun hu => cl86 p8 p10 hu)
    let p12 := fun hu => cl170 hu p11
    let p13 := of_not_ne (fun hu => cl2 hu p5 p12)
    let p14 := fun hu => cl165 p13 hu
    let p15 := fun hu => cl196 hu p9
    let p16 := fun hu => cl25 p9 hu
    let p17 := fun hu => cl246 a2 hu
    let p18 := fun hu => cl81 a0 hu
    let p19 := fun hu => cl462 hu p18 a4
    let p20 := fun hu => cl389 hu a3
    let p21 := of_not_ne (fun hu => cl150 hu p19 p20)
    let p22 := fun hu => cl291 hu p21
    let p23 := fun hu => cl243 a2 hu
    let p24 := fun hu => cl192 hu p21
    let p25 := fun hu => cl190 hu a0
    let p26 := of_not_ne (fun hu => cl10 p24 p25 hu)
    let p27 := fun hu => cl188 p26 hu
    let p28 := of_not_ne (fun hu => cl38 p23 hu p27)
    let p29 := fun hu => cl259 p28 hu
    let p30 := of_not_ne (fun hu => cl50 p22 p29 hu)
    let p31 := fun hu => cl290 p30 hu
    let p32 := of_not_ne (fun hu => cl54 p17 hu p31)
    let p33 := fun hu => cl295 p32 hu
    let p34 := fun hu => cl32 a2 hu
    let p35 := fun hu => cl465 hu p15 p16 p33 p29 p8 a1 p34 p18 p4
    let p36 := of_not_ne (fun hu => cl58 p14 p35 hu)
    let p37 := fun hu => cl302 p36 hu
    let p38 := of_not_ne (fun hu => cl122 hu p3 p37)
    let p39 := fun hu => cl360 hu p38
    let p40 := fun hu => cl249 a2 hu
    let p41 := fun hu => cl305 p36 hu
    let p42 := of_not_ne (fun hu => cl138 p40 hu p41)
    let p43 := fun hu => cl364 hu p42
    let p44 := fun hu => cl240 a2 hu
    let p45 := fun hu => cl214 p9 hu
    let p46 := of_not_ne (fun hu => cl34 p44 p45 hu)
    let p47 := fun hu => cl254 p46 hu
    cl98 p39 p43 p47
  have cl468 : col 36 ≠ 2 → col 7 = 0 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl467 hu a0 a1 a2 a3
    let p1 := fun hu => cl341 hu a2
    let p2 := of_not_ne (fun hu => cl78 hu p0 p1)
    let p3 := fun hu => cl333 p2 hu
    let p4 := fun hu => cl462 hu p1 a3
    let p5 := fun hu => cl389 hu a2
    let p6 := of_not_ne (fun hu => cl150 hu p4 p5)
    let p7 := fun hu => cl381 hu p6
    let p8 := fun hu => cl246 a1 hu
    let p9 := fun hu => cl291 hu p6
    let p10 := fun hu => cl243 a1 hu
    let p11 := of_not_ne (fun hu => cl461 p2 p10 a0 hu)
    let p12 := fun hu => cl187 p11 hu
    let p13 := of_not_ne (fun hu => cl38 p10 p12 hu)
    let p14 := fun hu => cl260 p13 hu
    let p15 := of_not_ne (fun hu => cl50 p9 hu p14)
    let p16 := fun hu => cl289 p15 hu
    let p17 := of_not_ne (fun hu => cl54 p8 p16 hu)
    let p18 := fun hu => cl296 p17 hu
    let p19 := of_not_ne (fun hu => cl134 p7 hu p18)
    let p20 := fun hu => cl367 hu p19
    let p21 := fun hu => cl321 hu p6
    let p22 := fun hu => cl394 hu
    let p23 := fun hu => cl210 hu p6
    let p24 := fun hu => cl396 hu
    let p25 := fun hu => cl353 hu a3
    let p26 := of_not_ne (fun hu => cl90 p24 hu p25)
    let p27 := fun hu => cl208 hu p26
    let p28 := of_not_ne (fun hu => cl18 p23 p27 hu)
    let p29 := fun hu => cl206 p28 hu
    let p30 := of_not_ne (fun hu => cl46 p22 hu p29)
    let p31 := fun hu => cl283 p30 hu
    let p32 := of_not_ne (fun hu => cl70 p21 p31 hu)
    let p33 := fun hu => cl320 p32 hu
    let p34 := of_not_ne (fun hu => cl102 hu p20 p33)
    let p35 := fun hu => cl177 hu p34
    let p36 := fun hu => cl176 hu p17
    let p37 := of_not_ne (fun hu => cl6 p35 hu p36)
    let p38 := fun hu => cl181 p37 hu
    let p39 := fun hu => cl286 p30 hu
    let p40 := fun hu => cl427 hu p35 p39 p33
    let p41 := of_not_ne (fun hu => cl114 hu p38 p40)
    let p42 := fun hu => cl297 hu p41
    let p43 := fun hu => cl336 p2 hu
    let p44 := of_not_ne (fun hu => cl146 p43 hu a0)
    let p45 := fun hu => cl346 hu p44
    let p46 := fun hu => cl431 hu p3 p45 a3
    let p47 := of_not_ne (fun hu => cl58 p42 hu p46)
    let p48 := fun hu => cl166 hu p47
    let p49 := fun hu => cl201 hu p41
    let p50 := fun hu => cl240 a1 hu
    let p51 := fun hu => cl256 hu p44
    let p52 := of_not_ne (fun hu => cl34 p50 p51 hu)
    let p53 := fun hu => cl215 hu p52
    let p54 := fun hu => cl397 hu
    let p55 := fun hu => cl359 hu a3
    let p56 := of_not_ne (fun hu => cl94 p54 hu p55)
    let p57 := fun hu => cl310 hu p56
    let p58 := fun hu => cl433 hu p53 p57
    let p59 := of_not_ne (fun hu => cl14 p49 p58 hu)
    let p60 := fun hu => cl164 hu p59
    let p61 := of_not_ne (fun hu => cl2 hu p48 p60)
    let p62 := fun hu => cl171 p61 hu
    let p63 := fun hu => cl386 hu a3
    let p64 := of_not_ne (fun hu => cl142 p62 hu p63)
    let p65 := fun hu => cl373 hu p64
    let p66 := fun hu => cl168 p61 hu
    let p67 := of_not_ne (fun hu => cl86 p66 p45 hu)
    let p68 := fun hu => cl344 p67 hu
    cl110 p3 p65 p68
  have cl469 : col 0 ≠ 1 → col 36 = 2 → col 7 = 0 → col 37 = 0 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl240 a2 hu
    let p1 := fun hu => cl257 hu a1
    let p2 := of_not_ne (fun hu => cl34 p0 hu p1)
    let p3 := fun hu => cl214 hu p2
    let p4 := fun hu => cl291 hu a3
    let p5 := fun hu => cl243 a2 hu
    let p6 := fun hu => cl269 hu a1
    let p7 := of_not_ne (fun hu => cl38 p5 hu p6)
    let p8 := fun hu => cl259 p7 hu
    let p9 := of_not_ne (fun hu => cl50 p4 p8 hu)
    let p10 := fun hu => cl290 p9 hu
    let p11 := fun hu => cl464 hu p10 a0 a2 a3 a4
    let p12 := of_not_ne (fun hu => cl22 hu p3 p11)
    let p13 := fun hu => cl195 hu p12
    let p14 := fun hu => cl397 hu
    let p15 := fun hu => cl359 hu a4
    let p16 := of_not_ne (fun hu => cl94 p14 hu p15)
    let p17 := fun hu => cl310 hu p16
    let p18 := fun hu => cl433 hu p11 p17
    let p19 := of_not_ne (fun hu => cl14 p13 p18 hu)
    let p20 := fun hu => cl381 hu a3
    let p21 := fun hu => cl246 a2 hu
    let p22 := of_not_ne (fun hu => cl54 p21 hu p10)
    let p23 := fun hu => cl295 p22 hu
    let p24 := of_not_ne (fun hu => cl134 p20 p23 hu)
    let p25 := fun hu => cl394 hu
    let p26 := fun hu => cl210 hu a3
    let p27 := fun hu => cl396 hu
    let p28 := fun hu => cl353 hu a4
    let p29 := of_not_ne (fun hu => cl90 p27 hu p28)
    let p30 := fun hu => cl208 hu p29
    let p31 := of_not_ne (fun hu => cl18 p26 p30 hu)
    let p32 := fun hu => cl206 p31 hu
    let p33 := of_not_ne (fun hu => cl46 p25 hu p32)
    let p34 := fun hu => cl283 p33 hu
    let p35 := fun hu => cl404 p24 hu a0 a1 p34 p17
    cl418 p19 p35 a0 a1 p16
  have cl470 : col 7 = 0 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl240 a0 hu
    let p1 := of_not_ne (fun hu => cl468 hu a0 a1 a2)
    let p2 := fun hu => cl257 hu p1
    let p3 := of_not_ne (fun hu => cl34 p0 hu p2)
    let p4 := fun hu => cl253 p3 hu
    let p5 := fun hu => cl341 hu a1
    let p6 := fun hu => cl462 hu p5 a2
    let p7 := fun hu => cl389 hu a1
    let p8 := of_not_ne (fun hu => cl150 hu p6 p7)
    let p9 := of_not_ne (fun hu => cl469 hu p1 a0 p8 a2)
    let p10 := fun hu => cl169 p9 hu
    let p11 := fun hu => cl347 hu p1
    let p12 := of_not_ne (fun hu => cl86 hu p10 p11)
    let p13 := fun hu => cl219 hu p12
    let p14 := fun hu => cl397 hu
    let p15 := fun hu => cl359 hu a2
    let p16 := of_not_ne (fun hu => cl94 p14 hu p15)
    let p17 := fun hu => cl310 hu p16
    let p18 := of_not_ne (fun hu => cl423 p4 hu p13 p2 p17)
    let p19 := fun hu => cl172 p9 hu
    let p20 := fun hu => cl386 hu a2
    let p21 := of_not_ne (fun hu => cl142 hu p19 p20)
    let p22 := fun hu => cl378 hu p21
    let p23 := fun hu => cl355 p16 hu
    let p24 := of_not_ne (fun hu => cl122 p22 p23 hu)
    cl362 p18 p24
  have cl471 : col 1 ≠ 0 → col 1 ≠ 2 → col 28 ≠ 0 → col 25 ≠ 2 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl6 a0 hu a1)
    let p1 := fun hu => cl181 p0 hu
    let p2 := fun hu => cl427 hu a0 a4 a3
    cl114 a2 p1 p2
  have cl472 : col 0 = 1 → col 36 = 2 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl424 a1 hu a3
    let p1 := fun hu => cl389 hu a2
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl381 hu p2
    let p4 := fun hu => cl166 a0 hu
    let p5 := fun hu => cl169 a0 hu
    let p6 := fun hu => cl347 hu a1
    let p7 := of_not_ne (fun hu => cl86 hu p5 p6)
    let p8 := fun hu => cl342 p7 hu
    let p9 := fun hu => cl431 hu p8 p5 a3
    let p10 := of_not_ne (fun hu => cl58 hu p4 p9)
    let p11 := fun hu => cl303 p10 hu
    let p12 := fun hu => cl172 a0 hu
    let p13 := fun hu => cl386 hu a3
    let p14 := of_not_ne (fun hu => cl142 hu p12 p13)
    let p15 := fun hu => cl378 hu p14
    let p16 := fun hu => cl397 hu
    let p17 := fun hu => cl359 hu a3
    let p18 := of_not_ne (fun hu => cl94 p16 hu p17)
    let p19 := fun hu => cl355 p18 hu
    let p20 := of_not_ne (fun hu => cl122 p15 p19 hu)
    let p21 := fun hu => cl362 hu p20
    let p22 := fun hu => cl219 hu p7
    let p23 := fun hu => cl257 hu a1
    let p24 := fun hu => cl310 hu p18
    let p25 := of_not_ne (fun hu => cl423 hu p21 p22 p23 p24)
    let p26 := fun hu => cl364 p25 hu
    let p27 := of_not_ne (fun hu => cl138 p11 p26 hu)
    let p28 := fun hu => cl185 hu p27
    let p29 := fun hu => cl297 p10 hu
    let p30 := fun hu => cl321 hu p2
    let p31 := fun hu => cl394 hu
    let p32 := fun hu => cl210 hu p2
    let p33 := fun hu => cl396 hu
    let p34 := fun hu => cl353 hu a3
    let p35 := of_not_ne (fun hu => cl90 p33 hu p34)
    let p36 := fun hu => cl208 hu p35
    let p37 := of_not_ne (fun hu => cl18 p32 p36 hu)
    let p38 := fun hu => cl206 p37 hu
    let p39 := of_not_ne (fun hu => cl46 p31 hu p38)
    let p40 := fun hu => cl283 p39 hu
    let p41 := of_not_ne (fun hu => cl70 p30 p40 hu)
    let p42 := fun hu => cl320 p41 hu
    let p43 := fun hu => cl286 p39 hu
    let p44 := of_not_ne (fun hu => cl471 hu p28 p29 p42 p43)
    let p45 := fun hu => cl177 p44 hu
    let p46 := of_not_ne (fun hu => cl102 p45 hu p42)
    let p47 := fun hu => cl367 p46 hu
    let p48 := fun hu => cl174 p44 hu
    let p49 := fun hu => cl470 hu a2 a3
    let p50 := fun hu => cl251 hu p27
    let p51 := of_not_ne (fun hu => cl30 p49 hu p50)
    let p52 := fun hu => cl247 p51 hu
    let p53 := of_not_ne (fun hu => cl54 p48 p52 hu)
    let p54 := fun hu => cl296 p53 hu
    cl134 p3 p47 p54
  have cl473 : col 34 = 2 → col 0 ≠ 1 → col 36 = 2 → col 7 ≠ 0 → col 25 ≠ 2 → col 18 ≠ 1 → col 17 ≠ 1 → col 33 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl404 hu a0 a1 a2 a6 a8
    let p1 := of_not_ne (fun hu => cl134 a7 hu p0)
    let p2 := fun hu => cl367 hu p1
    let p3 := of_not_ne (fun hu => cl102 hu p2 a4)
    let p4 := fun hu => cl177 hu p3
    let p5 := fun hu => cl185 hu a0
    let p6 := of_not_ne (fun hu => cl471 p4 p5 hu a4 a5)
    let p7 := fun hu => cl201 hu p6
    let p8 := fun hu => cl395 hu
    let p9 := fun hu => cl327 hu p3
    let p10 := of_not_ne (fun hu => cl74 p9 a5 hu)
    let p11 := fun hu => cl326 p10 hu
    let p12 := of_not_ne (fun hu => cl82 p8 hu p11)
    let p13 := fun hu => cl199 hu p12
    let p14 := of_not_ne (fun hu => cl14 p7 p13 hu)
    let p15 := fun hu => cl164 hu p14
    let p16 := of_not_ne (fun hu => cl2 hu a1 p15)
    let p17 := fun hu => cl168 p16 hu
    let p18 := fun hu => cl251 hu a0
    let p19 := of_not_ne (fun hu => cl30 a3 hu p18)
    let p20 := fun hu => cl241 p19 hu
    let p21 := fun hu => cl257 hu a2
    let p22 := of_not_ne (fun hu => cl34 hu p20 p21)
    let p23 := fun hu => cl213 hu p22
    let p24 := fun hu => cl197 p14 hu
    let p25 := of_not_ne (fun hu => cl22 p23 hu p24)
    let p26 := fun hu => cl220 p25 hu
    let p27 := fun hu => cl347 hu a2
    cl86 p17 p26 p27
  have cl474 : col 36 = 2 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl424 a0 hu a2
    let p2 := fun hu => cl389 hu a1
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := fun hu => cl210 hu p3
    let p5 := fun hu => cl396 hu
    let p6 := fun hu => cl353 hu a2
    let p7 := of_not_ne (fun hu => cl90 p5 hu p6)
    let p8 := fun hu => cl208 hu p7
    let p9 := of_not_ne (fun hu => cl18 p4 p8 hu)
    let p10 := fun hu => cl206 p9 hu
    let p11 := of_not_ne (fun hu => cl46 p0 hu p10)
    let p12 := fun hu => cl286 p11 hu
    let p13 := fun hu => cl321 hu p3
    let p14 := fun hu => cl283 p11 hu
    let p15 := of_not_ne (fun hu => cl70 p13 p14 hu)
    let p16 := fun hu => cl320 p15 hu
    let p17 := fun hu => cl472 hu a0 a1 a2
    let p18 := fun hu => cl470 hu a1 a2
    let p19 := fun hu => cl381 hu p3
    let p20 := fun hu => cl397 hu
    let p21 := fun hu => cl359 hu a2
    let p22 := of_not_ne (fun hu => cl94 p20 hu p21)
    let p23 := fun hu => cl310 hu p22
    let p24 := fun hu => cl473 hu p17 a0 p18 p16 p12 p14 p19 p23
    let p25 := fun hu => cl420 hu p12 p16 p24 p17 a0 p22
    let p26 := fun hu => cl418 hu p24 p17 a0 p22
    let p27 := of_not_ne (fun hu => cl14 hu p25 p26)
    let p28 := of_not_ne (fun hu => cl421 hu p27 p16 p24 p17 a0 p22)
    let p29 := fun hu => cl177 hu p28
    let p30 := fun hu => cl427 hu p29 p12 p16
    let p31 := of_not_ne (fun hu => cl416 p27 p30 hu p17)
    let p32 := fun hu => cl257 hu a0
    let p33 := of_not_ne (fun hu => cl454 p26 p25 p30 p32 hu a2)
    let p34 := fun hu => cl364 p33 hu
    let p35 := of_not_ne (fun hu => cl138 hu p34 p24)
    cl303 p31 p35
  have cl475 : col 3 ≠ 2 → col 3 ≠ 1 → col 8 ≠ 2 → col 0 ≠ 1 → col 28 ≠ 2 → col 34 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl14 hu a1 a0)
    let p1 := of_not_ne (fun hu => cl416 p0 a4 hu a3)
    let p2 := fun hu => cl303 p1 hu
    let p3 := of_not_ne (fun hu => cl454 a0 a1 a4 a2 hu a6)
    let p4 := fun hu => cl364 p3 hu
    cl138 p2 p4 a5
  have cl476 : col 8 = 0 → col 27 ≠ 1 → col 21 ≠ 0 → col 5 ≠ 2 → col 36 ≠ 2 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl255 a0 hu
    let p1 := of_not_ne (fun hu => cl146 p0 hu a4)
    let p2 := fun hu => cl337 hu p1
    let p3 := of_not_ne (fun hu => cl78 hu p2 a5)
    let p4 := fun hu => cl333 p3 hu
    let p5 := fun hu => cl213 hu a0
    let p6 := of_not_ne (fun hu => cl22 p5 hu a3)
    let p7 := fun hu => cl220 p6 hu
    let p8 := of_not_ne (fun hu => cl86 a2 p7 hu)
    let p9 := fun hu => cl344 p8 hu
    cl110 p4 a1 p9
  have cl477 : col 3 = 2 → col 8 ≠ 2 → col 0 ≠ 1 → col 34 ≠ 2 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl164 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a2 p0)
    let p2 := fun hu => cl171 p1 hu
    let p3 := fun hu => cl386 hu a5
    let p4 := of_not_ne (fun hu => cl142 p2 hu p3)
    let p5 := fun hu => cl373 hu p4
    let p6 := fun hu => cl168 p1 hu
    let p7 := fun hu => cl197 a0 hu
    let p8 := fun hu => cl474 hu a4 a5
    let p9 := fun hu => cl341 hu a4
    let p10 := fun hu => cl476 hu p5 p6 p7 p8 p9
    let p11 := of_not_ne (fun hu => cl34 p10 hu a1)
    let p12 := fun hu => cl253 p11 hu
    let p13 := fun hu => cl214 hu p11
    let p14 := fun hu => cl397 hu
    let p15 := fun hu => cl359 hu a5
    let p16 := of_not_ne (fun hu => cl94 p14 hu p15)
    let p17 := of_not_ne (fun hu => cl408 a0 hu p12 p13 a2 p16)
    let p18 := fun hu => cl304 p17 hu
    let p19 := of_not_ne (fun hu => cl138 hu p18 a3)
    let p20 := fun hu => cl363 hu p19
    let p21 := of_not_ne (fun hu => cl22 hu p13 p7)
    let p22 := fun hu => cl216 p21 hu
    let p23 := fun hu => cl395 hu
    let p24 := fun hu => cl200 a0 hu
    let p25 := of_not_ne (fun hu => cl82 p23 hu p24)
    let p26 := fun hu => cl307 hu p25
    let p27 := of_not_ne (fun hu => cl62 p22 p26 hu)
    let p28 := fun hu => cl314 p27 hu
    cl98 p20 p12 p28
  have cl478 : col 3 = 1 → col 28 ≠ 2 → col 18 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl202 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a1)
    let p2 := fun hu => cl330 hu p1
    let p3 := fun hu => cl395 hu
    let p4 := fun hu => cl199 a0 hu
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    let p6 := fun hu => cl326 hu p5
    cl74 p2 a2 p6
  have cl479 : col 8 ≠ 2 → col 0 ≠ 1 → col 28 ≠ 2 → col 34 ≠ 2 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl477 hu a0 a1 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl475 p1 hu a0 a1 a2 a3 a5)
    let p3 := of_not_ne (fun hu => cl478 p2 a2 hu)
    let p4 := fun hu => cl286 hu p3
    let p5 := fun hu => cl341 hu a4
    let p6 := fun hu => cl462 hu p5 a5
    let p7 := fun hu => cl389 hu a4
    let p8 := of_not_ne (fun hu => cl150 hu p6 p7)
    let p9 := fun hu => cl210 hu p8
    let p10 := fun hu => cl396 hu
    let p11 := fun hu => cl353 hu a5
    let p12 := of_not_ne (fun hu => cl90 p10 hu p11)
    let p13 := fun hu => cl208 hu p12
    let p14 := of_not_ne (fun hu => cl18 p9 p13 hu)
    let p15 := fun hu => cl206 p14 hu
    cl46 p0 p4 p15
  have cl480 : col 19 = 1 → col 9 ≠ 1 → col 36 ≠ 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl337 a0 hu
    let p1 := of_not_ne (fun hu => cl146 hu p0 a2)
    let p2 := fun hu => cl267 hu p1
    let p3 := fun hu => cl190 hu a0
    let p4 := of_not_ne (fun hu => cl10 a3 p3 hu)
    let p5 := fun hu => cl188 p4 hu
    cl38 p2 a1 p5
  have cl481 : col 0 ≠ 1 → col 28 ≠ 2 → col 34 ≠ 2 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl470 hu a3 a4
    let p1 := of_not_ne (fun hu => cl479 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => cl242 hu p1
    let p3 := of_not_ne (fun hu => cl30 p0 hu p2)
    let p4 := fun hu => cl244 p3 hu
    let p5 := fun hu => cl474 hu a3 a4
    let p6 := fun hu => cl341 hu a3
    let p7 := fun hu => cl462 hu p6 a4
    let p8 := fun hu => cl389 hu a3
    let p9 := of_not_ne (fun hu => cl150 hu p7 p8)
    let p10 := fun hu => cl192 hu p9
    let p11 := fun hu => cl480 hu p4 p5 p10
    let p12 := of_not_ne (fun hu => cl78 hu p11 p6)
    let p13 := fun hu => cl333 p12 hu
    let p14 := fun hu => cl250 p3 hu
    let p15 := of_not_ne (fun hu => cl138 hu p14 a2)
    let p16 := fun hu => cl303 hu p15
    let p17 := fun hu => cl416 hu a1 p16 a0
    let p18 := fun hu => cl215 hu p1
    let p19 := fun hu => cl397 hu
    let p20 := fun hu => cl359 hu a4
    let p21 := of_not_ne (fun hu => cl94 p19 hu p20)
    let p22 := fun hu => cl310 hu p21
    let p23 := fun hu => cl433 hu p18 p22
    let p24 := of_not_ne (fun hu => cl14 p17 p23 hu)
    let p25 := fun hu => cl164 hu p24
    let p26 := of_not_ne (fun hu => cl2 hu a0 p25)
    let p27 := fun hu => cl171 p26 hu
    let p28 := fun hu => cl386 hu a4
    let p29 := of_not_ne (fun hu => cl142 p27 hu p28)
    let p30 := fun hu => cl373 hu p29
    let p31 := fun hu => cl168 p26 hu
    let p32 := fun hu => cl336 p12 hu
    let p33 := of_not_ne (fun hu => cl146 p32 hu p5)
    let p34 := fun hu => cl346 hu p33
    let p35 := of_not_ne (fun hu => cl86 p31 p34 hu)
    let p36 := fun hu => cl344 p35 hu
    cl110 p13 p30 p36
  have cl482 : col 0 = 1 → col 34 ≠ 2 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl166 a0 hu
    let p1 := fun hu => cl172 a0 hu
    let p2 := fun hu => cl386 hu a3
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl372 hu p3
    let p5 := fun hu => cl169 a0 hu
    let p6 := fun hu => cl431 hu p4 p5 a3
    let p7 := of_not_ne (fun hu => cl58 hu p0 p6)
    let p8 := fun hu => cl303 p7 hu
    let p9 := of_not_ne (fun hu => cl138 p8 hu a1)
    let p10 := fun hu => cl364 hu p9
    let p11 := fun hu => cl378 hu p3
    let p12 := fun hu => cl397 hu
    let p13 := fun hu => cl359 hu a3
    let p14 := of_not_ne (fun hu => cl94 p12 hu p13)
    let p15 := fun hu => cl355 p14 hu
    let p16 := of_not_ne (fun hu => cl122 p11 p15 hu)
    let p17 := fun hu => cl362 hu p16
    let p18 := of_not_ne (fun hu => cl98 hu p10 p17)
    let p19 := fun hu => cl252 hu p18
    let p20 := fun hu => cl474 hu a2 a3
    let p21 := fun hu => cl442 hu p4 p5 p20
    let p22 := fun hu => cl341 hu a2
    let p23 := of_not_ne (fun hu => cl78 hu p21 p22)
    let p24 := fun hu => cl336 p23 hu
    let p25 := of_not_ne (fun hu => cl146 p24 hu p20)
    let p26 := fun hu => cl256 hu p25
    let p27 := fun hu => cl470 hu a2 a3
    let p28 := fun hu => cl250 hu p9
    let p29 := of_not_ne (fun hu => cl30 p27 p28 hu)
    let p30 := fun hu => cl242 p29 hu
    cl34 p19 p26 p30
  have cl483 : col 34 ≠ 2 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl482 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl481 p0 hu a0 a1 a2)
    let p2 := fun hu => cl203 hu p1
    let p3 := fun hu => cl394 hu
    let p4 := fun hu => cl341 hu a1
    let p5 := fun hu => cl462 hu p4 a2
    let p6 := fun hu => cl389 hu a1
    let p7 := of_not_ne (fun hu => cl150 hu p5 p6)
    let p8 := fun hu => cl210 hu p7
    let p9 := fun hu => cl396 hu
    let p10 := fun hu => cl353 hu a2
    let p11 := of_not_ne (fun hu => cl90 p9 hu p10)
    let p12 := fun hu => cl208 hu p11
    let p13 := of_not_ne (fun hu => cl18 p8 p12 hu)
    let p14 := fun hu => cl206 p13 hu
    let p15 := of_not_ne (fun hu => cl46 p3 hu p14)
    let p16 := fun hu => cl286 p15 hu
    let p17 := fun hu => cl321 hu p7
    let p18 := fun hu => cl283 p15 hu
    let p19 := of_not_ne (fun hu => cl70 p17 p18 hu)
    let p20 := fun hu => cl320 p19 hu
    let p21 := of_not_ne (fun hu => cl427 p1 hu p16 p20)
    let p22 := fun hu => cl183 p21 hu
    let p23 := of_not_ne (fun hu => cl138 p22 hu a0)
    let p24 := fun hu => cl364 hu p23
    let p25 := fun hu => cl470 hu a1 a2
    let p26 := fun hu => cl250 hu p23
    let p27 := of_not_ne (fun hu => cl30 p25 p26 hu)
    let p28 := fun hu => cl242 p27 hu
    let p29 := fun hu => cl397 hu
    let p30 := fun hu => cl359 hu a2
    let p31 := of_not_ne (fun hu => cl94 p29 hu p30)
    let p32 := fun hu => cl310 hu p31
    let p33 := of_not_ne (fun hu => cl413 hu p2 p24 p28 p32)
    let p34 := fun hu => cl304 hu p23
    let p35 := fun hu => cl299 hu p1
    let p36 := of_not_ne (fun hu => cl58 hu p34 p35)
    let p37 := fun hu => cl300 p36 hu
    let p38 := fun hu => cl355 p31 hu
    let p39 := of_not_ne (fun hu => cl122 p37 p38 hu)
    cl362 p33 p39
  have cl484 : col 28 = 2 → col 8 ≠ 2 → col 34 = 2 → col 25 ≠ 2 → col 18 ≠ 1 → col 17 ≠ 1 → col 33 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl427 a0 hu a4 a3)
    let p1 := fun hu => cl177 p0 hu
    let p2 := fun hu => cl402 a0 hu a2 a1 a5 a7
    let p3 := of_not_ne (fun hu => cl134 a6 hu p2)
    let p4 := fun hu => cl367 hu p3
    cl102 p1 p4 a3
  have cl485 : col 1 = 0 → col 13 ≠ 1 → col 25 ≠ 2 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl177 a0 hu
    let p1 := of_not_ne (fun hu => cl102 p0 hu a2)
    let p2 := fun hu => cl367 p1 hu
    let p3 := fun hu => cl174 a0 hu
    let p4 := of_not_ne (fun hu => cl54 p3 a1 hu)
    let p5 := fun hu => cl296 p4 hu
    cl134 a3 p2 p5
  have cl486 : col 0 = 0 → col 5 ≠ 2 → col 8 = 0 → col 36 ≠ 2 → col 19 ≠ 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl168 a0 hu
    let p1 := of_not_ne (fun hu => cl476 a2 hu p0 a1 a3 a4)
    let p2 := fun hu => cl171 a0 hu
    let p3 := of_not_ne (fun hu => cl142 p2 hu a5)
    cl373 p1 p3
  have cl487 : col 8 ≠ 2 → col 38 = 2 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl470 hu a1 a2
    let p1 := of_not_ne (fun hu => cl483 hu a1 a2)
    let p2 := fun hu => cl251 hu p1
    let p3 := of_not_ne (fun hu => cl30 p0 hu p2)
    let p4 := fun hu => cl247 p3 hu
    let p5 := fun hu => cl341 hu a1
    let p6 := fun hu => cl462 hu p5 a2
    let p7 := fun hu => cl389 hu a1
    let p8 := of_not_ne (fun hu => cl150 hu p6 p7)
    let p9 := fun hu => cl321 hu p8
    let p10 := fun hu => cl394 hu
    let p11 := fun hu => cl210 hu p8
    let p12 := fun hu => cl396 hu
    let p13 := fun hu => cl353 hu a2
    let p14 := of_not_ne (fun hu => cl90 p12 hu p13)
    let p15 := fun hu => cl208 hu p14
    let p16 := of_not_ne (fun hu => cl18 p11 p15 hu)
    let p17 := fun hu => cl206 p16 hu
    let p18 := of_not_ne (fun hu => cl46 p10 hu p17)
    let p19 := fun hu => cl283 p18 hu
    let p20 := of_not_ne (fun hu => cl70 p9 p19 hu)
    let p21 := fun hu => cl320 p20 hu
    let p22 := fun hu => cl381 hu p8
    let p23 := fun hu => cl485 hu p4 p21 p22
    let p24 := fun hu => cl185 hu p1
    let p25 := fun hu => cl286 p18 hu
    let p26 := of_not_ne (fun hu => cl471 p23 p24 hu p21 p25)
    let p27 := fun hu => cl201 hu p26
    let p28 := fun hu => cl397 hu
    let p29 := fun hu => cl359 hu a2
    let p30 := of_not_ne (fun hu => cl94 p28 hu p29)
    let p31 := fun hu => cl310 hu p30
    let p32 := fun hu => cl484 hu a0 p1 p21 p25 p19 p22 p31
    let p33 := fun hu => cl478 hu p32 p25
    let p34 := of_not_ne (fun hu => cl14 p27 p33 hu)
    let p35 := fun hu => cl197 p34 hu
    let p36 := fun hu => cl241 p3 hu
    let p37 := of_not_ne (fun hu => cl34 hu p36 a0)
    let p38 := fun hu => cl474 hu a1 a2
    let p39 := fun hu => cl386 hu a2
    let p40 := fun hu => cl486 hu p35 p37 p38 p5 p39
    let p41 := fun hu => cl297 hu p26
    let p42 := fun hu => cl305 hu p1
    let p43 := of_not_ne (fun hu => cl58 p41 hu p42)
    let p44 := fun hu => cl166 hu p43
    let p45 := fun hu => cl164 hu p34
    cl2 p40 p44 p45
  have cl488 : col 38 = 2 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl470 hu a0 a1
    let p1 := of_not_ne (fun hu => cl487 hu a0 a1)
    let p2 := fun hu => cl242 hu p1
    let p3 := of_not_ne (fun hu => cl30 p0 hu p2)
    let p4 := fun hu => cl244 p3 hu
    let p5 := fun hu => cl474 hu a0 a1
    let p6 := fun hu => cl341 hu a0
    let p7 := fun hu => cl462 hu p6 a1
    let p8 := fun hu => cl389 hu a0
    let p9 := of_not_ne (fun hu => cl150 hu p7 p8)
    let p10 := fun hu => cl192 hu p9
    let p11 := fun hu => cl480 hu p4 p5 p10
    let p12 := of_not_ne (fun hu => cl78 hu p11 p6)
    let p13 := fun hu => cl333 p12 hu
    let p14 := fun hu => cl247 p3 hu
    let p15 := fun hu => cl321 hu p9
    let p16 := fun hu => cl394 hu
    let p17 := fun hu => cl210 hu p9
    let p18 := fun hu => cl396 hu
    let p19 := fun hu => cl353 hu a1
    let p20 := of_not_ne (fun hu => cl90 p18 hu p19)
    let p21 := fun hu => cl208 hu p20
    let p22 := of_not_ne (fun hu => cl18 p17 p21 hu)
    let p23 := fun hu => cl206 p22 hu
    let p24 := of_not_ne (fun hu => cl46 p16 hu p23)
    let p25 := fun hu => cl283 p24 hu
    let p26 := of_not_ne (fun hu => cl70 p15 p25 hu)
    let p27 := fun hu => cl320 p26 hu
    let p28 := fun hu => cl381 hu p9
    let p29 := fun hu => cl485 hu p14 p27 p28
    let p30 := of_not_ne (fun hu => cl483 hu a0 a1)
    let p31 := fun hu => cl185 hu p30
    let p32 := fun hu => cl286 p24 hu
    let p33 := of_not_ne (fun hu => cl471 p29 p31 hu p27 p32)
    let p34 := fun hu => cl297 hu p33
    let p35 := fun hu => cl305 hu p30
    let p36 := of_not_ne (fun hu => cl58 p34 hu p35)
    let p37 := fun hu => cl166 hu p36
    let p38 := fun hu => cl201 hu p33
    let p39 := fun hu => cl215 hu p1
    let p40 := fun hu => cl397 hu
    let p41 := fun hu => cl359 hu a1
    let p42 := of_not_ne (fun hu => cl94 p40 hu p41)
    let p43 := fun hu => cl310 hu p42
    let p44 := fun hu => cl433 hu p39 p43
    let p45 := of_not_ne (fun hu => cl14 p38 p44 hu)
    let p46 := fun hu => cl164 hu p45
    let p47 := of_not_ne (fun hu => cl2 hu p37 p46)
    let p48 := fun hu => cl171 p47 hu
    let p49 := fun hu => cl386 hu a1
    let p50 := of_not_ne (fun hu => cl142 p48 hu p49)
    let p51 := fun hu => cl373 hu p50
    let p52 := fun hu => cl168 p47 hu
    let p53 := fun hu => cl336 p12 hu
    let p54 := of_not_ne (fun hu => cl146 p53 hu p5)
    let p55 := fun hu => cl346 hu p54
    let p56 := of_not_ne (fun hu => cl86 p52 p55 hu)
    let p57 := fun hu => cl344 p56 hu
    cl110 p13 p51 p57
  have cl489 : col 38 = 1 → col 19 ≠ 2 → col 36 ≠ 2 → col 27 ≠ 1 → col 21 ≠ 0 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl340 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu p0 a1)
    let p2 := fun hu => cl336 p1 hu
    let p3 := of_not_ne (fun hu => cl146 p2 hu a2)
    let p4 := fun hu => cl346 hu p3
    let p5 := fun hu => cl277 hu a0
    let p6 := of_not_ne (fun hu => cl42 hu p5 a5)
    let p7 := fun hu => cl273 p6 hu
    let p8 := of_not_ne (fun hu => cl110 p7 a3 hu)
    let p9 := fun hu => cl344 hu p8
    cl86 a4 p4 p9
  have cl490 : col 25 = 0 → col 17 ≠ 2 → col 18 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl318 hu a0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a1)
    let p3 := fun hu => cl283 hu p2
    let p4 := fun hu => cl327 hu a0
    let p5 := of_not_ne (fun hu => cl74 p4 a2 hu)
    let p6 := fun hu => cl287 hu p5
    cl46 p0 p3 p6
  have cl491 : col 8 = 1 → col 14 ≠ 1 → col 3 = 2 → col 0 ≠ 1 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl253 a0 hu
    let p1 := fun hu => cl214 hu a0
    cl408 a2 a1 p0 p1 a3 a4
  have cl492 : col 14 ≠ 1 → col 13 ≠ 0 → col 1 ≠ 1 → col 8 ≠ 0 → col 3 = 2 → col 0 ≠ 1 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl355 a6 hu
    let p1 := fun hu => cl164 hu a4
    let p2 := of_not_ne (fun hu => cl2 hu a5 p1)
    let p3 := fun hu => cl165 p2 hu
    let p4 := of_not_ne (fun hu => cl58 p3 a0 hu)
    let p5 := fun hu => cl302 p4 hu
    let p6 := of_not_ne (fun hu => cl122 hu p0 p5)
    let p7 := fun hu => cl360 hu p6
    let p8 := fun hu => cl491 hu a0 a4 a5 a6
    let p9 := of_not_ne (fun hu => cl34 a3 p8 hu)
    let p10 := fun hu => cl254 p9 hu
    let p11 := of_not_ne (fun hu => cl98 p7 hu p10)
    let p12 := fun hu => cl364 p11 hu
    let p13 := fun hu => cl305 p4 hu
    let p14 := of_not_ne (fun hu => cl138 hu p12 p13)
    let p15 := fun hu => cl183 hu p14
    let p16 := of_not_ne (fun hu => cl6 p15 a2 hu)
    let p17 := fun hu => cl242 hu p9
    let p18 := fun hu => cl436 hu p15 p17 p12
    let p19 := of_not_ne (fun hu => cl54 a1 p18 hu)
    cl176 p16 p19
  have cl493 : col 25 = 1 → col 25 ≠ 0 → col 33 ≠ 2 → col 8 ≠ 0 → col 3 = 2 → col 0 ≠ 1 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl367 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu p0 a2)
    let p2 := fun hu => cl294 hu p1
    let p3 := fun hu => cl178 hu a0
    let p4 := of_not_ne (fun hu => cl492 hu p2 p3 a3 a4 a5 a6)
    let p5 := fun hu => cl434 hu a4 p4 p0
    let p6 := fun hu => cl304 p4 hu
    let p7 := of_not_ne (fun hu => cl435 p1 p5 a4 p4 hu p6)
    let p8 := fun hu => cl242 p7 hu
    let p9 := of_not_ne (fun hu => cl34 a3 hu p8)
    let p10 := fun hu => cl214 hu p9
    let p11 := fun hu => cl197 a4 hu
    let p12 := of_not_ne (fun hu => cl22 hu p10 p11)
    let p13 := fun hu => cl216 p12 hu
    let p14 := fun hu => cl310 hu a6
    let p15 := fun hu => cl203 a4 hu
    let p16 := fun hu => cl61 p4 hu
    let p17 := of_not_ne (fun hu => cl405 a4 p15 a1 p16 hu a5)
    let p18 := fun hu => cl185 p17 hu
    let p19 := of_not_ne (fun hu => cl138 hu p6 p18)
    let p20 := fun hu => cl363 hu p19
    let p21 := fun hu => cl253 p9 hu
    let p22 := of_not_ne (fun hu => cl98 p20 p21 hu)
    let p23 := fun hu => cl314 hu p22
    cl62 p13 p14 p23
  have cl494 : col 19 ≠ 2 → col 36 ≠ 2 → col 3 = 2 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl395 hu
    let p1 := fun hu => cl200 a2 hu
    let p2 := of_not_ne (fun hu => cl82 p0 hu p1)
    let p3 := fun hu => cl325 hu p2
    let p4 := fun hu => cl164 hu a2
    let p5 := of_not_ne (fun hu => cl2 hu a3 p4)
    let p6 := fun hu => cl171 p5 hu
    let p7 := fun hu => cl386 hu a4
    let p8 := of_not_ne (fun hu => cl142 p6 hu p7)
    let p9 := fun hu => cl373 hu p8
    let p10 := fun hu => cl168 p5 hu
    let p11 := fun hu => cl281 hu a4
    let p12 := fun hu => cl489 hu a0 a1 p9 p10 p11
    let p13 := fun hu => cl488 hu a4
    let p14 := of_not_ne (fun hu => cl154 hu p12 p13)
    let p15 := fun hu => cl387 hu p14
    let p16 := fun hu => cl462 hu a0 a4
    let p17 := of_not_ne (fun hu => cl150 p15 p16 hu)
    let p18 := fun hu => cl323 hu p17
    let p19 := fun hu => cl490 hu p18 p3
    let p20 := fun hu => cl383 hu p17
    let p21 := fun hu => cl197 a2 hu
    let p22 := fun hu => cl486 p5 p21 hu a1 a0 p7
    let p23 := fun hu => cl397 hu
    let p24 := fun hu => cl359 hu a4
    let p25 := of_not_ne (fun hu => cl94 p23 hu p24)
    let p26 := fun hu => cl493 hu p19 p20 p22 a2 a3 p25
    let p27 := of_not_ne (fun hu => cl102 p19 p26 hu)
    let p28 := fun hu => cl329 hu p27
    let p29 := of_not_ne (fun hu => cl74 hu p3 p28)
    let p30 := fun hu => cl330 p29 hu
    let p31 := fun hu => cl203 a2 hu
    let p32 := of_not_ne (fun hu => cl114 p30 hu p31)
    let p33 := fun hu => cl181 hu p32
    let p34 := fun hu => cl179 hu p27
    let p35 := of_not_ne (fun hu => cl6 hu p33 p34)
    let p36 := of_not_ne (fun hu => cl405 a2 p31 p19 hu p34 a3)
    let p37 := fun hu => cl61 hu p36
    let p38 := of_not_ne (fun hu => cl492 p37 hu p33 p22 a2 a3 p25)
    cl174 p35 p38
  have cl495 : col 37 = 1 → col 34 = 0 → col 34 ≠ 1 → col 7 ≠ 2 → col 2 ≠ 2 → col 3 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl193 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a4)
    let p2 := fun hu => cl186 p1 hu
    let p3 := fun hu => cl395 hu
    let p4 := fun hu => cl200 a5 hu
    let p5 := of_not_ne (fun hu => cl82 p3 hu p4)
    let p6 := fun hu => cl325 hu p5
    let p7 := fun hu => cl203 a5 hu
    cl445 a1 p2 p6 p7 a3 a2 a0
  have cl496 : col 25 = 2 → col 1 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl395 hu
    let p1 := fun hu => cl200 a2 hu
    let p2 := of_not_ne (fun hu => cl82 p0 hu p1)
    let p3 := fun hu => cl325 hu p2
    let p4 := fun hu => cl329 hu a0
    let p5 := of_not_ne (fun hu => cl74 hu p3 p4)
    let p6 := fun hu => cl179 hu a0
    let p7 := of_not_ne (fun hu => cl6 a1 hu p6)
    let p8 := fun hu => cl181 p7 hu
    let p9 := fun hu => cl203 a2 hu
    let p10 := of_not_ne (fun hu => cl114 hu p8 p9)
    cl330 p5 p10
  have cl497 : col 8 ≠ 0 → col 14 ≠ 1 → col 37 ≠ 0 → col 2 ≠ 2 → col 3 = 2 → col 0 ≠ 1 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl355 a6 hu
    let p1 := fun hu => cl164 hu a4
    let p2 := of_not_ne (fun hu => cl2 hu a5 p1)
    let p3 := fun hu => cl165 p2 hu
    let p4 := of_not_ne (fun hu => cl58 p3 a1 hu)
    let p5 := fun hu => cl302 p4 hu
    let p6 := of_not_ne (fun hu => cl122 hu p0 p5)
    let p7 := fun hu => cl360 hu p6
    let p8 := fun hu => cl491 hu a1 a4 a5 a6
    let p9 := of_not_ne (fun hu => cl34 a0 p8 hu)
    let p10 := fun hu => cl254 p9 hu
    let p11 := of_not_ne (fun hu => cl98 p7 hu p10)
    let p12 := fun hu => cl364 p11 hu
    let p13 := fun hu => cl305 p4 hu
    let p14 := of_not_ne (fun hu => cl138 hu p12 p13)
    let p15 := fun hu => cl242 hu p9
    let p16 := fun hu => cl495 hu p14 p12 p15 a3 a4
    let p17 := of_not_ne (fun hu => cl150 a2 p16 hu)
    let p18 := fun hu => cl323 hu p17
    let p19 := fun hu => cl395 hu
    let p20 := fun hu => cl200 a4 hu
    let p21 := of_not_ne (fun hu => cl82 p19 hu p20)
    let p22 := fun hu => cl325 hu p21
    let p23 := fun hu => cl490 hu p18 p22
    let p24 := fun hu => cl383 hu p17
    let p25 := fun hu => cl493 hu p23 p24 a0 a4 a5 a6
    let p26 := fun hu => cl183 hu p14
    let p27 := fun hu => cl496 hu p26 a4
    cl102 p23 p25 p27
  have cl498 : col 37 = 1 → col 34 = 0 → col 9 ≠ 1 → col 2 ≠ 2 → col 3 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl193 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a3)
    let p2 := fun hu => cl186 p1 hu
    let p3 := fun hu => cl139 a1 hu
    let p4 := of_not_ne (fun hu => cl495 a0 a1 p3 hu a3 a4)
    let p5 := fun hu => cl245 p4 hu
    cl38 p2 a2 p5
  have cl499 : col 34 = 0 → col 9 ≠ 1 → col 37 ≠ 0 → col 2 ≠ 2 → col 3 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl498 hu a0 a1 a3 a4
    let p1 := of_not_ne (fun hu => cl150 a2 p0 hu)
    let p2 := fun hu => cl323 hu p1
    let p3 := fun hu => cl395 hu
    let p4 := fun hu => cl200 a4 hu
    let p5 := of_not_ne (fun hu => cl82 p3 hu p4)
    let p6 := fun hu => cl325 hu p5
    let p7 := fun hu => cl490 hu p2 p6
    let p8 := fun hu => cl183 hu a0
    let p9 := fun hu => cl496 hu p8 a4
    let p10 := of_not_ne (fun hu => cl102 p7 hu p9)
    let p11 := fun hu => cl367 p10 hu
    let p12 := fun hu => cl383 hu p1
    let p13 := of_not_ne (fun hu => cl134 hu p11 p12)
    let p14 := fun hu => cl294 hu p13
    let p15 := fun hu => cl178 hu p10
    let p16 := of_not_ne (fun hu => cl6 p8 p15 hu)
    let p17 := fun hu => cl176 p16 hu
    let p18 := of_not_ne (fun hu => cl54 p14 hu p17)
    let p19 := fun hu => cl289 hu p18
    let p20 := fun hu => cl293 hu p1
    let p21 := of_not_ne (fun hu => cl50 hu p19 p20)
    let p22 := fun hu => cl258 hu p21
    let p23 := fun hu => cl139 a0 hu
    let p24 := of_not_ne (fun hu => cl436 p18 p8 hu p23)
    let p25 := fun hu => cl245 p24 hu
    cl38 p22 a1 p25
  have cl500 : col 14 ≠ 1 → col 37 ≠ 0 → col 2 ≠ 2 → col 36 ≠ 2 → col 3 = 2 → col 0 ≠ 1 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl497 hu a0 a1 a2 a4 a5 a6)
    let p1 := fun hu => cl255 p0 hu
    let p2 := of_not_ne (fun hu => cl146 p1 hu a3)
    let p3 := fun hu => cl268 hu p2
    let p4 := fun hu => cl240 hu p0
    let p5 := fun hu => cl499 hu p3 a1 a2 a4
    let p6 := fun hu => cl164 hu a4
    let p7 := of_not_ne (fun hu => cl2 hu a5 p6)
    let p8 := fun hu => cl165 p7 hu
    let p9 := of_not_ne (fun hu => cl58 p8 a0 hu)
    let p10 := fun hu => cl305 p9 hu
    let p11 := of_not_ne (fun hu => cl138 p5 hu p10)
    let p12 := fun hu => cl250 hu p11
    let p13 := of_not_ne (fun hu => cl30 p4 p12 hu)
    let p14 := fun hu => cl245 p13 hu
    let p15 := of_not_ne (fun hu => cl38 hu p3 p14)
    let p16 := fun hu => cl186 hu p15
    let p17 := of_not_ne (fun hu => cl10 p16 hu a2)
    let p18 := fun hu => cl193 p17 hu
    let p19 := of_not_ne (fun hu => cl150 a1 p18 hu)
    let p20 := fun hu => cl323 hu p19
    let p21 := fun hu => cl395 hu
    let p22 := fun hu => cl200 a4 hu
    let p23 := of_not_ne (fun hu => cl82 p21 hu p22)
    let p24 := fun hu => cl325 hu p23
    let p25 := fun hu => cl490 hu p20 p24
    let p26 := fun hu => cl258 p15 hu
    let p27 := fun hu => cl293 hu p19
    let p28 := of_not_ne (fun hu => cl50 p26 hu p27)
    let p29 := fun hu => cl289 p28 hu
    let p30 := fun hu => cl248 p13 hu
    let p31 := of_not_ne (fun hu => cl54 hu p29 p30)
    let p32 := fun hu => cl174 hu p31
    let p33 := fun hu => cl496 hu p32 a4
    let p34 := of_not_ne (fun hu => cl102 p25 hu p33)
    let p35 := fun hu => cl294 p31 hu
    let p36 := fun hu => cl383 hu p19
    let p37 := of_not_ne (fun hu => cl134 p35 hu p36)
    cl367 p34 p37
  have cl501 : col 34 = 2 → col 14 = 1 → col 37 ≠ 0 → col 2 ≠ 2 → col 3 = 2 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl203 a4 hu
    let p1 := fun hu => cl61 a1 hu
    let p2 := fun hu => cl185 hu a0
    let p3 := of_not_ne (fun hu => cl405 a4 p0 hu p1 p2 a5)
    let p4 := fun hu => cl395 hu
    let p5 := fun hu => cl200 a4 hu
    let p6 := of_not_ne (fun hu => cl82 p4 hu p5)
    let p7 := fun hu => cl325 hu p6
    let p8 := of_not_ne (fun hu => cl490 p3 hu p7)
    let p9 := fun hu => cl323 p8 hu
    let p10 := of_not_ne (fun hu => cl150 a2 hu p9)
    let p11 := fun hu => cl193 hu p10
    let p12 := of_not_ne (fun hu => cl10 hu p11 a3)
    let p13 := fun hu => cl186 p12 hu
    let p14 := fun hu => cl177 hu p3
    let p15 := fun hu => cl251 hu a0
    let p16 := fun hu => cl141 hu a0
    let p17 := fun hu => cl436 hu p14 p15 p16
    let p18 := fun hu => cl382 hu p10
    let p19 := fun hu => cl434 hu a4 a1 p18
    let p20 := of_not_ne (fun hu => cl54 hu p17 p19)
    let p21 := fun hu => cl246 hu p20
    let p22 := of_not_ne (fun hu => cl30 p21 hu p15)
    let p23 := fun hu => cl244 p22 hu
    let p24 := fun hu => cl288 hu p20
    let p25 := fun hu => cl292 hu p10
    let p26 := of_not_ne (fun hu => cl50 p24 p25 hu)
    let p27 := fun hu => cl260 hu p26
    cl38 p13 p23 p27
  have cl502 : col 36 ≠ 2 → col 3 = 2 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl164 hu a1
    let p1 := of_not_ne (fun hu => cl2 hu a2 p0)
    let p2 := fun hu => cl171 p1 hu
    let p3 := fun hu => cl386 hu a3
    let p4 := of_not_ne (fun hu => cl142 p2 hu p3)
    let p5 := fun hu => cl373 hu p4
    let p6 := of_not_ne (fun hu => cl494 hu a0 a1 a2 a3)
    let p7 := fun hu => cl335 p6 hu
    let p8 := of_not_ne (fun hu => cl110 hu p5 p7)
    let p9 := fun hu => cl273 hu p8
    let p10 := fun hu => cl281 hu a3
    let p11 := of_not_ne (fun hu => cl42 p9 hu p10)
    let p12 := fun hu => cl277 p11 hu
    let p13 := fun hu => cl488 hu a3
    let p14 := of_not_ne (fun hu => cl154 hu p12 p13)
    let p15 := fun hu => cl387 hu p14
    let p16 := fun hu => cl191 hu p6
    let p17 := fun hu => cl397 hu
    let p18 := fun hu => cl359 hu a3
    let p19 := of_not_ne (fun hu => cl94 p17 hu p18)
    let p20 := of_not_ne (fun hu => cl500 hu p15 p16 a0 a1 a2 p19)
    let p21 := fun hu => cl304 p20 hu
    let p22 := fun hu => cl501 hu p20 p15 p16 a1 a2
    let p23 := of_not_ne (fun hu => cl138 hu p21 p22)
    let p24 := of_not_ne (fun hu => cl499 p23 hu p15 p16 a1)
    let p25 := fun hu => cl268 p24 hu
    let p26 := of_not_ne (fun hu => cl146 hu p25 a0)
    let p27 := fun hu => cl255 hu p26
    let p28 := fun hu => cl249 hu p23
    let p29 := fun hu => cl244 hu p24
    let p30 := of_not_ne (fun hu => cl30 p28 p29 hu)
    let p31 := fun hu => cl242 p30 hu
    let p32 := of_not_ne (fun hu => cl34 p27 hu p31)
    let p33 := fun hu => cl214 hu p32
    let p34 := fun hu => cl197 a1 hu
    let p35 := of_not_ne (fun hu => cl22 hu p33 p34)
    let p36 := fun hu => cl216 p35 hu
    let p37 := fun hu => cl395 hu
    let p38 := fun hu => cl200 a1 hu
    let p39 := of_not_ne (fun hu => cl82 p37 hu p38)
    let p40 := fun hu => cl307 hu p39
    let p41 := fun hu => cl363 hu p23
    let p42 := fun hu => cl253 p32 hu
    let p43 := of_not_ne (fun hu => cl98 p41 p42 hu)
    let p44 := fun hu => cl314 hu p43
    cl62 p36 p40 p44
  have cl503 : col 3 = 2 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl502 hu a0 a1 a2)
    let p1 := fun hu => cl397 hu
    let p2 := fun hu => cl359 hu a2
    let p3 := of_not_ne (fun hu => cl94 p1 hu p2)
    let p4 := of_not_ne (fun hu => cl418 a0 hu a1 p0 p3)
    let p5 := fun hu => cl203 a0 hu
    let p6 := fun hu => cl305 hu p4
    let p7 := fun hu => cl185 hu p4
    let p8 := of_not_ne (fun hu => cl405 a0 p5 hu p6 p7 a1)
    let p9 := fun hu => cl104 p8 hu
    let p10 := fun hu => cl395 hu
    let p11 := fun hu => cl200 a0 hu
    let p12 := of_not_ne (fun hu => cl82 p10 hu p11)
    let p13 := fun hu => cl325 hu p12
    let p14 := of_not_ne (fun hu => cl490 p8 hu p13)
    let p15 := fun hu => cl73 hu p14
    let p16 := fun hu => cl366 p8 hu
    let p17 := fun hu => cl307 hu p12
    let p18 := of_not_ne (fun hu => cl473 p4 a1 p0 hu p9 p13 p15 p16 p17)
    let p19 := fun hu => cl422 a1 p0 hu p3
    let p20 := fun hu => cl323 p14 hu
    let p21 := of_not_ne (fun hu => cl150 hu p19 p20)
    cl469 a1 p0 p18 p21 a2
  have cl504 : col 36 = 2 → col 34 = 2 → col 37 = 0 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl321 hu a2
    let p1 := fun hu => cl394 hu
    let p2 := fun hu => cl210 hu a2
    let p3 := fun hu => cl396 hu
    let p4 := fun hu => cl353 hu a4
    let p5 := of_not_ne (fun hu => cl90 p3 hu p4)
    let p6 := fun hu => cl208 hu p5
    let p7 := of_not_ne (fun hu => cl18 p2 p6 hu)
    let p8 := fun hu => cl206 p7 hu
    let p9 := of_not_ne (fun hu => cl46 p1 hu p8)
    let p10 := fun hu => cl283 p9 hu
    let p11 := of_not_ne (fun hu => cl70 p0 p10 hu)
    let p12 := fun hu => cl469 a3 a0 hu a2 a4
    let p13 := fun hu => cl286 p9 hu
    let p14 := fun hu => cl381 hu a2
    let p15 := fun hu => cl397 hu
    let p16 := fun hu => cl359 hu a4
    let p17 := of_not_ne (fun hu => cl94 p15 hu p16)
    let p18 := fun hu => cl310 hu p17
    let p19 := of_not_ne (fun hu => cl473 a1 a3 a0 p12 hu p13 p10 p14 p18)
    cl320 p11 p19
  have cl505 : col 1 ≠ 0 → col 1 ≠ 2 → col 25 ≠ 2 → col 18 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl427 hu a0 a3 a2
    let p1 := fun hu => cl478 hu p0 a3
    let p2 := of_not_ne (fun hu => cl14 hu p1 a4)
    let p3 := of_not_ne (fun hu => cl471 a0 a1 hu a2 a3)
    cl201 p2 p3
  have cl506 : col 34 = 2 → col 37 = 0 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl192 hu a1
    let p1 := fun hu => cl185 hu a0
    let p2 := fun hu => cl321 hu a1
    let p3 := fun hu => cl394 hu
    let p4 := fun hu => cl210 hu a1
    let p5 := fun hu => cl396 hu
    let p6 := fun hu => cl353 hu a3
    let p7 := of_not_ne (fun hu => cl90 p5 hu p6)
    let p8 := fun hu => cl208 hu p7
    let p9 := of_not_ne (fun hu => cl18 p4 p8 hu)
    let p10 := fun hu => cl206 p9 hu
    let p11 := of_not_ne (fun hu => cl46 p3 hu p10)
    let p12 := fun hu => cl283 p11 hu
    let p13 := of_not_ne (fun hu => cl70 p2 p12 hu)
    let p14 := fun hu => cl320 p13 hu
    let p15 := fun hu => cl286 p11 hu
    let p16 := fun hu => cl503 hu a2 a3
    let p17 := of_not_ne (fun hu => cl505 hu p1 p14 p15 p16)
    let p18 := fun hu => cl381 hu a1
    let p19 := of_not_ne (fun hu => cl485 p17 hu p14 p18)
    let p20 := fun hu => cl247 hu p19
    let p21 := fun hu => cl251 hu a0
    let p22 := of_not_ne (fun hu => cl30 hu p20 p21)
    let p23 := fun hu => cl243 p22 hu
    let p24 := fun hu => cl291 hu a1
    let p25 := fun hu => cl289 hu p19
    let p26 := of_not_ne (fun hu => cl50 p24 p25 hu)
    let p27 := fun hu => cl260 hu p26
    let p28 := of_not_ne (fun hu => cl38 p23 hu p27)
    let p29 := fun hu => cl187 hu p28
    let p30 := of_not_ne (fun hu => cl10 p0 p29 hu)
    let p31 := fun hu => cl504 hu a0 a1 a2 a3
    let p32 := fun hu => cl461 hu p23 p31 p29
    let p33 := fun hu => cl387 a1 hu
    let p34 := fun hu => cl488 hu a3
    let p35 := of_not_ne (fun hu => cl154 p33 hu p34)
    let p36 := fun hu => cl340 hu p35
    let p37 := of_not_ne (fun hu => cl78 p32 p36 hu)
    cl191 p30 p37
  have cl507 : col 9 ≠ 0 → col 9 ≠ 2 → col 36 ≠ 2 → col 19 ≠ 1 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl38 a0 hu a1)
    let p1 := fun hu => cl187 hu p0
    let p2 := of_not_ne (fun hu => cl10 a4 p1 hu)
    let p3 := fun hu => cl461 hu a0 a2 p1
    let p4 := of_not_ne (fun hu => cl78 p3 a3 hu)
    cl191 p2 p4
  have cl508 : col 1 = 0 → col 37 = 0 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl183 a0 hu
    let p1 := fun hu => cl506 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl304 hu p2
    let p4 := fun hu => cl387 a1 hu
    let p5 := fun hu => cl488 hu a3
    let p6 := of_not_ne (fun hu => cl154 p4 hu p5)
    let p7 := fun hu => cl277 hu p6
    let p8 := fun hu => cl281 hu a3
    let p9 := of_not_ne (fun hu => cl42 hu p7 p8)
    let p10 := fun hu => cl273 p9 hu
    let p11 := fun hu => cl291 hu a1
    let p12 := fun hu => cl321 hu a1
    let p13 := fun hu => cl394 hu
    let p14 := fun hu => cl210 hu a1
    let p15 := fun hu => cl396 hu
    let p16 := fun hu => cl353 hu a3
    let p17 := of_not_ne (fun hu => cl90 p15 hu p16)
    let p18 := fun hu => cl208 hu p17
    let p19 := of_not_ne (fun hu => cl18 p14 p18 hu)
    let p20 := fun hu => cl206 p19 hu
    let p21 := of_not_ne (fun hu => cl46 p13 hu p20)
    let p22 := fun hu => cl283 p21 hu
    let p23 := of_not_ne (fun hu => cl70 p12 p22 hu)
    let p24 := fun hu => cl320 p23 hu
    let p25 := fun hu => cl381 hu a1
    let p26 := of_not_ne (fun hu => cl485 a0 hu p24 p25)
    let p27 := fun hu => cl289 hu p26
    let p28 := of_not_ne (fun hu => cl50 p11 p27 hu)
    let p29 := fun hu => cl260 hu p28
    let p30 := fun hu => cl7 a0 hu
    let p31 := fun hu => cl177 a0 hu
    let p32 := fun hu => cl397 hu
    let p33 := fun hu => cl359 hu a3
    let p34 := of_not_ne (fun hu => cl94 p32 hu p33)
    let p35 := fun hu => cl414 p2 p30 p31 a2 hu p34
    let p36 := fun hu => cl340 hu p6
    let p37 := fun hu => cl192 hu a1
    let p38 := of_not_ne (fun hu => cl507 hu p29 p35 p36 p37)
    let p39 := fun hu => cl267 p38 hu
    let p40 := of_not_ne (fun hu => cl146 p39 hu p35)
    let p41 := fun hu => cl346 hu p40
    let p42 := fun hu => cl431 hu p10 p41 a3
    let p43 := of_not_ne (fun hu => cl58 hu p3 p42)
    let p44 := fun hu => cl300 p43 hu
    let p45 := fun hu => cl355 p34 hu
    let p46 := fun hu => cl503 hu a2 a3
    let p47 := fun hu => cl364 hu p2
    let p48 := fun hu => cl243 hu p38
    let p49 := fun hu => cl250 hu p2
    let p50 := of_not_ne (fun hu => cl30 p48 p49 hu)
    let p51 := fun hu => cl242 p50 hu
    let p52 := fun hu => cl310 hu p34
    let p53 := of_not_ne (fun hu => cl413 hu p46 p47 p51 p52)
    let p54 := fun hu => cl362 p53 hu
    cl122 p44 p45 p54
  have cl509 : col 37 = 0 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl291 hu a0
    let p1 := fun hu => cl508 hu a0 a1 a2
    let p2 := fun hu => cl394 hu
    let p3 := fun hu => cl210 hu a0
    let p4 := fun hu => cl396 hu
    let p5 := fun hu => cl353 hu a2
    let p6 := of_not_ne (fun hu => cl90 p4 hu p5)
    let p7 := fun hu => cl208 hu p6
    let p8 := of_not_ne (fun hu => cl18 p3 p7 hu)
    let p9 := fun hu => cl206 p8 hu
    let p10 := of_not_ne (fun hu => cl46 p2 hu p9)
    let p11 := fun hu => cl286 p10 hu
    let p12 := fun hu => cl321 hu a0
    let p13 := fun hu => cl283 p10 hu
    let p14 := of_not_ne (fun hu => cl70 p12 p13 hu)
    let p15 := fun hu => cl320 p14 hu
    let p16 := fun hu => cl427 hu p1 p11 p15
    let p17 := fun hu => cl478 hu p16 p11
    let p18 := fun hu => cl503 hu a1 a2
    let p19 := of_not_ne (fun hu => cl14 hu p17 p18)
    let p20 := of_not_ne (fun hu => cl416 p19 p16 hu a1)
    let p21 := fun hu => cl303 p20 hu
    let p22 := fun hu => cl506 hu a0 a1 a2
    let p23 := of_not_ne (fun hu => cl138 p21 hu p22)
    let p24 := fun hu => cl250 hu p23
    let p25 := of_not_ne (fun hu => cl475 p18 p17 hu a1 p16 p22 a2)
    let p26 := fun hu => cl242 hu p25
    let p27 := of_not_ne (fun hu => cl30 hu p24 p26)
    let p28 := fun hu => cl246 p27 hu
    let p29 := of_not_ne (fun hu => cl505 p1 hu p15 p11 p18)
    let p30 := fun hu => cl176 p29 hu
    let p31 := of_not_ne (fun hu => cl54 p28 hu p30)
    let p32 := fun hu => cl289 hu p31
    let p33 := fun hu => cl243 p27 hu
    let p34 := fun hu => cl257 p25 hu
    let p35 := fun hu => cl387 a0 hu
    let p36 := fun hu => cl488 hu a2
    let p37 := of_not_ne (fun hu => cl154 p35 hu p36)
    let p38 := fun hu => cl340 hu p37
    let p39 := fun hu => cl192 hu a0
    let p40 := of_not_ne (fun hu => cl507 p33 hu p34 p38 p39)
    let p41 := fun hu => cl260 p40 hu
    cl50 p0 p32 p41
  have cl510 : col 5 ≠ 2 → col 21 ≠ 0 → col 3 ≠ 2 → col 0 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl433 hu a0 a4
    let p1 := of_not_ne (fun hu => cl14 hu p0 a2)
    let p2 := fun hu => cl195 p1 hu
    let p3 := of_not_ne (fun hu => cl22 p2 hu a0)
    let p4 := fun hu => cl220 p3 hu
    let p5 := fun hu => cl162 hu p1
    let p6 := of_not_ne (fun hu => cl2 p5 a3 hu)
    let p7 := fun hu => cl170 p6 hu
    cl86 a1 p4 p7
  have cl511 : col 34 = 1 → col 8 ≠ 2 → col 33 ≠ 2 → col 7 = 0 → col 0 ≠ 1 → col 23 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl246 a3 hu
    let p1 := fun hu => cl141 a0 hu
    let p2 := of_not_ne (fun hu => cl410 a3 hu p1 a4 a1 a5)
    let p3 := fun hu => cl366 p2 hu
    let p4 := of_not_ne (fun hu => cl134 p3 hu a2)
    let p5 := fun hu => cl295 hu p4
    let p6 := fun hu => cl177 hu p2
    let p7 := fun hu => cl184 hu a0
    let p8 := of_not_ne (fun hu => cl6 p6 p7 hu)
    let p9 := fun hu => cl176 p8 hu
    cl54 p0 p5 p9
  have cl513 : col 8 ≠ 2 → col 7 = 0 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl240 a1 hu
    let p1 := of_not_ne (fun hu => cl34 p0 hu a0)
    let p2 := fun hu => cl503 hu a2 a3
    let p3 := fun hu => cl397 hu
    let p4 := fun hu => cl359 hu a3
    let p5 := of_not_ne (fun hu => cl94 p3 hu p4)
    let p6 := fun hu => cl310 hu p5
    let p7 := of_not_ne (fun hu => cl401 p1 p2 hu p6)
    let p8 := fun hu => cl365 p7 hu
    let p9 := of_not_ne (fun hu => cl410 a1 hu p8 a2 a0 p5)
    let p10 := fun hu => cl177 hu p9
    let p11 := fun hu => cl249 a1 hu
    let p12 := of_not_ne (fun hu => cl138 p11 hu p8)
    let p13 := fun hu => cl184 hu p12
    let p14 := of_not_ne (fun hu => cl6 p10 p13 hu)
    let p15 := fun hu => cl182 p14 hu
    let p16 := fun hu => cl176 p14 hu
    let p17 := fun hu => cl253 p1 hu
    let p18 := of_not_ne (fun hu => cl511 p12 a0 hu a1 a2 p5)
    let p19 := fun hu => cl137 hu p18
    let p20 := of_not_ne (fun hu => cl457 p15 p2 p16 a0 p17 p13 p19 hu a3)
    let p21 := fun hu => cl509 hu a2 a3
    let p22 := fun hu => cl383 p18 hu
    let p23 := of_not_ne (fun hu => cl150 p21 hu p22)
    cl322 p20 p23
  have cl514 : col 10 = 0 → col 37 ≠ 0 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl270 a0 hu
    let p1 := fun hu => cl396 hu
    let p2 := fun hu => cl353 hu a2
    let p3 := of_not_ne (fun hu => cl90 p1 hu p2)
    let p4 := fun hu => cl349 p3 hu
    let p5 := of_not_ne (fun hu => cl106 p0 p4 hu)
    let p6 := fun hu => cl276 a0 hu
    let p7 := fun hu => cl488 hu a2
    let p8 := of_not_ne (fun hu => cl154 p6 hu p7)
    let p9 := fun hu => cl388 hu p8
    let p10 := of_not_ne (fun hu => cl150 a1 p9 hu)
    cl371 p5 p10
  have cl515 : col 7 = 0 → col 36 ≠ 2 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl509 hu a2 a3
    let p1 := fun hu => cl514 hu p0 a3
    let p2 := fun hu => cl281 hu a3
    let p3 := of_not_ne (fun hu => cl42 p1 hu p2)
    let p4 := fun hu => cl277 p3 hu
    let p5 := fun hu => cl488 hu a3
    let p6 := of_not_ne (fun hu => cl154 hu p4 p5)
    let p7 := fun hu => cl339 hu p6
    let p8 := of_not_ne (fun hu => cl513 hu a0 a2 a3)
    let p9 := fun hu => cl215 hu p8
    let p10 := fun hu => cl503 hu a2 a3
    let p11 := fun hu => cl397 hu
    let p12 := fun hu => cl359 hu a3
    let p13 := of_not_ne (fun hu => cl94 p11 hu p12)
    let p14 := fun hu => cl310 hu p13
    let p15 := of_not_ne (fun hu => cl510 p9 hu p10 a2 p14)
    let p16 := fun hu => cl342 p15 hu
    let p17 := fun hu => cl87 p15 hu
    let p18 := fun hu => cl442 hu p16 p17 a1
    let p19 := of_not_ne (fun hu => cl78 p7 p18 hu)
    let p20 := fun hu => cl274 p3 hu
    let p21 := of_not_ne (fun hu => cl110 p16 p20 hu)
    cl335 p19 p21
  have cl516 : col 21 = 0 → col 36 ≠ 2 → col 19 ≠ 0 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl342 a0 hu
    let p1 := fun hu => cl87 a0 hu
    let p2 := fun hu => cl442 hu p0 p1 a1
    let p3 := of_not_ne (fun hu => cl78 a2 p2 hu)
    let p4 := of_not_ne (fun hu => cl110 p0 a3 hu)
    cl335 p3 p4
  have cl517 : col 28 ≠ 2 → col 37 = 2 → col 36 ≠ 2 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl503 hu a3 a4
    let p1 := fun hu => cl152 hu a1
    let p2 := fun hu => cl514 hu p1 a4
    let p3 := fun hu => cl281 hu a4
    let p4 := of_not_ne (fun hu => cl42 p2 hu p3)
    let p5 := fun hu => cl277 p4 hu
    let p6 := fun hu => cl389 a1 hu
    let p7 := of_not_ne (fun hu => cl154 hu p5 p6)
    let p8 := fun hu => cl339 hu p7
    let p9 := fun hu => cl274 p4 hu
    let p10 := fun hu => cl516 hu a2 p8 p9
    let p11 := fun hu => cl397 hu
    let p12 := fun hu => cl359 hu a4
    let p13 := of_not_ne (fun hu => cl94 p11 hu p12)
    let p14 := fun hu => cl310 hu p13
    let p15 := of_not_ne (fun hu => cl510 hu p10 p0 a3 p14)
    let p16 := fun hu => cl215 p15 hu
    let p17 := fun hu => cl221 p15 hu
    let p18 := of_not_ne (fun hu => cl86 p10 hu p17)
    let p19 := fun hu => cl346 p18 hu
    let p20 := of_not_ne (fun hu => cl146 hu p19 a2)
    let p21 := fun hu => cl255 hu p20
    let p22 := of_not_ne (fun hu => cl34 p21 hu p16)
    let p23 := fun hu => cl253 p22 hu
    let p24 := of_not_ne (fun hu => cl454 p0 hu a0 p16 p23 a4)
    let p25 := fun hu => cl202 p24 hu
    let p26 := of_not_ne (fun hu => cl114 hu p25 a0)
    let p27 := of_not_ne (fun hu => cl478 p24 a0 hu)
    let p28 := fun hu => cl77 p27 hu
    let p29 := fun hu => cl267 hu p20
    let p30 := fun hu => cl515 hu a2 a3 a4
    let p31 := fun hu => cl241 hu p22
    let p32 := of_not_ne (fun hu => cl30 p30 p31 hu)
    let p33 := fun hu => cl245 p32 hu
    let p34 := of_not_ne (fun hu => cl38 p29 hu p33)
    let p35 := fun hu => cl259 p34 hu
    let p36 := fun hu => cl293 hu a1
    let p37 := of_not_ne (fun hu => cl50 hu p35 p36)
    let p38 := fun hu => cl288 p37 hu
    let p39 := fun hu => cl248 p32 hu
    let p40 := of_not_ne (fun hu => cl54 p38 hu p39)
    let p41 := fun hu => cl175 hu p40
    let p42 := of_not_ne (fun hu => cl409 p26 p28 p41 hu)
    let p43 := fun hu => cl295 p40 hu
    let p44 := fun hu => cl383 hu a1
    let p45 := of_not_ne (fun hu => cl134 hu p43 p44)
    cl366 p42 p45
  have cl518 : col 37 = 2 → col 36 ≠ 2 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl397 hu
    let p1 := fun hu => cl359 hu a3
    let p2 := of_not_ne (fun hu => cl94 p0 hu p1)
    let p3 := fun hu => cl355 p2 hu
    let p4 := fun hu => cl152 hu a0
    let p5 := fun hu => cl514 hu p4 a3
    let p6 := fun hu => cl281 hu a3
    let p7 := of_not_ne (fun hu => cl42 p5 hu p6)
    let p8 := fun hu => cl277 p7 hu
    let p9 := fun hu => cl389 a0 hu
    let p10 := of_not_ne (fun hu => cl154 hu p8 p9)
    let p11 := fun hu => cl339 hu p10
    let p12 := fun hu => cl274 p7 hu
    let p13 := fun hu => cl516 hu a1 p11 p12
    let p14 := fun hu => cl503 hu a2 a3
    let p15 := fun hu => cl310 hu p2
    let p16 := of_not_ne (fun hu => cl510 hu p13 p14 a2 p15)
    let p17 := fun hu => cl221 p16 hu
    let p18 := of_not_ne (fun hu => cl86 p13 hu p17)
    let p19 := fun hu => cl346 p18 hu
    let p20 := of_not_ne (fun hu => cl146 hu p19 a1)
    let p21 := fun hu => cl255 hu p20
    let p22 := fun hu => cl215 p16 hu
    let p23 := of_not_ne (fun hu => cl34 p21 hu p22)
    let p24 := of_not_ne (fun hu => cl401 p23 p14 hu p15)
    let p25 := fun hu => cl362 p24 hu
    let p26 := of_not_ne (fun hu => cl122 hu p3 p25)
    let p27 := fun hu => cl300 hu p26
    let p28 := of_not_ne (fun hu => cl517 hu a0 a1 a2 a3)
    let p29 := fun hu => cl299 hu p28
    let p30 := of_not_ne (fun hu => cl58 p27 hu p29)
    let p31 := fun hu => cl304 p30 hu
    let p32 := fun hu => cl515 hu a1 a2 a3
    let p33 := fun hu => cl241 hu p23
    let p34 := of_not_ne (fun hu => cl30 p32 p33 hu)
    let p35 := fun hu => cl251 p34 hu
    let p36 := of_not_ne (fun hu => cl138 hu p31 p35)
    let p37 := fun hu => cl183 hu p36
    let p38 := fun hu => cl267 hu p20
    let p39 := fun hu => cl245 p34 hu
    let p40 := of_not_ne (fun hu => cl38 p38 hu p39)
    let p41 := fun hu => cl259 p40 hu
    let p42 := fun hu => cl293 hu a0
    let p43 := of_not_ne (fun hu => cl50 hu p41 p42)
    let p44 := fun hu => cl288 p43 hu
    let p45 := fun hu => cl248 p34 hu
    let p46 := of_not_ne (fun hu => cl54 p44 hu p45)
    let p47 := fun hu => cl175 hu p46
    let p48 := fun hu => cl182 hu p28
    cl6 p37 p47 p48
  have cl519 : col 28 = 2 → col 37 = 1 → col 14 ≠ 0 → col 13 ≠ 2 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl450 a0 a3 hu a1)
    let p1 := fun hu => cl183 p0 hu
    let p2 := fun hu => cl299 hu a0
    let p3 := of_not_ne (fun hu => cl58 a2 hu p2)
    let p4 := fun hu => cl304 p3 hu
    cl138 p1 p4 a4
  have cl520 : col 36 ≠ 2 → col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl503 hu a1 a2
    let p1 := fun hu => cl509 hu a1 a2
    let p2 := fun hu => cl518 hu a0 a1 a2
    let p3 := of_not_ne (fun hu => cl150 p1 hu p2)
    let p4 := fun hu => cl397 hu
    let p5 := fun hu => cl359 hu a2
    let p6 := of_not_ne (fun hu => cl94 p4 hu p5)
    let p7 := fun hu => cl355 p6 hu
    let p8 := of_not_ne (fun hu => cl462 p3 hu a2)
    let p9 := fun hu => cl80 hu p8
    let p10 := fun hu => cl514 hu p1 a2
    let p11 := fun hu => cl281 hu a2
    let p12 := of_not_ne (fun hu => cl42 p10 hu p11)
    let p13 := fun hu => cl274 p12 hu
    let p14 := fun hu => cl516 hu a0 p9 p13
    let p15 := fun hu => cl310 hu p6
    let p16 := of_not_ne (fun hu => cl510 hu p14 p0 a1 p15)
    let p17 := fun hu => cl221 p16 hu
    let p18 := of_not_ne (fun hu => cl86 p14 hu p17)
    let p19 := fun hu => cl346 p18 hu
    let p20 := of_not_ne (fun hu => cl146 hu p19 a0)
    let p21 := fun hu => cl255 hu p20
    let p22 := fun hu => cl215 p16 hu
    let p23 := of_not_ne (fun hu => cl34 p21 hu p22)
    let p24 := of_not_ne (fun hu => cl401 p23 p0 hu p15)
    let p25 := fun hu => cl362 p24 hu
    let p26 := of_not_ne (fun hu => cl122 hu p7 p25)
    let p27 := fun hu => cl300 hu p26
    let p28 := fun hu => cl515 hu a0 a1 a2
    let p29 := fun hu => cl241 hu p23
    let p30 := of_not_ne (fun hu => cl30 p28 p29 hu)
    let p31 := fun hu => cl248 p30 hu
    let p32 := fun hu => cl251 p30 hu
    let p33 := fun hu => cl519 hu p3 p27 p31 p32
    let p34 := fun hu => cl253 p23 hu
    let p35 := of_not_ne (fun hu => cl454 p0 hu p33 p22 p34 a2)
    let p36 := of_not_ne (fun hu => cl478 p35 p33 hu)
    let p37 := fun hu => cl322 hu p3
    let p38 := of_not_ne (fun hu => cl419 p36 hu p37)
    let p39 := fun hu => cl382 hu p3
    cl451 p38 p33 p35 p31 p39
  have cl521 : col 0 ≠ 1 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl509 hu a0 a1
    let p1 := fun hu => cl514 hu p0 a1
    let p2 := fun hu => cl281 hu a1
    let p3 := of_not_ne (fun hu => cl42 p1 hu p2)
    let p4 := fun hu => cl277 p3 hu
    let p5 := fun hu => cl488 hu a1
    let p6 := of_not_ne (fun hu => cl154 hu p4 p5)
    let p7 := fun hu => cl339 hu p6
    let p8 := of_not_ne (fun hu => cl520 hu a0 a1)
    let p9 := fun hu => cl338 hu p8
    let p10 := of_not_ne (fun hu => cl78 p7 hu p9)
    let p11 := fun hu => cl190 hu p10
    let p12 := fun hu => cl397 hu
    let p13 := fun hu => cl359 hu a1
    let p14 := of_not_ne (fun hu => cl94 p12 hu p13)
    let p15 := fun hu => cl422 a0 p8 hu p14
    let p16 := of_not_ne (fun hu => cl150 p0 p15 hu)
    let p17 := fun hu => cl194 hu p16
    let p18 := of_not_ne (fun hu => cl10 hu p11 p17)
    let p19 := fun hu => cl186 p18 hu
    let p20 := fun hu => cl269 hu p8
    let p21 := of_not_ne (fun hu => cl38 p19 hu p20)
    let p22 := fun hu => cl259 p21 hu
    let p23 := fun hu => cl293 hu p16
    let p24 := of_not_ne (fun hu => cl50 hu p22 p23)
    let p25 := fun hu => cl288 p24 hu
    let p26 := fun hu => cl257 hu p8
    let p27 := fun hu => cl513 p26 hu a0 a1
    let p28 := fun hu => cl244 hu p21
    let p29 := of_not_ne (fun hu => cl30 p27 p28 hu)
    let p30 := fun hu => cl248 p29 hu
    let p31 := of_not_ne (fun hu => cl54 p25 hu p30)
    let p32 := fun hu => cl251 p29 hu
    let p33 := fun hu => cl417 hu p32 a0 p8 p22 p14
    let p34 := fun hu => cl383 hu p16
    let p35 := of_not_ne (fun hu => cl134 p33 hu p34)
    cl295 p31 p35
  have cl522 : col 37 = 2 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl521 hu a1)
    let p1 := fun hu => cl172 p0 hu
    let p2 := fun hu => cl386 hu a1
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl378 hu p3
    let p5 := fun hu => cl397 hu
    let p6 := fun hu => cl359 hu a1
    let p7 := of_not_ne (fun hu => cl94 p5 hu p6)
    let p8 := fun hu => cl355 p7 hu
    let p9 := of_not_ne (fun hu => cl122 p4 p8 hu)
    let p10 := fun hu => cl362 hu p9
    let p11 := fun hu => cl169 p0 hu
    let p12 := fun hu => cl372 hu p3
    let p13 := fun hu => cl152 hu a0
    let p14 := fun hu => cl514 hu p13 a1
    let p15 := fun hu => cl281 hu a1
    let p16 := of_not_ne (fun hu => cl42 p14 hu p15)
    let p17 := fun hu => cl274 p16 hu
    let p18 := of_not_ne (fun hu => cl110 p12 p17 hu)
    let p19 := fun hu => cl344 hu p18
    let p20 := of_not_ne (fun hu => cl86 hu p11 p19)
    let p21 := fun hu => cl219 hu p20
    let p22 := fun hu => cl277 p16 hu
    let p23 := fun hu => cl389 a0 hu
    let p24 := of_not_ne (fun hu => cl154 hu p22 p23)
    let p25 := fun hu => cl339 hu p24
    let p26 := fun hu => cl335 hu p18
    let p27 := of_not_ne (fun hu => cl78 p25 hu p26)
    let p28 := of_not_ne (fun hu => cl442 p27 p12 p11 hu)
    let p29 := fun hu => cl257 hu p28
    let p30 := fun hu => cl310 hu p7
    let p31 := of_not_ne (fun hu => cl423 hu p10 p21 p29 p30)
    let p32 := fun hu => cl253 hu p31
    let p33 := of_not_ne (fun hu => cl34 hu p32 p29)
    let p34 := fun hu => cl240 hu p33
    let p35 := fun hu => cl190 hu p27
    let p36 := fun hu => cl194 hu a0
    let p37 := of_not_ne (fun hu => cl10 hu p35 p36)
    let p38 := fun hu => cl186 p37 hu
    let p39 := fun hu => cl269 hu p28
    let p40 := of_not_ne (fun hu => cl38 p38 hu p39)
    let p41 := fun hu => cl244 hu p40
    let p42 := fun hu => cl166 p0 hu
    let p43 := fun hu => cl431 hu p12 p11 a1
    let p44 := of_not_ne (fun hu => cl58 hu p42 p43)
    let p45 := fun hu => cl303 p44 hu
    let p46 := fun hu => cl364 p31 hu
    let p47 := of_not_ne (fun hu => cl138 p45 p46 hu)
    let p48 := fun hu => cl251 hu p47
    cl30 p34 p41 p48
  have cl523 : col 37 ≠ 0 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl521 hu a1)
    let p1 := fun hu => cl172 p0 hu
    let p2 := fun hu => cl386 hu a1
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl372 hu p3
    let p5 := fun hu => cl514 hu a0 a1
    let p6 := fun hu => cl281 hu a1
    let p7 := of_not_ne (fun hu => cl42 p5 hu p6)
    let p8 := fun hu => cl274 p7 hu
    let p9 := fun hu => cl522 hu a1
    let p10 := of_not_ne (fun hu => cl150 a0 hu p9)
    let p11 := of_not_ne (fun hu => cl462 p10 hu a1)
    let p12 := fun hu => cl335 p11 hu
    cl110 p4 p8 p12
  have cl524 : col 34 = 2 → col 9 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl185 hu a0
    let p1 := of_not_ne (fun hu => cl521 hu a2)
    let p2 := fun hu => cl166 p1 hu
    let p3 := fun hu => cl305 hu a0
    let p4 := of_not_ne (fun hu => cl58 hu p2 p3)
    let p5 := fun hu => cl297 p4 hu
    let p6 := of_not_ne (fun hu => cl523 hu a2)
    let p7 := fun hu => cl321 hu p6
    let p8 := fun hu => cl394 hu
    let p9 := fun hu => cl210 hu p6
    let p10 := fun hu => cl396 hu
    let p11 := fun hu => cl353 hu a2
    let p12 := of_not_ne (fun hu => cl90 p10 hu p11)
    let p13 := fun hu => cl208 hu p12
    let p14 := of_not_ne (fun hu => cl18 p9 p13 hu)
    let p15 := fun hu => cl206 p14 hu
    let p16 := of_not_ne (fun hu => cl46 p8 hu p15)
    let p17 := fun hu => cl283 p16 hu
    let p18 := of_not_ne (fun hu => cl70 p7 p17 hu)
    let p19 := fun hu => cl320 p18 hu
    let p20 := fun hu => cl286 p16 hu
    let p21 := of_not_ne (fun hu => cl471 hu p0 p5 p19 p20)
    let p22 := fun hu => cl381 hu p6
    let p23 := of_not_ne (fun hu => cl485 p21 hu p19 p22)
    let p24 := fun hu => cl247 hu p23
    let p25 := fun hu => cl251 hu a0
    let p26 := of_not_ne (fun hu => cl30 hu p24 p25)
    let p27 := fun hu => cl243 p26 hu
    let p28 := fun hu => cl291 hu p6
    let p29 := fun hu => cl289 hu p23
    let p30 := of_not_ne (fun hu => cl50 p28 p29 hu)
    let p31 := fun hu => cl260 hu p30
    cl38 p27 a1 p31
  have cl525 : col 7 = 0 → col 9 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl249 a0 hu
    let p1 := fun hu => cl524 hu a1 a2
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl184 hu p2
    let p4 := fun hu => cl246 a0 hu
    let p5 := of_not_ne (fun hu => cl523 hu a2)
    let p6 := fun hu => cl291 hu p5
    let p7 := fun hu => cl243 a0 hu
    let p8 := of_not_ne (fun hu => cl38 p7 a1 hu)
    let p9 := fun hu => cl260 p8 hu
    let p10 := of_not_ne (fun hu => cl50 p6 hu p9)
    let p11 := fun hu => cl289 p10 hu
    let p12 := of_not_ne (fun hu => cl54 p4 p11 hu)
    let p13 := fun hu => cl176 hu p12
    let p14 := of_not_ne (fun hu => cl6 hu p3 p13)
    let p15 := fun hu => cl321 hu p5
    let p16 := fun hu => cl394 hu
    let p17 := fun hu => cl210 hu p5
    let p18 := fun hu => cl396 hu
    let p19 := fun hu => cl353 hu a2
    let p20 := of_not_ne (fun hu => cl90 p18 hu p19)
    let p21 := fun hu => cl208 hu p20
    let p22 := of_not_ne (fun hu => cl18 p17 p21 hu)
    let p23 := fun hu => cl206 p22 hu
    let p24 := of_not_ne (fun hu => cl46 p16 hu p23)
    let p25 := fun hu => cl283 p24 hu
    let p26 := of_not_ne (fun hu => cl70 p15 p25 hu)
    let p27 := fun hu => cl320 p26 hu
    let p28 := fun hu => cl381 hu p5
    cl485 p14 p11 p27 p28
  have cl526 : col 19 = 2 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl523 hu a1)
    let p1 := fun hu => cl192 hu p0
    let p2 := fun hu => cl191 hu a0
    let p3 := of_not_ne (fun hu => cl10 p1 hu p2)
    let p4 := fun hu => cl187 p3 hu
    let p5 := fun hu => cl525 hu p4 a1
    let p6 := of_not_ne (fun hu => cl521 hu a1)
    let p7 := fun hu => cl166 p6 hu
    let p8 := fun hu => cl172 p6 hu
    let p9 := fun hu => cl386 hu a1
    let p10 := of_not_ne (fun hu => cl142 hu p8 p9)
    let p11 := fun hu => cl372 hu p10
    let p12 := fun hu => cl169 p6 hu
    let p13 := fun hu => cl431 hu p11 p12 a1
    let p14 := of_not_ne (fun hu => cl58 hu p7 p13)
    let p15 := fun hu => cl303 p14 hu
    let p16 := fun hu => cl524 hu p4 a1
    let p17 := of_not_ne (fun hu => cl138 p15 hu p16)
    let p18 := fun hu => cl250 hu p17
    let p19 := of_not_ne (fun hu => cl30 p5 p18 hu)
    let p20 := fun hu => cl245 p19 hu
    let p21 := fun hu => cl338 a0 hu
    let p22 := fun hu => cl81 hu a0
    let p23 := of_not_ne (fun hu => cl507 hu p20 p21 p22 p1)
    let p24 := fun hu => cl267 p23 hu
    let p25 := fun hu => cl364 hu p17
    let p26 := fun hu => cl378 hu p10
    let p27 := fun hu => cl397 hu
    let p28 := fun hu => cl359 hu a1
    let p29 := of_not_ne (fun hu => cl94 p27 hu p28)
    let p30 := fun hu => cl355 p29 hu
    let p31 := of_not_ne (fun hu => cl122 p26 p30 hu)
    let p32 := fun hu => cl362 hu p31
    let p33 := of_not_ne (fun hu => cl98 hu p25 p32)
    let p34 := fun hu => cl252 hu p33
    let p35 := fun hu => cl242 p19 hu
    let p36 := of_not_ne (fun hu => cl34 p34 hu p35)
    let p37 := fun hu => cl256 p36 hu
    cl146 p24 p37 p21
  have cl527 : col 7 = 2 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl523 hu a1)
    let p1 := fun hu => cl387 p0 hu
    let p2 := fun hu => cl488 hu a1
    let p3 := of_not_ne (fun hu => cl154 p1 hu p2)
    let p4 := fun hu => cl340 hu p3
    let p5 := fun hu => cl526 hu a1
    let p6 := of_not_ne (fun hu => cl78 hu p4 p5)
    let p7 := fun hu => cl336 p6 hu
    let p8 := of_not_ne (fun hu => cl521 hu a1)
    let p9 := fun hu => cl166 p8 hu
    let p10 := fun hu => cl172 p8 hu
    let p11 := fun hu => cl386 hu a1
    let p12 := of_not_ne (fun hu => cl142 hu p10 p11)
    let p13 := fun hu => cl372 hu p12
    let p14 := fun hu => cl169 p8 hu
    let p15 := fun hu => cl431 hu p13 p14 a1
    let p16 := of_not_ne (fun hu => cl58 hu p9 p15)
    let p17 := fun hu => cl303 p16 hu
    let p18 := fun hu => cl251 a0 hu
    let p19 := of_not_ne (fun hu => cl138 p17 hu p18)
    let p20 := fun hu => cl364 hu p19
    let p21 := fun hu => cl378 hu p12
    let p22 := fun hu => cl397 hu
    let p23 := fun hu => cl359 hu a1
    let p24 := of_not_ne (fun hu => cl94 p22 hu p23)
    let p25 := fun hu => cl355 p24 hu
    let p26 := of_not_ne (fun hu => cl122 p21 p25 hu)
    let p27 := fun hu => cl362 hu p26
    let p28 := fun hu => cl242 a0 hu
    let p29 := fun hu => cl310 hu p24
    let p30 := of_not_ne (fun hu => cl423 p20 p27 hu p28 p29)
    let p31 := fun hu => cl213 p30 hu
    let p32 := of_not_ne (fun hu => cl34 p31 hu p28)
    let p33 := fun hu => cl256 p32 hu
    let p34 := fun hu => cl219 p30 hu
    let p35 := of_not_ne (fun hu => cl86 p34 p14 hu)
    let p36 := fun hu => cl347 p35 hu
    cl146 p7 p33 p36
  have cl528 : col 34 = 1 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl364 hu a0
    let p1 := of_not_ne (fun hu => cl521 hu a1)
    let p2 := fun hu => cl172 p1 hu
    let p3 := fun hu => cl386 hu a1
    let p4 := of_not_ne (fun hu => cl142 hu p2 p3)
    let p5 := fun hu => cl378 hu p4
    let p6 := fun hu => cl397 hu
    let p7 := fun hu => cl359 hu a1
    let p8 := of_not_ne (fun hu => cl94 p6 hu p7)
    let p9 := fun hu => cl355 p8 hu
    let p10 := of_not_ne (fun hu => cl122 p5 p9 hu)
    let p11 := fun hu => cl362 hu p10
    let p12 := fun hu => cl250 hu a0
    let p13 := fun hu => cl527 hu a1
    let p14 := of_not_ne (fun hu => cl30 hu p12 p13)
    let p15 := fun hu => cl243 p14 hu
    let p16 := of_not_ne (fun hu => cl525 p14 hu a1)
    let p17 := fun hu => cl41 p16 hu
    let p18 := of_not_ne (fun hu => cl523 hu a1)
    let p19 := fun hu => cl387 p18 hu
    let p20 := fun hu => cl488 hu a1
    let p21 := of_not_ne (fun hu => cl154 p19 hu p20)
    let p22 := fun hu => cl340 hu p21
    let p23 := fun hu => cl192 hu p18
    let p24 := of_not_ne (fun hu => cl507 p15 p17 hu p22 p23)
    let p25 := fun hu => cl257 hu p24
    let p26 := fun hu => cl310 hu p8
    let p27 := of_not_ne (fun hu => cl423 p0 p11 hu p25 p26)
    let p28 := fun hu => cl169 p1 hu
    let p29 := fun hu => cl347 hu p24
    let p30 := of_not_ne (fun hu => cl86 hu p28 p29)
    cl219 p27 p30
  have cl529 : col 39 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl521 hu a0)
    let p1 := fun hu => cl166 p0 hu
    let p2 := fun hu => cl172 p0 hu
    let p3 := fun hu => cl386 hu a0
    let p4 := of_not_ne (fun hu => cl142 hu p2 p3)
    let p5 := fun hu => cl372 hu p4
    let p6 := fun hu => cl169 p0 hu
    let p7 := fun hu => cl431 hu p5 p6 a0
    let p8 := of_not_ne (fun hu => cl58 hu p1 p7)
    let p9 := fun hu => cl303 p8 hu
    let p10 := fun hu => cl528 hu a0
    let p11 := of_not_ne (fun hu => cl138 p9 p10 hu)
    let p12 := of_not_ne (fun hu => cl524 p11 hu a0)
    let p13 := fun hu => cl244 hu p12
    let p14 := fun hu => cl527 hu a0
    let p15 := of_not_ne (fun hu => cl30 hu p13 p14)
    let p16 := fun hu => cl240 p15 hu
    let p17 := of_not_ne (fun hu => cl523 hu a0)
    let p18 := fun hu => cl387 p17 hu
    let p19 := fun hu => cl488 hu a0
    let p20 := of_not_ne (fun hu => cl154 p18 hu p19)
    let p21 := fun hu => cl340 hu p20
    let p22 := fun hu => cl526 hu a0
    let p23 := of_not_ne (fun hu => cl78 hu p21 p22)
    let p24 := fun hu => cl39 hu p12
    let p25 := fun hu => cl187 hu p12
    let p26 := of_not_ne (fun hu => cl461 p23 p24 hu p25)
    let p27 := fun hu => cl257 hu p26
    let p28 := of_not_ne (fun hu => cl34 p16 hu p27)
    let p29 := fun hu => cl253 p28 hu
    let p30 := fun hu => cl378 hu p4
    let p31 := fun hu => cl397 hu
    let p32 := fun hu => cl359 hu a0
    let p33 := of_not_ne (fun hu => cl94 p31 hu p32)
    let p34 := fun hu => cl355 p33 hu
    let p35 := of_not_ne (fun hu => cl122 p30 p34 hu)
    let p36 := fun hu => cl362 hu p35
    let p37 := fun hu => cl347 hu p26
    let p38 := of_not_ne (fun hu => cl86 hu p6 p37)
    let p39 := fun hu => cl219 hu p38
    let p40 := fun hu => cl310 hu p33
    cl423 p29 p36 p39 p27 p40
  have cl530 : col 15 ≠ 1 → col 24 ≠ 1 → col 36 = 2 → col 8 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl365 hu a4
    let p1 := of_not_ne (fun hu => cl423 a1 p0 hu a3 a0)
    let p2 := fun hu => cl219 p1 hu
    let p3 := fun hu => cl347 hu a2
    let p4 := of_not_ne (fun hu => cl86 p2 hu p3)
    let p5 := fun hu => cl169 hu p4
    let p6 := fun hu => cl407 a4 p5 a2 hu a0
    let p7 := of_not_ne (fun hu => cl413 p0 hu a1 a3 a0)
    let p8 := fun hu => cl203 p7 hu
    let p9 := fun hu => cl305 hu a4
    let p10 := fun hu => cl185 hu a4
    let p11 := of_not_ne (fun hu => cl405 p7 p8 hu p9 p10 p5)
    let p12 := fun hu => cl395 hu
    let p13 := fun hu => cl200 p7 hu
    let p14 := of_not_ne (fun hu => cl82 p12 hu p13)
    let p15 := fun hu => cl325 hu p14
    let p16 := of_not_ne (fun hu => cl490 p11 hu p15)
    let p17 := fun hu => cl323 p16 hu
    let p18 := of_not_ne (fun hu => cl150 hu p6 p17)
    let p19 := fun hu => cl291 hu p18
    let p20 := fun hu => cl213 p1 hu
    let p21 := of_not_ne (fun hu => cl34 p20 hu a3)
    let p22 := fun hu => cl241 hu p21
    let p23 := of_not_ne (fun hu => cl30 hu p22 a5)
    let p24 := fun hu => cl243 p23 hu
    let p25 := fun hu => cl269 hu a2
    let p26 := of_not_ne (fun hu => cl38 p24 hu p25)
    let p27 := fun hu => cl259 p26 hu
    let p28 := fun hu => cl246 p23 hu
    let p29 := fun hu => cl177 hu p11
    let p30 := fun hu => cl141 hu a4
    let p31 := fun hu => cl436 hu p29 a5 p30
    let p32 := of_not_ne (fun hu => cl54 p28 p31 hu)
    let p33 := fun hu => cl290 hu p32
    cl50 p19 p27 p33
  have cl531 : col 37 = 2 → col 38 ≠ 0 → col 2 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl194 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a2 p0)
    let p2 := fun hu => cl189 p1 hu
    let p3 := fun hu => cl389 a0 hu
    let p4 := of_not_ne (fun hu => cl154 a1 hu p3)
    let p5 := fun hu => cl340 hu p4
    cl78 p2 p5 a3
  have cl532 : col 21 = 1 → col 0 ≠ 0 → col 35 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 1 → col 13 ≠ 0 → col 19 ≠ 2 → col 34 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl169 hu a0
    let p1 := of_not_ne (fun hu => cl2 a1 p0 hu)
    let p2 := fun hu => cl173 p1 hu
    let p3 := of_not_ne (fun hu => cl142 hu a2 p2)
    let p4 := fun hu => cl384 p3 hu
    let p5 := fun hu => cl521 p0 hu
    let p6 := of_not_ne (fun hu => cl158 p4 hu p5)
    let p7 := fun hu => cl280 hu p6
    let p8 := fun hu => cl372 hu p3
    let p9 := fun hu => cl343 a0 hu
    let p10 := of_not_ne (fun hu => cl110 p8 p9 hu)
    let p11 := fun hu => cl275 hu p10
    let p12 := of_not_ne (fun hu => cl42 hu p7 p11)
    let p13 := fun hu => cl270 p12 hu
    let p14 := fun hu => cl396 hu
    let p15 := fun hu => cl352 hu p6
    let p16 := of_not_ne (fun hu => cl90 p14 p15 hu)
    let p17 := fun hu => cl350 p16 hu
    let p18 := of_not_ne (fun hu => cl106 p13 hu p17)
    let p19 := fun hu => cl370 p18 hu
    let p20 := fun hu => cl276 p12 hu
    let p21 := fun hu => cl531 hu p20 a4 a6
    let p22 := of_not_ne (fun hu => cl150 hu p19 p21)
    let p23 := fun hu => cl291 hu p22
    let p24 := of_not_ne (fun hu => cl50 p23 a3 hu)
    let p25 := fun hu => cl290 p24 hu
    let p26 := of_not_ne (fun hu => cl54 a5 hu p25)
    let p27 := of_not_ne (fun hu => cl436 p26 hu a8 a7)
    let p28 := fun hu => cl177 p27 hu
    let p29 := fun hu => cl321 hu p22
    let p30 := fun hu => cl394 hu
    let p31 := fun hu => cl210 hu p22
    let p32 := fun hu => cl209 hu p16
    let p33 := of_not_ne (fun hu => cl18 p31 hu p32)
    let p34 := fun hu => cl205 p33 hu
    let p35 := of_not_ne (fun hu => cl46 p30 p34 hu)
    let p36 := fun hu => cl284 p35 hu
    let p37 := of_not_ne (fun hu => cl70 p29 hu p36)
    let p38 := fun hu => cl319 p37 hu
    let p39 := fun hu => cl381 hu p22
    let p40 := fun hu => cl295 p26 hu
    let p41 := of_not_ne (fun hu => cl134 p39 p40 hu)
    let p42 := fun hu => cl368 hu p41
    cl102 p28 p38 p42
  have cl533 : col 37 = 0 → col 27 ≠ 0 → col 35 ≠ 1 → col 12 ≠ 1 → col 13 ≠ 0 → col 34 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl396 hu
    let p1 := fun hu => cl210 hu a0
    let p2 := fun hu => cl394 hu
    let p3 := fun hu => cl321 hu a0
    let p4 := fun hu => cl291 hu a0
    let p5 := of_not_ne (fun hu => cl50 p4 a3 hu)
    let p6 := fun hu => cl290 p5 hu
    let p7 := of_not_ne (fun hu => cl54 a4 hu p6)
    let p8 := of_not_ne (fun hu => cl436 p7 hu a6 a5)
    let p9 := fun hu => cl177 p8 hu
    let p10 := fun hu => cl381 hu a0
    let p11 := fun hu => cl295 p7 hu
    let p12 := of_not_ne (fun hu => cl134 p10 p11 hu)
    let p13 := fun hu => cl368 hu p12
    let p14 := of_not_ne (fun hu => cl102 p9 hu p13)
    let p15 := fun hu => cl319 hu p14
    let p16 := of_not_ne (fun hu => cl70 p3 p15 hu)
    let p17 := fun hu => cl284 hu p16
    let p18 := of_not_ne (fun hu => cl46 p2 hu p17)
    let p19 := fun hu => cl205 hu p18
    let p20 := of_not_ne (fun hu => cl18 p1 p19 hu)
    let p21 := fun hu => cl209 p20 hu
    let p22 := of_not_ne (fun hu => cl90 p0 hu p21)
    let p23 := fun hu => cl352 p22 hu
    let p24 := fun hu => cl529 hu
    let p25 := of_not_ne (fun hu => cl158 hu p23 p24)
    let p26 := fun hu => cl279 hu p25
    let p27 := fun hu => cl369 hu a0
    let p28 := fun hu => cl349 p22 hu
    let p29 := of_not_ne (fun hu => cl106 p27 p28 hu)
    let p30 := fun hu => cl272 hu p29
    let p31 := of_not_ne (fun hu => cl42 p26 hu p30)
    let p32 := fun hu => cl274 p31 hu
    let p33 := fun hu => cl384 hu p25
    let p34 := of_not_ne (fun hu => cl142 p33 a2 hu)
    let p35 := fun hu => cl374 hu p34
    cl110 a1 p32 p35
  have cl534 : col 10 = 1 → col 27 ≠ 0 → col 35 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := fun hu => cl529 hu
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl384 hu p2
    let p4 := fun hu => cl274 a0 hu
    let p5 := of_not_ne (fun hu => cl110 a1 p4 hu)
    let p6 := fun hu => cl374 p5 hu
    cl142 p3 a2 p6
  have cl535 : col 10 = 2 → col 38 ≠ 1 → col 27 ≠ 0 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl278 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu a1 p0)
    let p2 := fun hu => cl339 hu p1
    let p3 := fun hu => cl275 a0 hu
    let p4 := of_not_ne (fun hu => cl110 a2 hu p3)
    let p5 := fun hu => cl334 hu p4
    cl78 p2 p5 a3
  have cl536 : col 37 = 1 → col 10 ≠ 1 → col 27 ≠ 0 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl396 hu
    let p1 := fun hu => cl388 a0 hu
    let p2 := fun hu => cl535 hu p1 a2 a3
    let p3 := of_not_ne (fun hu => cl42 hu a1 p2)
    let p4 := fun hu => cl279 p3 hu
    let p5 := fun hu => cl462 a0 a3 hu
    let p6 := of_not_ne (fun hu => cl158 p4 hu p5)
    let p7 := fun hu => cl352 hu p6
    let p8 := fun hu => cl270 p3 hu
    let p9 := fun hu => cl370 hu a0
    let p10 := of_not_ne (fun hu => cl106 p8 p9 hu)
    let p11 := fun hu => cl350 hu p10
    cl90 p0 p7 p11
  have cl537 : col 24 ≠ 1 → col 36 = 2 → col 8 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl365 hu a3
    let p1 := of_not_ne (fun hu => cl98 hu a0 p0)
    let p2 := fun hu => cl360 p1 hu
    let p3 := fun hu => cl397 hu
    let p4 := of_not_ne (fun hu => cl530 hu a0 a1 a2 a3 a4)
    let p5 := fun hu => cl310 p4 hu
    let p6 := of_not_ne (fun hu => cl94 p3 p5 hu)
    let p7 := fun hu => cl356 p6 hu
    let p8 := of_not_ne (fun hu => cl122 p2 hu p7)
    let p9 := fun hu => cl301 hu p8
    let p10 := fun hu => cl305 hu a3
    let p11 := of_not_ne (fun hu => cl58 hu p9 p10)
    let p12 := fun hu => cl165 hu p11
    let p13 := fun hu => cl379 p8 hu
    let p14 := fun hu => cl252 hu p1
    let p15 := of_not_ne (fun hu => cl34 p14 hu a2)
    let p16 := fun hu => cl241 hu p15
    let p17 := of_not_ne (fun hu => cl30 hu p16 a4)
    let p18 := fun hu => cl243 p17 hu
    let p19 := fun hu => cl269 hu a1
    let p20 := of_not_ne (fun hu => cl38 p18 hu p19)
    let p21 := fun hu => cl259 p20 hu
    let p22 := fun hu => cl187 hu p20
    let p23 := fun hu => cl246 p17 hu
    let p24 := fun hu => cl338 hu a1
    let p25 := fun hu => cl141 hu a3
    let p26 := fun hu => cl532 hu p12 p13 p21 p22 p23 p24 p25 a4
    let p27 := fun hu => cl347 hu a1
    let p28 := of_not_ne (fun hu => cl86 hu p26 p27)
    let p29 := fun hu => cl342 p28 hu
    let p30 := fun hu => cl533 hu p29 p13 p21 p23 p25 a4
    let p31 := fun hu => cl534 hu p29 p13
    let p32 := fun hu => cl536 hu p31 p29 p24
    let p33 := of_not_ne (fun hu => cl150 p30 p32 hu)
    let p34 := of_not_ne (fun hu => cl531 p33 hu p22 p24)
    let p35 := fun hu => cl276 hu p34
    let p36 := fun hu => cl155 p34 hu
    let p37 := fun hu => cl535 hu p36 p29 p24
    cl42 p35 p31 p37
  have cl538 : col 30 = 2 → col 35 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl380 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu a1 p0)
    let p2 := fun hu => cl384 p1 hu
    let p3 := fun hu => cl397 hu
    let p4 := fun hu => cl356 hu a0
    let p5 := of_not_ne (fun hu => cl94 p3 hu p4)
    let p6 := fun hu => cl358 p5 hu
    let p7 := fun hu => cl529 hu
    cl158 p2 p6 p7
  have cl539 : col 35 ≠ 1 → col 0 ≠ 0 → col 30 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl538 hu a0
    let p1 := of_not_ne (fun hu => cl122 hu a2 p0)
    let p2 := fun hu => cl300 hu p1
    let p3 := of_not_ne (fun hu => cl58 p2 hu a3)
    let p4 := fun hu => cl166 hu p3
    let p5 := fun hu => cl378 p1 hu
    let p6 := of_not_ne (fun hu => cl142 p5 a0 hu)
    let p7 := fun hu => cl173 hu p6
    cl2 a1 p4 p7
  have cl540 : col 37 = 2 → col 38 ≠ 1 → col 2 ≠ 0 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl389 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu a1 p0)
    let p2 := fun hu => cl339 hu p1
    let p3 := fun hu => cl194 hu a0
    let p4 := of_not_ne (fun hu => cl10 a2 hu p3)
    let p5 := fun hu => cl190 p4 hu
    cl78 p2 p5 a3
  have cl541 : col 21 = 0 → col 2 ≠ 0 → col 7 ≠ 0 → col 30 ≠ 1 → col 15 ≠ 1 → col 36 = 2 → col 34 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl168 hu a0
    let p1 := fun hu => cl305 hu a6
    let p2 := of_not_ne (fun hu => cl539 hu p0 a3 p1)
    let p3 := fun hu => cl172 hu p2
    let p4 := fun hu => cl407 a6 p3 a5 hu a4
    let p5 := fun hu => cl385 p2 hu
    let p6 := fun hu => cl529 hu
    let p7 := of_not_ne (fun hu => cl158 hu p5 p6)
    let p8 := fun hu => cl279 hu p7
    let p9 := fun hu => cl342 a0 hu
    let p10 := fun hu => cl373 hu p2
    let p11 := of_not_ne (fun hu => cl110 p9 p10 hu)
    let p12 := fun hu => cl275 hu p11
    let p13 := of_not_ne (fun hu => cl42 p8 hu p12)
    let p14 := fun hu => cl277 p13 hu
    let p15 := fun hu => cl338 hu a5
    let p16 := fun hu => cl540 hu p14 a1 p15
    let p17 := of_not_ne (fun hu => cl150 hu p4 p16)
    let p18 := fun hu => cl321 hu p17
    let p19 := fun hu => cl394 hu
    let p20 := fun hu => cl210 hu p17
    let p21 := fun hu => cl396 hu
    let p22 := fun hu => cl369 hu p17
    let p23 := fun hu => cl271 p13 hu
    let p24 := of_not_ne (fun hu => cl106 p22 p23 hu)
    let p25 := fun hu => cl350 hu p24
    let p26 := of_not_ne (fun hu => cl90 p21 hu p25)
    let p27 := fun hu => cl208 hu p26
    let p28 := of_not_ne (fun hu => cl18 p20 p27 hu)
    let p29 := fun hu => cl206 p28 hu
    let p30 := of_not_ne (fun hu => cl46 p19 hu p29)
    let p31 := fun hu => cl283 p30 hu
    let p32 := of_not_ne (fun hu => cl70 p18 p31 hu)
    let p33 := fun hu => cl286 p30 hu
    let p34 := fun hu => cl381 hu p17
    let p35 := of_not_ne (fun hu => cl473 a6 p3 a5 a2 hu p33 p31 p34 a4)
    cl320 p32 p35
  have cl542 : col 10 = 1 → col 0 ≠ 1 → col 2 ≠ 0 → col 7 ≠ 0 → col 15 ≠ 1 → col 36 = 2 → col 34 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl407 a6 a1 a5 hu a4
    let p1 := fun hu => cl277 a0 hu
    let p2 := fun hu => cl338 hu a5
    let p3 := fun hu => cl540 hu p1 a2 p2
    let p4 := of_not_ne (fun hu => cl150 hu p0 p3)
    let p5 := fun hu => cl321 hu p4
    let p6 := fun hu => cl394 hu
    let p7 := fun hu => cl210 hu p4
    let p8 := fun hu => cl396 hu
    let p9 := fun hu => cl369 hu p4
    let p10 := fun hu => cl271 a0 hu
    let p11 := of_not_ne (fun hu => cl106 p9 p10 hu)
    let p12 := fun hu => cl350 hu p11
    let p13 := of_not_ne (fun hu => cl90 p8 hu p12)
    let p14 := fun hu => cl208 hu p13
    let p15 := of_not_ne (fun hu => cl18 p7 p14 hu)
    let p16 := fun hu => cl206 p15 hu
    let p17 := of_not_ne (fun hu => cl46 p6 hu p16)
    let p18 := fun hu => cl283 p17 hu
    let p19 := of_not_ne (fun hu => cl70 p5 p18 hu)
    let p20 := fun hu => cl286 p17 hu
    let p21 := fun hu => cl381 hu p4
    let p22 := of_not_ne (fun hu => cl473 a6 a1 a5 a3 hu p20 p18 p21 a4)
    cl320 p19 p22
  have cl543 : col 10 = 0 → col 27 ≠ 1 → col 30 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl279 a0 hu
    let p1 := fun hu => cl529 hu
    let p2 := of_not_ne (fun hu => cl158 p0 hu p1)
    let p3 := fun hu => cl385 hu p2
    let p4 := of_not_ne (fun hu => cl539 p3 hu a2 a3)
    let p5 := fun hu => cl273 a0 hu
    let p6 := of_not_ne (fun hu => cl110 p5 a1 hu)
    let p7 := fun hu => cl374 p6 hu
    let p8 := of_not_ne (fun hu => cl142 hu p3 p7)
    cl171 p4 p8
  have cl544 : col 36 = 2 → col 8 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl537 hu a0 a1 a2 a3)
    let p1 := fun hu => cl253 hu p0
    let p2 := of_not_ne (fun hu => cl34 hu p1 a1)
    let p3 := fun hu => cl240 hu p2
    let p4 := of_not_ne (fun hu => cl30 p3 hu a3)
    let p5 := fun hu => cl244 p4 hu
    let p6 := fun hu => cl269 hu a0
    let p7 := of_not_ne (fun hu => cl38 hu p5 p6)
    let p8 := fun hu => cl186 hu p7
    let p9 := fun hu => cl361 p0 hu
    let p10 := fun hu => cl313 hu p0
    let p11 := fun hu => cl541 hu p8 p3 p9 p10 a0 a2
    let p12 := fun hu => cl347 hu a0
    let p13 := of_not_ne (fun hu => cl86 p11 hu p12)
    let p14 := fun hu => cl169 hu p13
    let p15 := fun hu => cl407 a2 p14 a0 hu p10
    let p16 := fun hu => cl343 p13 hu
    let p17 := fun hu => cl305 hu a2
    let p18 := fun hu => cl543 hu p16 p9 p17
    let p19 := fun hu => cl542 hu p14 p8 p3 p10 a0 a2
    let p20 := of_not_ne (fun hu => cl42 p18 p19 hu)
    let p21 := fun hu => cl275 p20 hu
    let p22 := of_not_ne (fun hu => cl110 hu p16 p21)
    let p23 := fun hu => cl333 hu p22
    let p24 := fun hu => cl338 hu a0
    let p25 := of_not_ne (fun hu => cl78 p23 hu p24)
    let p26 := fun hu => cl340 p25 hu
    let p27 := fun hu => cl540 hu p26 p8 p24
    let p28 := of_not_ne (fun hu => cl150 hu p15 p27)
    let p29 := fun hu => cl278 p20 hu
    let p30 := of_not_ne (fun hu => cl154 hu p26 p29)
    cl387 p28 p30
  have cl545 : col 0 ≠ 1 → col 37 ≠ 0 → col 5 ≠ 2 → col 0 ≠ 2 → col 2 ≠ 2 → col 21 ≠ 0 → col 15 ≠ 1 → col 34 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl2 hu a0 a3)
    let p1 := fun hu => cl165 p0 hu
    let p2 := fun hu => cl305 hu a7
    let p3 := of_not_ne (fun hu => cl58 p1 hu p2)
    let p4 := of_not_ne (fun hu => cl510 a2 a5 hu a0 a6)
    cl501 a7 p3 a1 a4 p4 a0
  have cl546 : col 0 = 1 → col 30 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl172 a0 hu
    let p1 := fun hu => cl3 hu a0
    cl539 p0 p1 a1 a2
  have cl547 : col 27 ≠ 1 → col 21 ≠ 1 → col 19 ≠ 1 → col 30 ≠ 1 → col 15 ≠ 1 → col 10 ≠ 1 → col 34 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl305 hu a6
    let p1 := fun hu => cl546 hu a3 p0
    let p2 := fun hu => cl543 hu a0 a3 p0
    let p3 := of_not_ne (fun hu => cl42 p2 a5 hu)
    let p4 := fun hu => cl275 p3 hu
    let p5 := of_not_ne (fun hu => cl110 hu a0 p4)
    let p6 := fun hu => cl342 hu p5
    let p7 := of_not_ne (fun hu => cl86 p6 a1 hu)
    let p8 := fun hu => cl221 hu p7
    let p9 := fun hu => cl170 hu p7
    let p10 := fun hu => cl333 hu p5
    let p11 := of_not_ne (fun hu => cl78 p10 a2 hu)
    let p12 := fun hu => cl191 hu p11
    let p13 := of_not_ne (fun hu => cl545 p1 hu p8 p9 p12 p6 a4 a6)
    let p14 := fun hu => cl210 hu p13
    let p15 := fun hu => cl396 hu
    let p16 := fun hu => cl369 hu p13
    let p17 := fun hu => cl272 p3 hu
    let p18 := of_not_ne (fun hu => cl106 p16 hu p17)
    let p19 := fun hu => cl349 hu p18
    let p20 := of_not_ne (fun hu => cl90 p15 p19 hu)
    let p21 := fun hu => cl209 hu p20
    let p22 := of_not_ne (fun hu => cl18 p14 hu p21)
    let p23 := fun hu => cl394 hu
    let p24 := of_not_ne (fun hu => cl510 p8 p6 hu p1 a4)
    let p25 := fun hu => cl203 p24 hu
    let p26 := fun hu => cl185 hu a6
    let p27 := of_not_ne (fun hu => cl405 p24 p25 hu p0 p26 p1)
    let p28 := fun hu => cl395 hu
    let p29 := fun hu => cl200 p24 hu
    let p30 := of_not_ne (fun hu => cl82 p28 hu p29)
    let p31 := fun hu => cl325 hu p30
    let p32 := of_not_ne (fun hu => cl490 p27 hu p31)
    let p33 := fun hu => cl284 hu p32
    let p34 := of_not_ne (fun hu => cl46 p23 hu p33)
    cl205 p22 p34
  have cl548 : col 37 = 0 → col 4 ≠ 1 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl396 hu
    let p1 := fun hu => cl210 hu a0
    let p2 := of_not_ne (fun hu => cl18 p1 a1 hu)
    let p3 := fun hu => cl209 p2 hu
    let p4 := of_not_ne (fun hu => cl90 p0 hu p3)
    let p5 := fun hu => cl352 p4 hu
    let p6 := fun hu => cl529 hu
    let p7 := of_not_ne (fun hu => cl158 hu p5 p6)
    let p8 := fun hu => cl279 hu p7
    let p9 := fun hu => cl369 hu a0
    let p10 := fun hu => cl349 p4 hu
    let p11 := of_not_ne (fun hu => cl106 p9 p10 hu)
    let p12 := fun hu => cl272 hu p11
    cl42 p8 a2 p12
  have cl549 : col 24 = 1 → col 10 ≠ 1 → col 36 ≠ 2 → col 8 ≠ 2 → col 34 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl253 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu p0 a3)
    let p2 := fun hu => cl255 p1 hu
    let p3 := of_not_ne (fun hu => cl146 p2 hu a2)
    let p4 := fun hu => cl346 hu p3
    let p5 := fun hu => cl337 hu p3
    let p6 := fun hu => cl361 a0 hu
    let p7 := fun hu => cl313 hu a0
    let p8 := of_not_ne (fun hu => cl547 hu p4 p5 p6 p7 a1 a4)
    let p9 := fun hu => cl373 p8 hu
    let p10 := fun hu => cl305 hu a4
    let p11 := of_not_ne (fun hu => cl539 p9 hu p6 p10)
    let p12 := fun hu => cl165 p11 hu
    let p13 := of_not_ne (fun hu => cl58 p12 hu p10)
    let p14 := fun hu => cl394 hu
    let p15 := fun hu => cl168 p11 hu
    let p16 := of_not_ne (fun hu => cl86 p15 p4 hu)
    let p17 := fun hu => cl221 hu p16
    let p18 := fun hu => cl546 hu p6 p10
    let p19 := of_not_ne (fun hu => cl510 p17 p15 hu p18 p7)
    let p20 := fun hu => cl203 p19 hu
    let p21 := fun hu => cl185 hu a4
    let p22 := of_not_ne (fun hu => cl405 p19 p20 hu p10 p21 p18)
    let p23 := fun hu => cl395 hu
    let p24 := fun hu => cl200 p19 hu
    let p25 := of_not_ne (fun hu => cl82 p23 hu p24)
    let p26 := fun hu => cl325 hu p25
    let p27 := of_not_ne (fun hu => cl490 p22 hu p26)
    let p28 := fun hu => cl284 hu p27
    let p29 := of_not_ne (fun hu => cl46 p14 hu p28)
    let p30 := fun hu => cl205 hu p29
    let p31 := fun hu => cl548 hu p30 a1
    let p32 := of_not_ne (fun hu => cl501 a4 p13 p31 hu p19 p18)
    let p33 := fun hu => cl323 p27 hu
    let p34 := of_not_ne (fun hu => cl150 p31 hu p33)
    let p35 := fun hu => cl111 hu p8
    let p36 := of_not_ne (fun hu => cl536 p34 a1 p35 hu)
    cl191 p32 p36
  have cl550 : col 15 ≠ 1 → col 0 ≠ 1 → col 37 ≠ 0 → col 24 ≠ 1 → col 8 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl365 hu a5
    let p1 := of_not_ne (fun hu => cl423 a3 p0 hu a4 a0)
    let p2 := fun hu => cl213 p1 hu
    let p3 := of_not_ne (fun hu => cl34 p2 hu a4)
    let p4 := fun hu => cl241 hu p3
    let p5 := of_not_ne (fun hu => cl30 hu p4 a6)
    let p6 := fun hu => cl246 p5 hu
    let p7 := of_not_ne (fun hu => cl413 p0 hu a3 a4 a0)
    let p8 := fun hu => cl203 p7 hu
    let p9 := fun hu => cl305 hu a5
    let p10 := fun hu => cl185 hu a5
    let p11 := of_not_ne (fun hu => cl405 p7 p8 hu p9 p10 a1)
    let p12 := fun hu => cl177 hu p11
    let p13 := fun hu => cl141 hu a5
    let p14 := fun hu => cl436 hu p12 a6 p13
    let p15 := fun hu => cl164 hu p7
    let p16 := of_not_ne (fun hu => cl2 hu a1 p15)
    let p17 := fun hu => cl165 p16 hu
    let p18 := of_not_ne (fun hu => cl58 p17 hu p9)
    let p19 := fun hu => cl24 p1 hu
    let p20 := fun hu => cl219 p1 hu
    let p21 := of_not_ne (fun hu => cl545 a1 a2 p19 p15 hu p20 a0 a5)
    let p22 := fun hu => cl194 p21 hu
    let p23 := of_not_ne (fun hu => cl150 a2 hu p22)
    let p24 := fun hu => cl382 hu p23
    let p25 := fun hu => cl434 hu p7 p18 p24
    cl54 p6 p14 p25
  have cl551 : col 0 ≠ 1 → col 37 ≠ 0 → col 10 ≠ 1 → col 8 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl544 hu a3 a4 a5
    let p1 := fun hu => cl549 hu a2 p0 a3 a4
    let p2 := fun hu => cl365 hu a4
    let p3 := of_not_ne (fun hu => cl98 hu p1 p2)
    let p4 := fun hu => cl360 p3 hu
    let p5 := fun hu => cl397 hu
    let p6 := of_not_ne (fun hu => cl550 hu a0 a1 p1 a3 a4 a5)
    let p7 := fun hu => cl310 p6 hu
    let p8 := of_not_ne (fun hu => cl94 p5 p7 hu)
    let p9 := fun hu => cl356 p8 hu
    let p10 := of_not_ne (fun hu => cl122 p4 hu p9)
    let p11 := fun hu => cl379 p10 hu
    let p12 := fun hu => cl301 hu p10
    let p13 := fun hu => cl305 hu a4
    let p14 := of_not_ne (fun hu => cl58 hu p12 p13)
    let p15 := fun hu => cl165 hu p14
    let p16 := of_not_ne (fun hu => cl2 p15 a0 hu)
    let p17 := fun hu => cl173 p16 hu
    let p18 := of_not_ne (fun hu => cl142 hu p11 p17)
    let p19 := fun hu => cl372 hu p18
    let p20 := fun hu => cl252 hu p3
    let p21 := of_not_ne (fun hu => cl34 p20 hu a3)
    let p22 := fun hu => cl256 p21 hu
    let p23 := of_not_ne (fun hu => cl146 hu p22 p0)
    let p24 := fun hu => cl345 hu p23
    let p25 := fun hu => cl170 p16 hu
    let p26 := of_not_ne (fun hu => cl86 p24 hu p25)
    let p27 := fun hu => cl343 p26 hu
    let p28 := of_not_ne (fun hu => cl110 p19 p27 hu)
    let p29 := fun hu => cl335 hu p28
    let p30 := fun hu => cl536 hu a2 p19 p29
    let p31 := of_not_ne (fun hu => cl150 a1 p30 hu)
    let p32 := fun hu => cl275 hu p28
    let p33 := of_not_ne (fun hu => cl42 hu a2 p32)
    let p34 := fun hu => cl276 p33 hu
    let p35 := fun hu => cl336 hu p23
    let p36 := of_not_ne (fun hu => cl78 p35 hu p29)
    let p37 := fun hu => cl190 hu p36
    cl531 p31 p34 p37 p29
  have cl552 : col 0 = 1 → col 21 ≠ 0 → col 5 ≠ 1 → col 15 ≠ 0 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl395 hu
    let p1 := fun hu => cl397 hu
    let p2 := fun hu => cl172 a0 hu
    let p3 := fun hu => cl3 hu a0
    let p4 := of_not_ne (fun hu => cl539 p2 p3 hu a4)
    let p5 := fun hu => cl355 hu p4
    let p6 := of_not_ne (fun hu => cl94 p1 p5 hu)
    let p7 := fun hu => cl311 hu p6
    let p8 := of_not_ne (fun hu => cl62 a3 hu p7)
    let p9 := fun hu => cl307 p8 hu
    let p10 := fun hu => cl169 a0 hu
    let p11 := of_not_ne (fun hu => cl86 a1 p10 hu)
    let p12 := fun hu => cl221 hu p11
    let p13 := of_not_ne (fun hu => cl22 hu a2 p12)
    let p14 := fun hu => cl195 hu p13
    let p15 := fun hu => cl163 a0 hu
    let p16 := of_not_ne (fun hu => cl14 p14 p15 hu)
    let p17 := fun hu => cl200 p16 hu
    cl82 p0 p9 p17
  have cl553 : col 30 = 1 → col 37 = 0 → col 0 ≠ 1 → col 21 ≠ 0 → col 19 ≠ 0 → col 13 ≠ 0 → col 36 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl379 a0 hu
    let p1 := fun hu => cl301 hu a0
    let p2 := fun hu => cl305 hu a7
    let p3 := of_not_ne (fun hu => cl58 hu p1 p2)
    let p4 := fun hu => cl165 hu p3
    let p5 := of_not_ne (fun hu => cl2 p4 a2 hu)
    let p6 := fun hu => cl173 p5 hu
    let p7 := of_not_ne (fun hu => cl142 hu p0 p6)
    let p8 := fun hu => cl372 hu p7
    let p9 := fun hu => cl141 hu a7
    let p10 := of_not_ne (fun hu => cl533 a1 p8 p0 hu a5 p9 a8)
    let p11 := fun hu => cl259 hu p10
    let p12 := fun hu => cl192 hu a1
    let p13 := fun hu => cl480 hu p11 a6 p12
    let p14 := fun hu => cl170 p5 hu
    let p15 := of_not_ne (fun hu => cl86 a3 hu p14)
    let p16 := fun hu => cl343 p15 hu
    let p17 := of_not_ne (fun hu => cl110 p8 p16 hu)
    let p18 := fun hu => cl335 hu p17
    cl78 a4 p13 p18
  have cl554 : col 10 ≠ 1 → col 8 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl544 hu a1 a2 a3
    let p1 := fun hu => cl549 hu a0 p0 a1 a2
    let p2 := fun hu => cl365 hu a2
    let p3 := of_not_ne (fun hu => cl98 hu p1 p2)
    let p4 := fun hu => cl252 hu p3
    let p5 := of_not_ne (fun hu => cl34 p4 hu a1)
    let p6 := fun hu => cl397 hu
    let p7 := fun hu => cl360 p3 hu
    let p8 := fun hu => cl256 p5 hu
    let p9 := of_not_ne (fun hu => cl146 hu p8 p0)
    let p10 := fun hu => cl345 hu p9
    let p11 := fun hu => cl214 hu p5
    let p12 := fun hu => cl312 hu p3
    let p13 := fun hu => cl305 hu a2
    let p14 := fun hu => cl552 hu p10 p11 p12 p13
    let p15 := of_not_ne (fun hu => cl551 p14 hu a0 a1 a2 a3)
    let p16 := fun hu => cl336 hu p9
    let p17 := fun hu => cl241 hu p5
    let p18 := of_not_ne (fun hu => cl30 hu p17 a3)
    let p19 := fun hu => cl246 p18 hu
    let p20 := fun hu => cl553 hu p15 p14 p10 p16 p19 p0 a2 a3
    let p21 := of_not_ne (fun hu => cl122 p7 p20 hu)
    let p22 := fun hu => cl356 hu p21
    let p23 := of_not_ne (fun hu => cl94 p6 hu p22)
    let p24 := fun hu => cl310 hu p23
    let p25 := of_not_ne (fun hu => cl401 p5 hu p2 p24)
    let p26 := fun hu => cl203 p25 hu
    let p27 := fun hu => cl185 hu a2
    let p28 := of_not_ne (fun hu => cl405 p25 p26 hu p13 p27 p14)
    let p29 := fun hu => cl394 hu
    let p30 := of_not_ne (fun hu => cl548 p15 hu a0)
    let p31 := fun hu => cl205 p30 hu
    let p32 := of_not_ne (fun hu => cl46 p29 p31 hu)
    let p33 := fun hu => cl284 p32 hu
    let p34 := of_not_ne (fun hu => cl490 p28 p33 hu)
    let p35 := fun hu => cl395 hu
    let p36 := fun hu => cl200 p25 hu
    let p37 := of_not_ne (fun hu => cl82 p35 hu p36)
    cl325 p34 p37
  have cl555 : col 36 = 0 → col 30 ≠ 1 → col 0 ≠ 1 → col 37 = 0 → col 8 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl255 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 hu a4)
    let p2 := fun hu => cl241 hu p1
    let p3 := of_not_ne (fun hu => cl30 hu p2 a6)
    let p4 := fun hu => cl246 p3 hu
    let p5 := fun hu => cl291 hu a3
    let p6 := fun hu => cl336 hu a0
    let p7 := fun hu => cl387 a3 hu
    let p8 := of_not_ne (fun hu => cl554 hu a4 a5 a6)
    let p9 := fun hu => cl277 p8 hu
    let p10 := of_not_ne (fun hu => cl154 p7 p9 hu)
    let p11 := fun hu => cl341 hu p10
    let p12 := of_not_ne (fun hu => cl78 p6 hu p11)
    let p13 := fun hu => cl148 a0 hu
    let p14 := fun hu => cl192 hu a3
    let p15 := of_not_ne (fun hu => cl480 p12 hu p13 p14)
    let p16 := fun hu => cl259 p15 hu
    let p17 := of_not_ne (fun hu => cl50 p5 p16 hu)
    let p18 := fun hu => cl290 p17 hu
    let p19 := of_not_ne (fun hu => cl54 p4 hu p18)
    let p20 := fun hu => cl345 hu a0
    let p21 := fun hu => cl365 hu a5
    let p22 := fun hu => cl397 hu
    let p23 := fun hu => cl253 p1 hu
    let p24 := of_not_ne (fun hu => cl98 hu p23 p21)
    let p25 := fun hu => cl360 p24 hu
    let p26 := of_not_ne (fun hu => cl122 p25 a1 hu)
    let p27 := fun hu => cl356 hu p26
    let p28 := of_not_ne (fun hu => cl94 p22 hu p27)
    let p29 := fun hu => cl310 hu p28
    let p30 := of_not_ne (fun hu => cl401 p1 hu p21 p29)
    let p31 := fun hu => cl214 hu p1
    let p32 := of_not_ne (fun hu => cl408 p30 hu p23 p31 a2 p28)
    let p33 := fun hu => cl17 hu p30
    let p34 := of_not_ne (fun hu => cl423 p23 p21 hu a4 p29)
    let p35 := fun hu => cl24 p34 hu
    let p36 := fun hu => cl141 hu a5
    let p37 := fun hu => cl380 p26 hu
    let p38 := of_not_ne (fun hu => cl438 p20 p32 p33 a6 p35 p36 p13 hu p16 p11 p37)
    cl295 p19 p38
  have cl556 : col 36 = 1 → col 21 ≠ 0 → col 19 ≠ 2 → col 27 ≠ 1 → col 36 ≠ 2 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl256 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu p0 a5)
    let p2 := fun hu => cl346 hu a0
    let p3 := of_not_ne (fun hu => cl86 a1 p2 hu)
    let p4 := fun hu => cl221 hu p3
    cl476 p1 a3 a1 p4 a4 a2
  have cl557 : col 21 ≠ 0 → col 0 ≠ 1 → col 37 = 0 → col 8 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl387 a2 hu
    let p1 := of_not_ne (fun hu => cl554 hu a3 a4 a5)
    let p2 := fun hu => cl277 p1 hu
    let p3 := of_not_ne (fun hu => cl154 p0 p2 hu)
    let p4 := fun hu => cl341 hu p3
    let p5 := fun hu => cl274 p1 hu
    let p6 := fun hu => cl544 hu a3 a4 a5
    let p7 := fun hu => cl556 hu a0 p4 p5 p6 a3
    let p8 := of_not_ne (fun hu => cl146 hu p7 p6)
    let p9 := fun hu => cl255 hu p8
    let p10 := of_not_ne (fun hu => cl34 p9 hu a3)
    let p11 := fun hu => cl241 hu p10
    let p12 := of_not_ne (fun hu => cl30 hu p11 a5)
    let p13 := of_not_ne (fun hu => cl555 p8 hu a1 a2 a3 a4 a5)
    let p14 := fun hu => cl336 hu p8
    let p15 := of_not_ne (fun hu => cl553 p13 a2 a1 a0 p14 hu p6 a4 a5)
    cl246 p12 p15
  have cl558 : col 0 ≠ 1 → col 37 = 0 → col 8 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl557 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl345 p0 hu
    let p2 := fun hu => cl544 hu a2 a3 a4
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl256 hu p3
    let p5 := of_not_ne (fun hu => cl34 hu p4 a2)
    let p6 := fun hu => cl240 hu p5
    let p7 := of_not_ne (fun hu => cl30 p6 hu a4)
    let p8 := fun hu => cl247 p7 hu
    let p9 := fun hu => cl321 hu a1
    let p10 := fun hu => cl394 hu
    let p11 := fun hu => cl210 hu a1
    let p12 := fun hu => cl396 hu
    let p13 := fun hu => cl369 hu a1
    let p14 := of_not_ne (fun hu => cl554 hu a2 a3 a4)
    let p15 := fun hu => cl271 p14 hu
    let p16 := of_not_ne (fun hu => cl106 p13 p15 hu)
    let p17 := fun hu => cl350 hu p16
    let p18 := of_not_ne (fun hu => cl90 p12 hu p17)
    let p19 := fun hu => cl208 hu p18
    let p20 := of_not_ne (fun hu => cl18 p11 p19 hu)
    let p21 := fun hu => cl206 p20 hu
    let p22 := of_not_ne (fun hu => cl46 p10 hu p21)
    let p23 := fun hu => cl283 p22 hu
    let p24 := of_not_ne (fun hu => cl70 p9 p23 hu)
    let p25 := fun hu => cl320 p24 hu
    let p26 := fun hu => cl381 hu a1
    let p27 := fun hu => cl485 hu p8 p25 p26
    let p28 := fun hu => cl185 hu a3
    let p29 := fun hu => cl286 p22 hu
    let p30 := fun hu => cl168 hu p0
    let p31 := of_not_ne (fun hu => cl2 p30 a0 hu)
    let p32 := fun hu => cl164 p31 hu
    cl505 p27 p28 p25 p29 p32
  have cl559 : col 0 = 1 → col 10 = 1 → col 34 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl172 a0 hu
    let p1 := of_not_ne (fun hu => cl534 a1 hu p0)
    let p2 := fun hu => cl342 hu p1
    let p3 := fun hu => cl3 hu a0
    let p4 := fun hu => cl305 hu a2
    let p5 := of_not_ne (fun hu => cl539 p0 p3 hu p4)
    let p6 := fun hu => cl361 hu p5
    let p7 := fun hu => cl365 hu a2
    let p8 := of_not_ne (fun hu => cl98 hu p6 p7)
    let p9 := fun hu => cl312 hu p8
    let p10 := of_not_ne (fun hu => cl552 a0 p2 hu p9 p4)
    let p11 := fun hu => cl397 hu
    let p12 := fun hu => cl355 hu p5
    let p13 := of_not_ne (fun hu => cl94 p11 p12 hu)
    let p14 := fun hu => cl311 hu p13
    let p15 := of_not_ne (fun hu => cl62 p9 hu p14)
    cl217 p10 p15
  have cl560 : col 30 = 1 → col 0 ≠ 1 → col 35 ≠ 0 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl301 hu a0
    let p1 := of_not_ne (fun hu => cl58 hu p0 a3)
    let p2 := fun hu => cl165 hu p1
    let p3 := fun hu => cl379 a0 hu
    let p4 := of_not_ne (fun hu => cl142 a2 p3 hu)
    let p5 := fun hu => cl173 hu p4
    cl2 p2 a1 p5
  have cl562 : col 15 ≠ 1 → col 0 ≠ 2 → col 21 ≠ 0 → col 8 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl554 hu a3 a4 a5)
    let p1 := fun hu => cl559 hu p0 a4
    let p2 := fun hu => cl558 p1 hu a3 a4 a5
    let p3 := of_not_ne (fun hu => cl550 a0 p1 p2 hu a3 a4 a5)
    let p4 := fun hu => cl253 hu p3
    let p5 := of_not_ne (fun hu => cl34 hu p4 a3)
    let p6 := fun hu => cl255 p5 hu
    let p7 := fun hu => cl544 hu a3 a4 a5
    let p8 := of_not_ne (fun hu => cl146 p6 hu p7)
    let p9 := fun hu => cl346 hu p8
    let p10 := of_not_ne (fun hu => cl86 a2 p9 hu)
    let p11 := fun hu => cl221 hu p10
    let p12 := of_not_ne (fun hu => cl2 hu p1 a1)
    let p13 := fun hu => cl165 p12 hu
    let p14 := fun hu => cl305 hu a4
    let p15 := of_not_ne (fun hu => cl58 p13 hu p14)
    let p16 := fun hu => cl274 p0 hu
    let p17 := of_not_ne (fun hu => cl556 p8 a2 hu p16 p7 a3)
    let p18 := fun hu => cl191 hu p17
    let p19 := fun hu => cl501 a4 p15 p2 p18 hu p1
    cl510 p11 a2 p19 p1 a0
  have cl563 : col 15 = 1 → col 30 ≠ 1 → col 24 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl313 a0 hu
    let p1 := of_not_ne (fun hu => cl98 hu p0 a2)
    let p2 := fun hu => cl360 p1 hu
    let p3 := fun hu => cl397 hu
    let p4 := fun hu => cl310 a0 hu
    let p5 := of_not_ne (fun hu => cl94 p3 p4 hu)
    let p6 := fun hu => cl356 p5 hu
    cl122 p2 a1 p6
  have cl564 : col 21 = 0 → col 8 = 0 → col 15 ≠ 1 → col 37 ≠ 0 → col 38 ≠ 1 → col 27 ≠ 1 → col 36 ≠ 2 → col 8 ≠ 2 → col 34 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl240 hu a1
    let p1 := fun hu => cl251 hu a8
    let p2 := of_not_ne (fun hu => cl30 p0 hu p1)
    let p3 := fun hu => cl87 a0 hu
    let p4 := of_not_ne (fun hu => cl516 a0 a6 hu a5)
    let p5 := fun hu => cl189 hu p4
    let p6 := fun hu => cl80 p4 hu
    let p7 := fun hu => cl540 hu a4 p5 p6
    let p8 := of_not_ne (fun hu => cl150 a3 hu p7)
    let p9 := fun hu => cl193 hu p8
    let p10 := of_not_ne (fun hu => cl460 a0 p3 hu a6 p9 p6)
    let p11 := fun hu => cl40 p10 hu
    let p12 := fun hu => cl292 hu p8
    let p13 := of_not_ne (fun hu => cl406 p2 hu p11 p12)
    let p14 := fun hu => cl305 hu a8
    let p15 := fun hu => cl141 hu a8
    let p16 := of_not_ne (fun hu => cl429 a0 p14 hu p11 a1 a7 p15 p8 a2)
    cl56 p13 p16
  have cl565 : col 8 ≠ 2 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl554 hu a0 a1 a2)
    let p1 := fun hu => cl559 hu p0 a1
    let p2 := fun hu => cl280 p0 hu
    let p3 := fun hu => cl529 hu
    let p4 := of_not_ne (fun hu => cl158 hu p2 p3)
    let p5 := fun hu => cl384 hu p4
    let p6 := fun hu => cl305 hu a1
    let p7 := fun hu => cl560 hu p1 p5 p6
    let p8 := fun hu => cl365 hu a1
    let p9 := fun hu => cl563 hu p7 p8
    let p10 := fun hu => cl558 p1 hu a0 a1 a2
    let p11 := of_not_ne (fun hu => cl550 p9 p1 p10 hu a0 a1 a2)
    let p12 := fun hu => cl253 hu p11
    let p13 := of_not_ne (fun hu => cl34 hu p12 a0)
    let p14 := fun hu => cl277 p0 hu
    let p15 := fun hu => cl274 p0 hu
    let p16 := fun hu => cl544 hu a0 a1 a2
    let p17 := fun hu => cl564 hu p13 p9 p10 p14 p15 p16 a0 a1
    let p18 := of_not_ne (fun hu => cl562 p9 hu p17 a0 a1 a2)
    let p19 := fun hu => cl255 p13 hu
    let p20 := of_not_ne (fun hu => cl146 p19 hu p16)
    let p21 := fun hu => cl346 hu p20
    let p22 := of_not_ne (fun hu => cl86 p17 p21 hu)
    cl170 p18 p22
  have cl566 : col 37 ≠ 0 → col 15 ≠ 1 → col 21 ≠ 0 → col 0 ≠ 1 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl565 hu a4 a5)
    let p1 := fun hu => cl215 hu p0
    let p2 := of_not_ne (fun hu => cl510 p1 a2 hu a3 a1)
    let p3 := fun hu => cl164 hu p2
    let p4 := of_not_ne (fun hu => cl545 a3 a0 p1 p3 hu a2 a1 a4)
    let p5 := fun hu => cl194 p4 hu
    let p6 := of_not_ne (fun hu => cl150 a0 hu p5)
    let p7 := fun hu => cl203 p2 hu
    let p8 := fun hu => cl305 hu a4
    let p9 := fun hu => cl185 hu a4
    let p10 := of_not_ne (fun hu => cl405 p2 p7 hu p8 p9 a3)
    let p11 := fun hu => cl177 hu p10
    let p12 := fun hu => cl141 hu a4
    let p13 := fun hu => cl436 hu p11 a5 p12
    let p14 := of_not_ne (fun hu => cl2 hu a3 p3)
    let p15 := fun hu => cl165 p14 hu
    let p16 := of_not_ne (fun hu => cl58 p15 hu p8)
    let p17 := fun hu => cl382 hu p6
    let p18 := fun hu => cl434 hu p2 p16 p17
    let p19 := of_not_ne (fun hu => cl54 hu p13 p18)
    let p20 := fun hu => cl246 hu p19
    let p21 := of_not_ne (fun hu => cl30 p20 hu a5)
    let p22 := fun hu => cl244 p21 hu
    let p23 := fun hu => cl257 p0 hu
    let p24 := fun hu => cl12 hu p4
    let p25 := fun hu => cl480 hu p22 p23 p24
    let p26 := fun hu => cl191 p4 hu
    let p27 := of_not_ne (fun hu => cl78 hu p25 p26)
    let p28 := fun hu => cl333 p27 hu
    let p29 := fun hu => cl433 hu p1 a1
    let p30 := fun hu => cl292 hu p6
    let p31 := of_not_ne (fun hu => cl437 p14 a2 p16 p29 a5 p12 p23 p17 p30 p26 hu)
    let p32 := fun hu => cl145 hu p31
    let p33 := fun hu => cl534 hu p28 p32
    cl536 p6 p33 p28 p26
  have cl567 : col 19 = 0 → col 27 ≠ 1 → col 21 ≠ 0 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl336 a0 hu
    let p1 := of_not_ne (fun hu => cl146 p0 hu a3)
    let p2 := fun hu => cl346 hu p1
    let p3 := fun hu => cl333 a0 hu
    let p4 := of_not_ne (fun hu => cl110 p3 a1 hu)
    let p5 := fun hu => cl344 hu p4
    cl86 a2 p2 p5
  have cl568 : col 15 ≠ 1 → col 21 ≠ 0 → col 0 ≠ 1 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl566 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl394 hu
    let p2 := of_not_ne (fun hu => cl565 hu a3 a4)
    let p3 := fun hu => cl215 hu p2
    let p4 := of_not_ne (fun hu => cl510 p3 a1 hu a2 a0)
    let p5 := fun hu => cl203 p4 hu
    let p6 := fun hu => cl305 hu a3
    let p7 := fun hu => cl185 hu a3
    let p8 := of_not_ne (fun hu => cl405 p4 p5 hu p6 p7 a2)
    let p9 := fun hu => cl395 hu
    let p10 := fun hu => cl200 p4 hu
    let p11 := of_not_ne (fun hu => cl82 p9 hu p10)
    let p12 := fun hu => cl325 hu p11
    let p13 := of_not_ne (fun hu => cl490 p8 hu p12)
    let p14 := fun hu => cl284 hu p13
    let p15 := of_not_ne (fun hu => cl46 p1 hu p14)
    let p16 := fun hu => cl205 hu p15
    let p17 := of_not_ne (fun hu => cl548 p0 p16 hu)
    let p18 := fun hu => cl274 p17 hu
    let p19 := fun hu => cl257 p2 hu
    let p20 := fun hu => cl567 hu p18 a1 p19
    let p21 := fun hu => cl387 p0 hu
    let p22 := fun hu => cl277 p17 hu
    let p23 := of_not_ne (fun hu => cl154 p21 p22 hu)
    let p24 := fun hu => cl341 hu p23
    let p25 := of_not_ne (fun hu => cl78 p20 hu p24)
    let p26 := fun hu => cl192 hu p0
    let p27 := of_not_ne (fun hu => cl480 p25 hu p19 p26)
    let p28 := fun hu => cl244 hu p27
    let p29 := of_not_ne (fun hu => cl30 hu p28 a4)
    let p30 := fun hu => cl246 p29 hu
    let p31 := fun hu => cl177 hu p8
    let p32 := fun hu => cl141 hu a3
    let p33 := fun hu => cl436 hu p31 a4 p32
    let p34 := fun hu => cl291 hu p0
    let p35 := fun hu => cl259 p27 hu
    let p36 := of_not_ne (fun hu => cl50 p34 p35 hu)
    let p37 := fun hu => cl290 p36 hu
    cl54 p30 p33 p37
  have cl569 : col 21 ≠ 0 → col 0 ≠ 1 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl568 hu a0 a1 a2 a3)
    let p1 := fun hu => cl365 hu a2
    let p2 := of_not_ne (fun hu => cl563 p0 hu p1)
    let p3 := fun hu => cl305 hu a2
    let p4 := of_not_ne (fun hu => cl560 p2 a1 hu p3)
    let p5 := fun hu => cl372 hu p4
    let p6 := fun hu => cl379 p2 hu
    let p7 := fun hu => cl534 hu p5 p6
    let p8 := fun hu => cl301 hu p2
    let p9 := of_not_ne (fun hu => cl58 hu p8 p3)
    let p10 := fun hu => cl165 hu p9
    let p11 := of_not_ne (fun hu => cl2 p10 a1 hu)
    let p12 := fun hu => cl170 p11 hu
    let p13 := of_not_ne (fun hu => cl86 a0 hu p12)
    let p14 := fun hu => cl343 p13 hu
    let p15 := of_not_ne (fun hu => cl110 p5 p14 hu)
    let p16 := fun hu => cl335 hu p15
    let p17 := fun hu => cl536 hu p7 p5 p16
    let p18 := fun hu => cl275 hu p15
    let p19 := of_not_ne (fun hu => cl42 hu p7 p18)
    let p20 := fun hu => cl276 p19 hu
    let p21 := of_not_ne (fun hu => cl565 hu a2 a3)
    let p22 := fun hu => cl257 p21 hu
    let p23 := fun hu => cl567 hu p14 a0 p22
    let p24 := of_not_ne (fun hu => cl78 p23 hu p16)
    let p25 := fun hu => cl190 hu p24
    let p26 := fun hu => cl531 hu p20 p25 p16
    let p27 := of_not_ne (fun hu => cl150 hu p17 p26)
    let p28 := of_not_ne (fun hu => cl553 p2 p27 a1 a0 p23 hu p22 a2 a3)
    let p29 := fun hu => cl246 hu p28
    let p30 := fun hu => cl192 hu p27
    let p31 := of_not_ne (fun hu => cl480 p24 hu p22 p30)
    let p32 := fun hu => cl244 hu p31
    cl30 p29 p32 a3
  have cl570 : col 30 = 1 → col 15 ≠ 1 → col 24 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl361 hu a0
    let p1 := of_not_ne (fun hu => cl98 hu p0 a2)
    let p2 := fun hu => cl312 hu p1
    let p3 := fun hu => cl397 hu
    let p4 := fun hu => cl355 hu a0
    let p5 := of_not_ne (fun hu => cl94 p3 p4 hu)
    let p6 := fun hu => cl311 hu p5
    cl62 p2 a1 p6
  have cl571 : col 37 = 0 → col 18 ≠ 1 → col 0 ≠ 1 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl185 hu a3
    let p1 := of_not_ne (fun hu => cl569 hu a2 a3 a4)
    let p2 := fun hu => cl219 hu p1
    let p3 := of_not_ne (fun hu => cl565 hu a3 a4)
    let p4 := fun hu => cl215 hu p3
    let p5 := of_not_ne (fun hu => cl22 p2 hu p4)
    let p6 := fun hu => cl196 hu p5
    let p7 := fun hu => cl168 hu p1
    let p8 := of_not_ne (fun hu => cl2 p7 a2 hu)
    let p9 := fun hu => cl164 p8 hu
    let p10 := of_not_ne (fun hu => cl14 hu p6 p9)
    let p11 := fun hu => cl201 p10 hu
    let p12 := fun hu => cl321 hu a0
    let p13 := fun hu => cl394 hu
    let p14 := fun hu => cl210 hu a0
    let p15 := fun hu => cl396 hu
    let p16 := fun hu => cl369 hu a0
    let p17 := fun hu => cl217 p5 hu
    let p18 := fun hu => cl365 hu a3
    let p19 := fun hu => cl570 hu p17 p18
    let p20 := fun hu => cl305 hu a3
    let p21 := of_not_ne (fun hu => cl539 hu p7 p19 p20)
    let p22 := fun hu => cl373 hu p21
    let p23 := fun hu => cl87 p1 hu
    let p24 := fun hu => cl342 p1 hu
    let p25 := fun hu => cl257 p3 hu
    let p26 := fun hu => cl442 hu p24 p23 p25
    let p27 := of_not_ne (fun hu => cl547 p22 p23 p26 p19 p17 hu a3)
    let p28 := fun hu => cl271 p27 hu
    let p29 := of_not_ne (fun hu => cl106 p16 p28 hu)
    let p30 := fun hu => cl350 hu p29
    let p31 := of_not_ne (fun hu => cl90 p15 hu p30)
    let p32 := fun hu => cl208 hu p31
    let p33 := of_not_ne (fun hu => cl18 p14 p32 hu)
    let p34 := fun hu => cl206 p33 hu
    let p35 := of_not_ne (fun hu => cl46 p13 hu p34)
    let p36 := fun hu => cl283 p35 hu
    let p37 := of_not_ne (fun hu => cl70 p12 p36 hu)
    let p38 := fun hu => cl320 p37 hu
    let p39 := of_not_ne (fun hu => cl471 hu p0 p11 p38 a1)
    let p40 := fun hu => cl381 hu a0
    let p41 := of_not_ne (fun hu => cl485 p39 hu p38 p40)
    let p42 := fun hu => cl247 hu p41
    let p43 := of_not_ne (fun hu => cl30 hu p42 a4)
    let p44 := fun hu => cl243 p43 hu
    let p45 := fun hu => cl291 hu a0
    let p46 := fun hu => cl289 hu p41
    let p47 := of_not_ne (fun hu => cl50 p45 p46 hu)
    let p48 := fun hu => cl260 hu p47
    let p49 := fun hu => cl192 hu a0
    cl507 p44 p48 p25 p26 p49
  have cl572 : col 37 = 1 → col 0 ≠ 1 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl569 hu a1 a2 a3)
    let p1 := fun hu => cl168 hu p0
    let p2 := of_not_ne (fun hu => cl2 p1 a1 hu)
    let p3 := fun hu => cl87 p0 hu
    let p4 := fun hu => cl219 hu p0
    let p5 := of_not_ne (fun hu => cl565 hu a2 a3)
    let p6 := fun hu => cl215 hu p5
    let p7 := of_not_ne (fun hu => cl22 p4 hu p6)
    let p8 := fun hu => cl196 hu p7
    let p9 := fun hu => cl164 p2 hu
    let p10 := of_not_ne (fun hu => cl14 hu p8 p9)
    let p11 := fun hu => cl201 p10 hu
    let p12 := fun hu => cl141 hu a2
    let p13 := fun hu => cl257 p5 hu
    let p14 := fun hu => cl382 hu a0
    let p15 := fun hu => cl322 hu a0
    let p16 := fun hu => cl292 hu a0
    let p17 := fun hu => cl193 hu a0
    let p18 := fun hu => cl217 p7 hu
    let p19 := fun hu => cl365 hu a2
    let p20 := fun hu => cl570 hu p18 p19
    let p21 := fun hu => cl305 hu a2
    let p22 := of_not_ne (fun hu => cl539 hu p1 p20 p21)
    let p23 := fun hu => cl373 hu p22
    let p24 := of_not_ne (fun hu => cl516 p0 p13 hu p23)
    let p25 := fun hu => cl80 p24 hu
    let p26 := fun hu => cl173 p2 hu
    let p27 := fun hu => cl439 hu p8 a3 p6 p12 p13 p14 p15 p16 p17 p25 p26
    cl440 p2 p3 p11 p27 a3 p12 p13 p14 p15 p16 p17 p25
  have cl573 : col 0 ≠ 1 → col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl572 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl569 hu a0 a1 a2)
    let p2 := fun hu => cl168 hu p1
    let p3 := fun hu => cl219 hu p1
    let p4 := of_not_ne (fun hu => cl565 hu a1 a2)
    let p5 := fun hu => cl215 hu p4
    let p6 := of_not_ne (fun hu => cl22 p3 hu p5)
    let p7 := fun hu => cl217 p6 hu
    let p8 := fun hu => cl365 hu a1
    let p9 := fun hu => cl570 hu p7 p8
    let p10 := fun hu => cl305 hu a1
    let p11 := of_not_ne (fun hu => cl539 hu p2 p9 p10)
    let p12 := fun hu => cl373 hu p11
    let p13 := fun hu => cl87 p1 hu
    let p14 := fun hu => cl342 p1 hu
    let p15 := fun hu => cl257 p4 hu
    let p16 := fun hu => cl442 hu p14 p13 p15
    let p17 := of_not_ne (fun hu => cl547 p12 p13 p16 p9 p7 hu a1)
    let p18 := fun hu => cl277 p17 hu
    let p19 := of_not_ne (fun hu => cl516 p1 p15 hu p12)
    let p20 := fun hu => cl189 hu p19
    let p21 := fun hu => cl80 p19 hu
    let p22 := fun hu => cl540 hu p18 p20 p21
    let p23 := of_not_ne (fun hu => cl150 hu p0 p22)
    let p24 := fun hu => cl210 hu p23
    let p25 := fun hu => cl396 hu
    let p26 := fun hu => cl369 hu p23
    let p27 := fun hu => cl271 p17 hu
    let p28 := of_not_ne (fun hu => cl106 p26 p27 hu)
    let p29 := fun hu => cl350 hu p28
    let p30 := of_not_ne (fun hu => cl90 p25 hu p29)
    let p31 := fun hu => cl208 hu p30
    let p32 := fun hu => cl394 hu
    let p33 := of_not_ne (fun hu => cl571 p23 hu a0 a1 a2)
    let p34 := fun hu => cl286 hu p33
    let p35 := of_not_ne (fun hu => cl46 p32 p34 hu)
    let p36 := fun hu => cl206 hu p35
    cl18 p24 p31 p36
  have cl574 : col 34 = 2 → col 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl573 hu a0 a1)
    let p1 := fun hu => cl172 p0 hu
    let p2 := fun hu => cl3 hu p0
    let p3 := fun hu => cl305 hu a0
    let p4 := of_not_ne (fun hu => cl539 p1 p2 hu p3)
    let p5 := fun hu => cl365 hu a0
    let p6 := of_not_ne (fun hu => cl570 p4 hu p5)
    let p7 := fun hu => cl217 hu p6
    let p8 := of_not_ne (fun hu => cl565 hu a0 a1)
    let p9 := fun hu => cl215 hu p8
    let p10 := of_not_ne (fun hu => cl22 hu p7 p9)
    let p11 := fun hu => cl63 hu p6
    let p12 := of_not_ne (fun hu => cl552 p0 hu p7 p11 p3)
    cl219 p10 p12
  have cl575 : col 15 = 1 → col 5 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl217 hu a0
    let p1 := of_not_ne (fun hu => cl22 hu p0 a1)
    let p2 := fun hu => cl195 hu p1
    let p3 := fun hu => cl395 hu
    let p4 := fun hu => cl307 a0 hu
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    let p6 := fun hu => cl200 hu p5
    cl14 p2 a2 p6
  have cl576 : col 17 ≠ 2 → col 17 ≠ 0 → col 25 ≠ 2 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl490 hu a0 a3
    let p1 := of_not_ne (fun hu => cl70 a1 hu a0)
    let p2 := fun hu => cl319 p1 hu
    cl102 p0 p2 a2
  have cl577 : col 37 = 0 → col 9 ≠ 1 → col 25 ≠ 2 → col 18 ≠ 1 → col 36 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl321 hu a0
    let p2 := of_not_ne (fun hu => cl576 hu p1 a2 a3)
    let p3 := fun hu => cl284 hu p2
    let p4 := of_not_ne (fun hu => cl46 p0 hu p3)
    let p5 := fun hu => cl205 hu p4
    let p6 := of_not_ne (fun hu => cl548 a0 p5 hu)
    let p7 := fun hu => cl274 p6 hu
    let p8 := fun hu => cl567 hu p7 a5 a4
    let p9 := fun hu => cl192 hu a0
    let p10 := fun hu => cl480 hu a1 a4 p9
    let p11 := of_not_ne (fun hu => cl78 p8 p10 hu)
    let p12 := fun hu => cl387 a0 hu
    let p13 := fun hu => cl277 p6 hu
    let p14 := of_not_ne (fun hu => cl154 p12 p13 hu)
    cl341 p11 p14
  have cl578 : col 5 = 0 → col 15 ≠ 1 → col 0 = 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl216 a0 hu
    let p1 := of_not_ne (fun hu => cl62 p0 a1 hu)
    let p2 := fun hu => cl314 p1 hu
    let p3 := fun hu => cl570 hu a1 p2
    let p4 := fun hu => cl172 a2 hu
    let p5 := fun hu => cl538 hu p4
    let p6 := of_not_ne (fun hu => cl122 hu p3 p5)
    let p7 := fun hu => cl360 hu p6
    let p8 := of_not_ne (fun hu => cl98 p7 hu p2)
    let p9 := fun hu => cl364 p8 hu
    let p10 := fun hu => cl574 hu a3
    let p11 := of_not_ne (fun hu => cl138 hu p9 p10)
    let p12 := fun hu => cl249 hu p11
    let p13 := of_not_ne (fun hu => cl30 p12 hu a3)
    let p14 := fun hu => cl244 p13 hu
    let p15 := fun hu => cl183 hu p11
    let p16 := fun hu => cl195 hu a0
    let p17 := fun hu => cl163 a2 hu
    let p18 := of_not_ne (fun hu => cl14 p16 p17 hu)
    let p19 := fun hu => cl496 hu p15 p18
    let p20 := fun hu => cl395 hu
    let p21 := fun hu => cl200 p18 hu
    let p22 := of_not_ne (fun hu => cl82 p20 hu p21)
    let p23 := fun hu => cl325 hu p22
    let p24 := fun hu => cl219 a0 hu
    let p25 := fun hu => cl169 a2 hu
    let p26 := of_not_ne (fun hu => cl86 p24 p25 hu)
    let p27 := fun hu => cl347 p26 hu
    let p28 := fun hu => cl577 hu p14 p19 p23 p27 p24
    let p29 := of_not_ne (fun hu => cl499 p11 p14 p28 hu p18)
    let p30 := fun hu => cl194 p29 hu
    let p31 := of_not_ne (fun hu => cl150 p28 hu p30)
    let p32 := fun hu => cl12 hu p29
    let p33 := fun hu => cl480 hu p14 p27 p32
    let p34 := fun hu => cl191 p29 hu
    let p35 := of_not_ne (fun hu => cl78 hu p33 p34)
    let p36 := fun hu => cl333 p35 hu
    let p37 := fun hu => cl534 hu p36 p4
    cl536 p31 p37 p36 p34
  have cl579 : col 34 = 1 → col 8 ≠ 1 → col 15 ≠ 1 → col 30 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl364 hu a0
    let p1 := fun hu => cl250 hu a0
    let p2 := of_not_ne (fun hu => cl30 hu p1 a4)
    let p3 := fun hu => cl240 p2 hu
    let p4 := of_not_ne (fun hu => cl34 p3 a1 hu)
    let p5 := fun hu => cl254 p4 hu
    let p6 := of_not_ne (fun hu => cl98 hu p0 p5)
    let p7 := fun hu => cl570 hu a2 p5
    let p8 := of_not_ne (fun hu => cl122 hu p7 a3)
    cl360 p6 p8
  have cl580 : col 27 ≠ 0 → col 19 ≠ 2 → col 37 = 1 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl534 hu a0 a3
    cl536 a2 p0 a0 a1
  have cl581 : col 19 ≠ 2 → col 19 ≠ 1 → col 37 = 1 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl78 hu a1 a0)
    let p1 := fun hu => cl333 p0 hu
    let p2 := fun hu => cl534 hu p1 a3
    cl536 a2 p2 p1 a0
  have cl582 : col 37 ≠ 0 → col 3 = 2 → col 9 ≠ 1 → col 34 = 0 → col 0 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl499 a3 a2 a0 hu a1)
    let p1 := fun hu => cl191 p0 hu
    let p2 := fun hu => cl194 p0 hu
    let p3 := of_not_ne (fun hu => cl150 a0 hu p2)
    let p4 := fun hu => cl172 a4 hu
    let p5 := of_not_ne (fun hu => cl580 hu p1 p3 p4)
    let p6 := fun hu => cl342 hu p5
    let p7 := fun hu => cl169 a4 hu
    let p8 := of_not_ne (fun hu => cl86 p6 p7 hu)
    let p9 := of_not_ne (fun hu => cl581 p1 hu p3 p4)
    let p10 := fun hu => cl12 hu p0
    let p11 := of_not_ne (fun hu => cl480 p9 a2 hu p10)
    cl347 p8 p11
  have cl583 : col 3 = 2 → col 9 ≠ 1 → col 34 = 0 → col 0 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl582 hu a0 a1 a2 a3)
    let p1 := fun hu => cl394 hu
    let p2 := fun hu => cl321 hu p0
    let p3 := fun hu => cl183 hu a2
    let p4 := fun hu => cl496 hu p3 a0
    let p5 := fun hu => cl395 hu
    let p6 := fun hu => cl200 a0 hu
    let p7 := of_not_ne (fun hu => cl82 p5 hu p6)
    let p8 := fun hu => cl325 hu p7
    let p9 := of_not_ne (fun hu => cl576 hu p2 p4 p8)
    let p10 := fun hu => cl284 hu p9
    let p11 := of_not_ne (fun hu => cl46 p1 hu p10)
    let p12 := fun hu => cl205 hu p11
    let p13 := of_not_ne (fun hu => cl548 p0 p12 hu)
    let p14 := fun hu => cl172 a3 hu
    let p15 := of_not_ne (fun hu => cl534 p13 hu p14)
    let p16 := fun hu => cl342 hu p15
    let p17 := fun hu => cl169 a3 hu
    let p18 := of_not_ne (fun hu => cl86 p16 p17 hu)
    let p19 := of_not_ne (fun hu => cl577 p0 a1 p4 p8 hu p16)
    cl347 p18 p19
  have cl584 : col 37 = 0 → col 25 ≠ 2 → col 18 ≠ 1 → col 9 ≠ 1 → col 0 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl321 hu a0
    let p2 := of_not_ne (fun hu => cl576 hu p1 a1 a2)
    let p3 := fun hu => cl284 hu p2
    let p4 := of_not_ne (fun hu => cl46 p0 hu p3)
    let p5 := fun hu => cl205 hu p4
    let p6 := of_not_ne (fun hu => cl548 a0 p5 hu)
    let p7 := fun hu => cl172 a4 hu
    let p8 := of_not_ne (fun hu => cl534 p6 hu p7)
    let p9 := fun hu => cl342 hu p8
    let p10 := fun hu => cl169 a4 hu
    let p11 := of_not_ne (fun hu => cl86 p9 p10 hu)
    let p12 := of_not_ne (fun hu => cl577 a0 a3 a1 a2 hu p9)
    cl347 p11 p12
  have cl585 : col 37 = 1 → col 36 ≠ 2 → col 18 ≠ 1 → col 28 ≠ 2 → col 34 ≠ 1 → col 35 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl574 hu a6
    let p1 := of_not_ne (fun hu => cl138 hu a4 p0)
    let p2 := of_not_ne (fun hu => cl445 p1 hu a2 a3 a6 a4 a0)
    let p3 := fun hu => cl186 hu p2
    let p4 := fun hu => cl193 hu a0
    let p5 := of_not_ne (fun hu => cl10 p3 p4 hu)
    let p6 := fun hu => cl39 p2 hu
    let p7 := fun hu => cl480 hu p6 a1 p3
    let p8 := of_not_ne (fun hu => cl581 hu p7 a0 a5)
    cl191 p5 p8
  have cl586 : col 37 = 2 → col 33 ≠ 0 → col 25 ≠ 2 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := fun hu => cl490 hu p0 a3
    let p2 := of_not_ne (fun hu => cl102 p1 hu a2)
    let p3 := fun hu => cl383 hu a0
    let p4 := of_not_ne (fun hu => cl134 a1 hu p3)
    cl367 p2 p4
  have cl587 : col 34 ≠ 1 → col 0 = 1 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl169 a1 hu
    let p1 := fun hu => cl574 hu a2
    let p2 := of_not_ne (fun hu => cl138 hu a0 p1)
    let p3 := fun hu => cl183 hu p2
    let p4 := fun hu => cl163 a1 hu
    let p5 := fun hu => cl249 hu p2
    let p6 := of_not_ne (fun hu => cl30 p5 hu a2)
    let p7 := fun hu => cl244 p6 hu
    let p8 := fun hu => cl583 hu p7 p2 a1
    let p9 := of_not_ne (fun hu => cl14 hu p4 p8)
    let p10 := fun hu => cl201 p9 hu
    let p11 := fun hu => cl303 hu p2
    let p12 := fun hu => cl166 a1 hu
    let p13 := of_not_ne (fun hu => cl58 p11 p12 hu)
    let p14 := fun hu => cl299 p13 hu
    let p15 := of_not_ne (fun hu => cl114 p10 hu p14)
    let p16 := fun hu => cl181 hu p15
    let p17 := of_not_ne (fun hu => cl6 p3 p16 hu)
    let p18 := fun hu => cl179 p17 hu
    let p19 := fun hu => cl331 hu p15
    let p20 := fun hu => cl584 hu p18 p19 p7 a1
    let p21 := fun hu => cl436 hu p3 a2 a0
    let p22 := fun hu => cl176 p17 hu
    let p23 := of_not_ne (fun hu => cl54 hu p21 p22)
    let p24 := fun hu => cl294 p23 hu
    let p25 := fun hu => cl586 hu p24 p18 p19
    let p26 := of_not_ne (fun hu => cl150 p20 hu p25)
    let p27 := fun hu => cl172 a1 hu
    let p28 := of_not_ne (fun hu => cl585 p26 hu p19 p14 a0 p27 a2)
    let p29 := fun hu => cl347 hu p28
    let p30 := of_not_ne (fun hu => cl86 hu p0 p29)
    let p31 := fun hu => cl338 hu p28
    let p32 := of_not_ne (fun hu => cl580 hu p31 p26 p27)
    cl342 p30 p32
  have cl588 : col 36 = 2 → col 37 = 1 → col 0 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl169 a2 hu
    let p1 := fun hu => cl347 hu a0
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl338 hu a0
    let p4 := fun hu => cl172 a2 hu
    let p5 := of_not_ne (fun hu => cl580 hu p3 a1 p4)
    cl342 p2 p5
  have cl589 : col 8 ≠ 1 → col 0 = 1 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl587 hu a1 a2)
    let p1 := fun hu => cl172 a1 hu
    let p2 := fun hu => cl538 hu p1
    let p3 := of_not_ne (fun hu => cl579 p0 a0 hu p2 a2)
    let p4 := fun hu => cl163 a1 hu
    let p5 := of_not_ne (fun hu => cl575 p3 hu p4)
    let p6 := fun hu => cl250 hu p0
    let p7 := of_not_ne (fun hu => cl30 hu p6 a2)
    let p8 := fun hu => cl240 p7 hu
    let p9 := of_not_ne (fun hu => cl34 p8 a0 hu)
    cl215 p5 p9
  have cl590 : col 5 ≠ 2 → col 0 = 1 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl163 a1 hu
    let p1 := fun hu => cl575 hu a0 p0
    let p2 := fun hu => cl578 hu p1 a1 a2
    let p3 := of_not_ne (fun hu => cl22 p2 hu a0)
    let p4 := of_not_ne (fun hu => cl589 hu a1 a2)
    cl214 p3 p4
  have cl591 : col 38 = 0 → col 19 ≠ 2 → col 10 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl276 hu a0
    let p1 := fun hu => cl155 a0 hu
    let p2 := fun hu => cl535 hu p1 a3 a1
    cl42 p0 a2 p2
  have cl592 : col 0 = 1 → col 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl169 a0 hu
    let p1 := of_not_ne (fun hu => cl590 hu a0 a1)
    let p2 := fun hu => cl221 p1 hu
    let p3 := of_not_ne (fun hu => cl86 hu p0 p2)
    let p4 := fun hu => cl342 p3 hu
    let p5 := fun hu => cl172 a0 hu
    let p6 := fun hu => cl534 hu p4 p5
    let p7 := fun hu => cl345 p3 hu
    let p8 := of_not_ne (fun hu => cl589 hu a0 a1)
    let p9 := fun hu => cl256 p8 hu
    let p10 := of_not_ne (fun hu => cl146 p7 p9 hu)
    let p11 := fun hu => cl338 hu p10
    let p12 := fun hu => cl536 hu p6 p4 p11
    let p13 := fun hu => cl591 hu p11 p6 p4
    let p14 := fun hu => cl241 hu p8
    let p15 := of_not_ne (fun hu => cl30 hu p14 a1)
    let p16 := fun hu => cl243 p15 hu
    let p17 := fun hu => cl269 hu p10
    let p18 := of_not_ne (fun hu => cl38 p16 hu p17)
    let p19 := fun hu => cl187 hu p18
    let p20 := fun hu => cl531 hu p13 p19 p11
    let p21 := of_not_ne (fun hu => cl150 hu p12 p20)
    let p22 := fun hu => cl321 hu p21
    let p23 := fun hu => cl394 hu
    let p24 := of_not_ne (fun hu => cl548 p21 hu p6)
    let p25 := fun hu => cl205 p24 hu
    let p26 := of_not_ne (fun hu => cl46 p23 p25 hu)
    let p27 := fun hu => cl284 p26 hu
    let p28 := of_not_ne (fun hu => cl70 p22 hu p27)
    let p29 := fun hu => cl319 p28 hu
    let p30 := fun hu => cl381 hu p21
    let p31 := fun hu => cl246 p15 hu
    let p32 := fun hu => cl291 hu p21
    let p33 := fun hu => cl259 p18 hu
    let p34 := of_not_ne (fun hu => cl50 p32 p33 hu)
    let p35 := fun hu => cl290 p34 hu
    let p36 := of_not_ne (fun hu => cl54 p31 hu p35)
    let p37 := fun hu => cl295 p36 hu
    let p38 := of_not_ne (fun hu => cl134 p30 p37 hu)
    let p39 := fun hu => cl368 hu p38
    let p40 := of_not_ne (fun hu => cl102 hu p29 p39)
    let p41 := fun hu => cl177 hu p40
    let p42 := of_not_ne (fun hu => cl587 hu a0 a1)
    let p43 := fun hu => cl184 hu p42
    let p44 := of_not_ne (fun hu => cl6 p41 p43 hu)
    let p45 := fun hu => cl163 a0 hu
    let p46 := fun hu => cl197 hu p1
    let p47 := of_not_ne (fun hu => cl14 hu p45 p46)
    let p48 := fun hu => cl201 p47 hu
    let p49 := of_not_ne (fun hu => cl576 p27 p22 p39 hu)
    let p50 := fun hu => cl331 p49 hu
    let p51 := of_not_ne (fun hu => cl114 p48 p50 hu)
    cl182 p44 p51
  have cl593 : col 14 = 0 → col 38 ≠ 0 → col 37 ≠ 1 → col 10 ≠ 1 → col 36 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl303 a0 hu
    let p1 := fun hu => cl257 hu a4
    let p2 := fun hu => cl544 a4 p1 hu a5
    let p3 := of_not_ne (fun hu => cl138 p0 hu p2)
    let p4 := fun hu => cl250 hu p3
    let p5 := of_not_ne (fun hu => cl30 hu p4 a5)
    let p6 := fun hu => cl243 p5 hu
    let p7 := fun hu => cl269 hu a4
    let p8 := of_not_ne (fun hu => cl38 p6 hu p7)
    let p9 := fun hu => cl187 hu p8
    let p10 := fun hu => cl338 hu a4
    let p11 := fun hu => cl531 hu a1 p9 p10
    let p12 := of_not_ne (fun hu => cl150 hu a2 p11)
    let p13 := fun hu => cl321 hu p12
    let p14 := fun hu => cl394 hu
    let p15 := of_not_ne (fun hu => cl548 p12 hu a3)
    let p16 := fun hu => cl205 p15 hu
    let p17 := of_not_ne (fun hu => cl46 p14 p16 hu)
    let p18 := fun hu => cl284 p17 hu
    let p19 := of_not_ne (fun hu => cl70 p13 hu p18)
    let p20 := fun hu => cl319 p19 hu
    let p21 := fun hu => cl381 hu p12
    let p22 := fun hu => cl246 p5 hu
    let p23 := fun hu => cl291 hu p12
    let p24 := fun hu => cl259 p8 hu
    let p25 := of_not_ne (fun hu => cl50 p23 p24 hu)
    let p26 := fun hu => cl290 p25 hu
    let p27 := of_not_ne (fun hu => cl54 p22 hu p26)
    let p28 := fun hu => cl295 p27 hu
    let p29 := of_not_ne (fun hu => cl134 p21 p28 hu)
    let p30 := fun hu => cl368 hu p29
    let p31 := of_not_ne (fun hu => cl102 hu p20 p30)
    let p32 := fun hu => cl177 hu p31
    let p33 := fun hu => cl184 hu p3
    let p34 := of_not_ne (fun hu => cl6 p32 p33 hu)
    let p35 := fun hu => cl297 a0 hu
    let p36 := of_not_ne (fun hu => cl576 p18 p13 p30 hu)
    let p37 := fun hu => cl331 p36 hu
    let p38 := of_not_ne (fun hu => cl114 p35 p37 hu)
    cl182 p34 p38
  have cl594 : col 0 = 0 → col 27 ≠ 0 → col 21 ≠ 2 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl168 a0 hu
    let p1 := of_not_ne (fun hu => cl86 p0 hu a2)
    let p2 := fun hu => cl343 p1 hu
    let p3 := fun hu => cl171 a0 hu
    let p4 := of_not_ne (fun hu => cl142 p3 a3 hu)
    let p5 := fun hu => cl374 hu p4
    cl110 a1 p2 p5
  have cl595 : col 27 ≠ 0 → col 36 = 2 → col 35 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl338 hu a1
    let p1 := fun hu => cl534 hu a0 a2
    let p2 := fun hu => cl591 hu p0 p1 a0
    let p3 := fun hu => cl536 hu p1 a0 p0
    let p4 := fun hu => cl593 hu p2 p3 p1 a1 a3
    let p5 := fun hu => cl347 hu a1
    let p6 := fun hu => cl594 hu a0 p5 a2
    let p7 := fun hu => cl592 hu a3
    let p8 := of_not_ne (fun hu => cl2 p6 p7 hu)
    let p9 := fun hu => cl167 p8 hu
    let p10 := of_not_ne (fun hu => cl58 p4 hu p9)
    let p11 := of_not_ne (fun hu => cl539 a2 p6 hu p9)
    cl301 p10 p11
  have cl596 : col 18 = 1 → col 28 ≠ 2 → col 1 ≠ 1 → col 13 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl331 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a1)
    let p2 := fun hu => cl180 hu p1
    let p3 := of_not_ne (fun hu => cl6 p2 a2 hu)
    let p4 := fun hu => cl176 p3 hu
    let p5 := of_not_ne (fun hu => cl54 a3 hu p4)
    let p6 := fun hu => cl77 a0 hu
    let p7 := of_not_ne (fun hu => cl409 p1 p6 a2 hu)
    let p8 := fun hu => cl366 p7 hu
    let p9 := of_not_ne (fun hu => cl134 p8 hu a4)
    cl295 p5 p9
  have cl597 : col 37 = 2 → col 14 ≠ 0 → col 3 ≠ 0 → col 5 ≠ 1 → col 38 ≠ 1 → col 19 ≠ 2 → col 9 ≠ 2 → col 8 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl540 a0 a4 hu a5)
    let p1 := fun hu => cl186 p0 hu
    let p2 := of_not_ne (fun hu => cl38 p1 hu a6)
    let p3 := fun hu => cl244 hu p2
    let p4 := of_not_ne (fun hu => cl30 hu p3 a8)
    let p5 := fun hu => cl249 p4 hu
    let p6 := fun hu => cl574 hu a8
    let p7 := of_not_ne (fun hu => cl138 p5 hu p6)
    let p8 := fun hu => cl304 hu p7
    let p9 := of_not_ne (fun hu => cl58 a1 p8 hu)
    let p10 := fun hu => cl299 p9 hu
    let p11 := fun hu => cl184 hu p7
    let p12 := fun hu => cl246 p4 hu
    let p13 := fun hu => cl383 hu a0
    let p14 := fun hu => cl596 hu p10 p11 p12 p13
    let p15 := fun hu => cl453 hu p14 p10 p11
    let p16 := of_not_ne (fun hu => cl14 a2 p15 hu)
    let p17 := fun hu => cl197 p16 hu
    let p18 := of_not_ne (fun hu => cl22 hu a3 p17)
    let p19 := fun hu => cl575 hu p17 p15
    let p20 := fun hu => cl397 hu
    let p21 := fun hu => cl592 hu a8
    let p22 := fun hu => cl511 p7 a7 p13 p4 p21 hu
    let p23 := of_not_ne (fun hu => cl94 p20 p22 hu)
    let p24 := fun hu => cl311 hu p23
    let p25 := of_not_ne (fun hu => cl62 hu p19 p24)
    cl216 p18 p25
  have cl598 : col 3 ≠ 1 → col 15 ≠ 2 → col 3 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl14 a2 a0 hu)
    let p1 := fun hu => cl197 p0 hu
    let p2 := of_not_ne (fun hu => cl22 hu a3 p1)
    let p3 := fun hu => cl575 hu p1 a0
    let p4 := of_not_ne (fun hu => cl62 hu p3 a1)
    cl216 p2 p4
  have cl599 : col 28 ≠ 2 → col 3 = 1 → col 33 ≠ 1 → col 17 ≠ 1 → col 12 ≠ 1 → col 9 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl478 a1 a0 hu)
    let p1 := of_not_ne (fun hu => cl419 p0 hu a3)
    let p2 := of_not_ne (fun hu => cl451 p1 a0 a1 hu a2)
    let p3 := fun hu => cl56 hu p2
    let p4 := fun hu => cl406 hu p3 a5 a4
    let p5 := of_not_ne (fun hu => cl30 hu p4 a6)
    let p6 := fun hu => cl249 p5 hu
    let p7 := fun hu => cl202 a1 hu
    let p8 := of_not_ne (fun hu => cl114 hu p7 a0)
    let p9 := fun hu => cl77 p0 hu
    let p10 := fun hu => cl104 hu p1
    let p11 := of_not_ne (fun hu => cl409 p8 p9 hu p10)
    let p12 := fun hu => cl184 p11 hu
    let p13 := fun hu => cl574 hu a6
    cl138 p6 p12 p13
  have cl600 : col 37 = 1 → col 14 ≠ 0 → col 3 ≠ 0 → col 5 ≠ 1 → col 36 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl397 hu
    let p1 := fun hu => cl588 a4 a0 hu
    let p2 := fun hu => cl422 p1 a4 a0 hu
    let p3 := of_not_ne (fun hu => cl94 p0 p2 hu)
    let p4 := fun hu => cl311 hu p3
    let p5 := of_not_ne (fun hu => cl598 hu p4 a2 a3)
    let p6 := fun hu => cl382 hu a0
    let p7 := fun hu => cl322 hu a0
    let p8 := fun hu => cl292 hu a0
    let p9 := fun hu => cl269 hu a4
    let p10 := of_not_ne (fun hu => cl599 hu p5 p6 p7 p8 p9 a5)
    let p11 := fun hu => cl182 hu p10
    let p12 := fun hu => cl116 hu p10
    let p13 := fun hu => cl441 hu p11 p12 a0
    let p14 := fun hu => cl406 hu p13 p9 p8
    let p15 := of_not_ne (fun hu => cl30 hu p14 a5)
    let p16 := fun hu => cl299 hu p10
    let p17 := of_not_ne (fun hu => cl58 a1 hu p16)
    let p18 := fun hu => cl304 p17 hu
    let p19 := fun hu => cl257 hu a4
    let p20 := fun hu => cl544 a4 p19 hu a5
    let p21 := of_not_ne (fun hu => cl138 hu p18 p20)
    cl249 p15 p21
  have cl601 : col 28 = 2 → col 25 ≠ 2 → col 18 ≠ 1 → col 14 ≠ 0 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl427 a0 hu a2 a1)
    let p1 := fun hu => cl183 p0 hu
    let p2 := fun hu => cl299 hu a0
    let p3 := of_not_ne (fun hu => cl58 a3 hu p2)
    let p4 := fun hu => cl304 p3 hu
    cl138 p1 p4 a4
  have cl602 : col 36 = 2 → col 35 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl397 hu
    let p1 := fun hu => cl592 hu a2
    let p2 := of_not_ne (fun hu => cl595 hu a0 a1 a2)
    let p3 := fun hu => cl372 p2 hu
    let p4 := of_not_ne (fun hu => cl142 p3 a1 hu)
    let p5 := fun hu => cl173 hu p4
    let p6 := of_not_ne (fun hu => cl2 hu p1 p5)
    let p7 := fun hu => cl162 p6 hu
    let p8 := fun hu => cl165 p6 hu
    let p9 := fun hu => cl342 hu p2
    let p10 := fun hu => cl347 hu a0
    let p11 := of_not_ne (fun hu => cl86 p9 hu p10)
    let p12 := fun hu => cl220 hu p11
    let p13 := fun hu => cl600 hu p8 p7 p12 a0 a2
    let p14 := fun hu => cl333 hu p2
    let p15 := fun hu => cl338 hu a0
    let p16 := of_not_ne (fun hu => cl78 p14 hu p15)
    let p17 := fun hu => cl340 p16 hu
    let p18 := fun hu => cl269 hu a0
    let p19 := fun hu => cl257 hu a0
    let p20 := fun hu => cl597 hu p8 p7 p12 p17 p15 p18 p19 a2
    let p21 := of_not_ne (fun hu => cl150 hu p13 p20)
    let p22 := fun hu => cl321 hu p21
    let p23 := fun hu => cl394 hu
    let p24 := fun hu => cl210 hu p21
    let p25 := fun hu => cl396 hu
    let p26 := fun hu => cl369 hu p21
    let p27 := fun hu => cl273 hu p2
    let p28 := fun hu => cl387 p21 hu
    let p29 := of_not_ne (fun hu => cl154 p28 p17 hu)
    let p30 := fun hu => cl278 hu p29
    let p31 := of_not_ne (fun hu => cl42 p27 hu p30)
    let p32 := fun hu => cl271 p31 hu
    let p33 := of_not_ne (fun hu => cl106 p26 p32 hu)
    let p34 := fun hu => cl350 hu p33
    let p35 := of_not_ne (fun hu => cl90 p25 hu p34)
    let p36 := fun hu => cl208 hu p35
    let p37 := of_not_ne (fun hu => cl18 p24 p36 hu)
    let p38 := fun hu => cl206 p37 hu
    let p39 := of_not_ne (fun hu => cl46 p23 hu p38)
    let p40 := fun hu => cl283 p39 hu
    let p41 := of_not_ne (fun hu => cl70 p22 p40 hu)
    let p42 := fun hu => cl320 p41 hu
    let p43 := fun hu => cl286 p39 hu
    let p44 := fun hu => cl544 a0 p19 hu a2
    let p45 := fun hu => cl601 hu p42 p43 p8 p44
    let p46 := fun hu => cl478 hu p45 p43
    let p47 := of_not_ne (fun hu => cl14 p7 p46 hu)
    let p48 := fun hu => cl418 p47 p44 p1 a0 hu
    let p49 := of_not_ne (fun hu => cl598 p46 hu p7 p12)
    let p50 := fun hu => cl311 p49 hu
    cl94 p0 p48 p50
  have cl603 : col 34 ≠ 1 → col 37 ≠ 2 → col 25 ≠ 2 → col 18 ≠ 1 → col 21 ≠ 0 → col 28 ≠ 2 → col 35 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl602 hu a6 a7
    let p1 := fun hu => cl585 hu p0 a3 a5 a0 a6 a7
    let p2 := of_not_ne (fun hu => cl150 hu p1 a1)
    let p3 := fun hu => cl574 hu a7
    let p4 := of_not_ne (fun hu => cl138 hu a0 p3)
    let p5 := fun hu => cl249 hu p4
    let p6 := of_not_ne (fun hu => cl30 p5 hu a7)
    let p7 := fun hu => cl244 p6 hu
    cl577 p2 p7 a2 a3 p0 a4
  have cl604 : col 34 = 1 → col 3 ≠ 1 → col 3 ≠ 0 → col 30 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl14 a2 a1 hu)
    let p1 := fun hu => cl197 p0 hu
    let p2 := fun hu => cl575 hu p1 a1
    let p3 := of_not_ne (fun hu => cl579 a0 hu p2 a3 a4)
    let p4 := fun hu => cl214 hu p3
    let p5 := of_not_ne (fun hu => cl598 a1 hu a2 p4)
    let p6 := fun hu => cl397 hu
    let p7 := fun hu => cl304 hu a0
    let p8 := fun hu => cl364 hu a0
    let p9 := fun hu => cl592 hu a4
    let p10 := fun hu => cl408 p0 p7 p8 p4 p9 hu
    let p11 := of_not_ne (fun hu => cl94 p6 p10 hu)
    cl311 p5 p11
  have cl605 : col 18 ≠ 1 → col 0 = 0 → col 28 ≠ 2 → col 35 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl478 hu a2 a0
    let p1 := fun hu => cl162 a1 hu
    let p2 := fun hu => cl538 hu a3
    let p3 := fun hu => cl604 hu p0 p1 p2 a4
    let p4 := fun hu => cl574 hu a4
    let p5 := of_not_ne (fun hu => cl138 hu p3 p4)
    let p6 := fun hu => cl249 hu p5
    let p7 := of_not_ne (fun hu => cl30 p6 hu a4)
    let p8 := fun hu => cl244 p7 hu
    let p9 := fun hu => cl183 hu p5
    let p10 := of_not_ne (fun hu => cl14 p1 p0 hu)
    let p11 := fun hu => cl496 hu p9 p10
    let p12 := fun hu => cl168 a1 hu
    let p13 := of_not_ne (fun hu => cl603 p3 hu p11 a0 p12 a2 a3 a4)
    let p14 := fun hu => cl152 hu p13
    let p15 := fun hu => cl194 hu p13
    cl499 p5 p8 p14 p15 p10
  have cl606 : col 5 = 2 → col 8 ≠ 1 → col 21 ≠ 0 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl215 a0 hu
    let p1 := of_not_ne (fun hu => cl34 hu a1 p0)
    let p2 := fun hu => cl255 p1 hu
    let p3 := fun hu => cl221 a0 hu
    let p4 := of_not_ne (fun hu => cl86 a2 hu p3)
    let p5 := fun hu => cl346 p4 hu
    cl146 p2 p5 a3
  have cl607 : col 34 = 0 → col 5 ≠ 1 → col 3 ≠ 2 → col 21 ≠ 0 → col 36 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl363 hu a0
    let p1 := fun hu => cl249 hu a0
    let p2 := of_not_ne (fun hu => cl30 p1 hu a5)
    let p3 := fun hu => cl241 p2 hu
    let p4 := fun hu => cl606 hu p3 a3 a4
    let p5 := fun hu => cl592 hu a5
    let p6 := of_not_ne (fun hu => cl510 p4 a3 a2 p5 hu)
    let p7 := fun hu => cl313 p6 hu
    let p8 := of_not_ne (fun hu => cl22 hu a1 p4)
    let p9 := fun hu => cl213 p8 hu
    let p10 := of_not_ne (fun hu => cl34 p9 p3 hu)
    let p11 := fun hu => cl254 p10 hu
    cl98 p0 p7 p11
  have cl608 : col 37 = 0 → col 12 ≠ 1 → col 9 ≠ 0 → col 4 ≠ 2 → col 27 ≠ 2 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl291 hu a0
    let p1 := of_not_ne (fun hu => cl50 p0 a1 hu)
    let p2 := fun hu => cl260 hu p1
    let p3 := fun hu => cl192 hu a0
    let p4 := of_not_ne (fun hu => cl507 a2 p2 a5 hu p3)
    let p5 := fun hu => cl334 p4 hu
    let p6 := of_not_ne (fun hu => cl110 hu p5 a4)
    let p7 := fun hu => cl273 hu p6
    let p8 := fun hu => cl369 hu a0
    let p9 := fun hu => cl396 hu
    let p10 := fun hu => cl210 hu a0
    let p11 := of_not_ne (fun hu => cl18 p10 hu a3)
    let p12 := fun hu => cl208 p11 hu
    let p13 := of_not_ne (fun hu => cl90 p9 p12 hu)
    let p14 := fun hu => cl350 p13 hu
    let p15 := of_not_ne (fun hu => cl106 p8 hu p14)
    let p16 := fun hu => cl271 hu p15
    let p17 := fun hu => cl387 a0 hu
    let p18 := fun hu => cl340 p4 hu
    let p19 := of_not_ne (fun hu => cl154 p17 p18 hu)
    let p20 := fun hu => cl278 hu p19
    cl42 p7 p16 p20
  have cl609 : col 0 = 0 → col 28 ≠ 2 → col 35 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl162 a0 hu
    let p1 := fun hu => cl395 hu
    let p2 := of_not_ne (fun hu => cl605 hu a0 a1 a2 a3)
    let p3 := fun hu => cl325 p2 hu
    let p4 := of_not_ne (fun hu => cl82 p1 p3 hu)
    let p5 := fun hu => cl200 hu p4
    let p6 := of_not_ne (fun hu => cl14 p0 hu p5)
    let p7 := fun hu => cl196 p6 hu
    let p8 := fun hu => cl168 a0 hu
    let p9 := fun hu => cl602 hu a2 a3
    let p10 := fun hu => cl607 hu p7 p5 p8 p9 a3
    let p11 := fun hu => cl574 hu a3
    let p12 := of_not_ne (fun hu => cl138 p10 hu p11)
    let p13 := fun hu => cl250 hu p12
    let p14 := of_not_ne (fun hu => cl30 hu p13 a3)
    let p15 := fun hu => cl246 p14 hu
    let p16 := fun hu => cl331 p2 hu
    let p17 := of_not_ne (fun hu => cl114 hu p16 a1)
    let p18 := fun hu => cl180 hu p17
    let p19 := fun hu => cl184 hu p12
    let p20 := of_not_ne (fun hu => cl6 p18 p19 hu)
    let p21 := fun hu => cl176 p20 hu
    let p22 := of_not_ne (fun hu => cl54 p15 hu p21)
    let p23 := fun hu => cl289 hu p22
    let p24 := fun hu => cl243 p14 hu
    let p25 := fun hu => cl394 hu
    let p26 := fun hu => cl286 hu p2
    let p27 := of_not_ne (fun hu => cl46 p25 p26 hu)
    let p28 := fun hu => cl206 hu p27
    let p29 := fun hu => cl171 a0 hu
    let p30 := of_not_ne (fun hu => cl142 p29 a2 hu)
    let p31 := fun hu => cl374 hu p30
    let p32 := fun hu => cl608 hu p23 p24 p28 p31 p9
    let p33 := fun hu => cl77 p2 hu
    let p34 := of_not_ne (fun hu => cl409 p17 p33 p19 hu)
    let p35 := fun hu => cl104 p34 hu
    let p36 := of_not_ne (fun hu => cl419 p2 p35 hu)
    let p37 := fun hu => cl322 p36 hu
    let p38 := of_not_ne (fun hu => cl596 p2 a1 p19 p15 hu)
    let p39 := fun hu => cl383 p38 hu
    cl150 p32 p37 p39
  have cl610 : col 8 ≠ 1 → col 3 ≠ 1 → col 34 = 1 → col 30 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl579 a2 a0 hu a3 a4)
    let p1 := of_not_ne (fun hu => cl575 p0 hu a1)
    let p2 := fun hu => cl250 hu a2
    let p3 := of_not_ne (fun hu => cl30 hu p2 a4)
    let p4 := fun hu => cl240 p3 hu
    let p5 := of_not_ne (fun hu => cl34 p4 a0 hu)
    cl215 p1 p5
  have cl611 : col 37 = 0 → col 19 = 1 → col 13 ≠ 0 → col 18 ≠ 1 → col 10 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl381 hu a0
    let p1 := fun hu => cl291 hu a0
    let p2 := fun hu => cl192 hu a0
    let p3 := of_not_ne (fun hu => cl480 a1 hu a5 p2)
    let p4 := fun hu => cl259 p3 hu
    let p5 := of_not_ne (fun hu => cl50 p1 p4 hu)
    let p6 := fun hu => cl290 p5 hu
    let p7 := of_not_ne (fun hu => cl54 a2 hu p6)
    let p8 := fun hu => cl295 p7 hu
    let p9 := fun hu => cl394 hu
    let p10 := of_not_ne (fun hu => cl548 a0 hu a4)
    let p11 := fun hu => cl205 p10 hu
    let p12 := of_not_ne (fun hu => cl46 p9 p11 hu)
    let p13 := fun hu => cl284 p12 hu
    let p14 := fun hu => cl321 hu a0
    let p15 := of_not_ne (fun hu => cl576 p13 p14 hu a3)
    let p16 := fun hu => cl368 p15 hu
    cl134 p0 p8 p16
  have cl612 : col 28 ≠ 2 → col 35 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl609 hu a0 a1 a2
    let p1 := fun hu => cl592 hu a2
    let p2 := of_not_ne (fun hu => cl2 p0 p1 hu)
    let p3 := fun hu => cl167 p2 hu
    let p4 := of_not_ne (fun hu => cl539 a1 p0 hu p3)
    let p5 := fun hu => cl301 hu p4
    let p6 := of_not_ne (fun hu => cl58 hu p5 p3)
    let p7 := fun hu => cl297 p6 hu
    let p8 := of_not_ne (fun hu => cl114 p7 hu a0)
    let p9 := fun hu => cl202 hu p8
    let p10 := fun hu => cl303 p6 hu
    let p11 := fun hu => cl574 hu a2
    let p12 := of_not_ne (fun hu => cl138 p10 hu p11)
    let p13 := fun hu => cl538 hu a1
    let p14 := of_not_ne (fun hu => cl610 hu p9 p12 p13 a2)
    let p15 := fun hu => cl256 p14 hu
    let p16 := fun hu => cl602 hu a1 a2
    let p17 := of_not_ne (fun hu => cl146 hu p15 p16)
    let p18 := fun hu => cl336 hu p17
    let p19 := of_not_ne (fun hu => cl560 p4 p1 hu p3)
    let p20 := fun hu => cl372 hu p19
    let p21 := fun hu => cl345 hu p17
    let p22 := fun hu => cl170 p2 hu
    let p23 := of_not_ne (fun hu => cl86 p21 hu p22)
    let p24 := fun hu => cl343 p23 hu
    let p25 := of_not_ne (fun hu => cl110 p20 p24 hu)
    let p26 := fun hu => cl335 hu p25
    let p27 := of_not_ne (fun hu => cl78 p18 hu p26)
    let p28 := fun hu => cl250 hu p12
    let p29 := of_not_ne (fun hu => cl30 hu p28 a2)
    let p30 := fun hu => cl246 p29 hu
    let p31 := fun hu => cl331 hu p8
    let p32 := fun hu => cl534 hu p20 a1
    let p33 := fun hu => cl611 hu p27 p30 p31 p32 p16
    let p34 := fun hu => cl536 hu p32 p20 p26
    let p35 := fun hu => cl591 hu p26 p32 p20
    let p36 := fun hu => cl275 hu p25
    let p37 := fun hu => cl489 hu p26 p16 p24 p21 p36
    let p38 := of_not_ne (fun hu => cl154 p35 p37 hu)
    let p39 := fun hu => cl389 hu p38
    cl150 p33 p34 p39
  have cl613 : col 21 = 0 → col 7 = 0 → col 35 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl219 hu a0
    let p1 := fun hu => cl345 a0 hu
    let p2 := fun hu => cl602 hu a2 a3
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl256 hu p3
    let p5 := fun hu => cl249 a1 hu
    let p6 := fun hu => cl574 hu a3
    let p7 := of_not_ne (fun hu => cl138 p5 hu p6)
    let p8 := fun hu => cl538 hu a2
    let p9 := of_not_ne (fun hu => cl610 p4 hu p7 p8 a3)
    let p10 := fun hu => cl196 p9 hu
    let p11 := fun hu => cl240 a1 hu
    let p12 := of_not_ne (fun hu => cl34 p11 p4 hu)
    let p13 := fun hu => cl215 hu p12
    cl22 p0 p10 p13
  have cl614 : col 37 = 0 → col 19 = 1 → col 10 ≠ 1 → col 25 ≠ 0 → col 13 ≠ 0 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl291 hu a0
    let p1 := fun hu => cl192 hu a0
    let p2 := of_not_ne (fun hu => cl480 a1 hu a5 p1)
    let p3 := fun hu => cl259 p2 hu
    let p4 := of_not_ne (fun hu => cl50 p0 p3 hu)
    let p5 := fun hu => cl290 p4 hu
    let p6 := of_not_ne (fun hu => cl54 a4 hu p5)
    let p7 := fun hu => cl381 hu a0
    let p8 := of_not_ne (fun hu => cl611 a0 a1 a4 hu a2 a5)
    let p9 := fun hu => cl328 p8 hu
    let p10 := of_not_ne (fun hu => cl102 a3 p9 hu)
    let p11 := fun hu => cl368 p10 hu
    let p12 := of_not_ne (fun hu => cl134 p7 hu p11)
    cl295 p6 p12
  have cl615 : col 7 = 0 → col 35 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl613 hu a0 a1 a2
    let p1 := fun hu => cl249 a0 hu
    let p2 := fun hu => cl574 hu a2
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl304 hu p3
    let p5 := of_not_ne (fun hu => cl612 hu a1 a2)
    let p6 := fun hu => cl299 hu p5
    let p7 := of_not_ne (fun hu => cl58 hu p4 p6)
    let p8 := fun hu => cl165 hu p7
    let p9 := fun hu => cl592 hu a2
    let p10 := of_not_ne (fun hu => cl2 p8 p9 hu)
    let p11 := fun hu => cl170 p10 hu
    let p12 := of_not_ne (fun hu => cl86 p0 hu p11)
    let p13 := fun hu => cl343 p12 hu
    let p14 := fun hu => cl602 hu a1 a2
    let p15 := fun hu => cl567 hu p13 p0 p14
    let p16 := of_not_ne (fun hu => cl539 a1 p8 hu p6)
    let p17 := of_not_ne (fun hu => cl560 p16 p9 hu p6)
    let p18 := fun hu => cl372 hu p17
    let p19 := of_not_ne (fun hu => cl110 p18 p13 hu)
    let p20 := fun hu => cl335 hu p19
    let p21 := of_not_ne (fun hu => cl78 p15 hu p20)
    let p22 := fun hu => cl534 hu p18 a1
    let p23 := fun hu => cl184 hu p3
    let p24 := fun hu => cl182 hu p5
    let p25 := of_not_ne (fun hu => cl6 hu p23 p24)
    let p26 := fun hu => cl177 p25 hu
    let p27 := fun hu => cl246 a0 hu
    let p28 := fun hu => cl614 hu p21 p22 p26 p27 p14
    let p29 := fun hu => cl536 hu p22 p18 p20
    let p30 := fun hu => cl591 hu p20 p22 p18
    let p31 := fun hu => cl275 hu p19
    let p32 := fun hu => cl489 hu p20 p14 p13 p0 p31
    let p33 := of_not_ne (fun hu => cl154 p30 p32 hu)
    let p34 := fun hu => cl389 hu p33
    cl150 p28 p29 p34
  have cl616 : col 35 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl615 hu a0 a1
    let p1 := of_not_ne (fun hu => cl30 p0 hu a1)
    let p2 := fun hu => cl250 p1 hu
    let p3 := fun hu => cl574 hu a1
    let p4 := of_not_ne (fun hu => cl138 hu p2 p3)
    let p5 := fun hu => cl303 hu p4
    let p6 := of_not_ne (fun hu => cl612 hu a0 a1)
    let p7 := fun hu => cl299 hu p6
    let p8 := of_not_ne (fun hu => cl58 p5 hu p7)
    let p9 := fun hu => cl301 p8 hu
    let p10 := of_not_ne (fun hu => cl539 a0 hu p9 p7)
    let p11 := fun hu => cl162 p10 hu
    let p12 := fun hu => cl203 hu p6
    let p13 := of_not_ne (fun hu => cl14 p11 hu p12)
    let p14 := fun hu => cl168 p10 hu
    let p15 := fun hu => cl602 hu a0 a1
    let p16 := of_not_ne (fun hu => cl607 p4 hu p12 p14 p15 a1)
    cl196 p13 p16
  have cl617 : col 2 = 2 → col 19 ≠ 0 → col 9 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl12 hu a0
    let p1 := fun hu => cl480 hu a2 a3 p0
    let p2 := fun hu => cl191 a0 hu
    cl78 a1 p1 p2
  have cl618 : col 3 = 2 → col 2 ≠ 2 → col 21 ≠ 0 → col 34 = 0 → col 9 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl499 a3 a4 hu a1 a0)
    let p1 := fun hu => cl183 hu a3
    let p2 := fun hu => cl496 hu p1 a0
    let p3 := of_not_ne (fun hu => cl577 p0 a4 p2 hu a5 a2)
    let p4 := fun hu => cl395 hu
    let p5 := fun hu => cl200 a0 hu
    let p6 := of_not_ne (fun hu => cl82 p4 hu p5)
    cl325 p3 p6
  have cl619 : col 21 ≠ 0 → col 7 = 1 → col 36 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl241 a1 hu
    let p1 := fun hu => cl606 hu p0 a0 a2
    let p2 := of_not_ne (fun hu => cl616 hu a3)
    let p3 := fun hu => cl373 hu p2
    let p4 := fun hu => cl567 hu p3 a0 a2
    let p5 := fun hu => cl244 a1 hu
    let p6 := fun hu => cl617 hu p4 p5 a2
    let p7 := fun hu => cl250 a1 hu
    let p8 := fun hu => cl574 hu a3
    let p9 := of_not_ne (fun hu => cl138 hu p7 p8)
    let p10 := fun hu => cl618 hu p6 a0 p9 p5 a2
    let p11 := fun hu => cl592 hu a3
    let p12 := of_not_ne (fun hu => cl510 p1 a0 p10 p11 hu)
    let p13 := of_not_ne (fun hu => cl575 p12 p1 hu)
    let p14 := of_not_ne (fun hu => cl607 p9 hu p10 a0 a2 a3)
    cl196 p13 p14
  have cl620 : col 37 = 0 → col 26 ≠ 1 → col 3 ≠ 2 → col 14 ≠ 0 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl321 hu a0
    let p1 := fun hu => cl394 hu
    let p2 := fun hu => cl210 hu a0
    let p3 := fun hu => cl396 hu
    let p4 := fun hu => cl369 hu a0
    let p5 := of_not_ne (fun hu => cl106 p4 a1 hu)
    let p6 := fun hu => cl350 hu p5
    let p7 := of_not_ne (fun hu => cl90 p3 hu p6)
    let p8 := fun hu => cl208 hu p7
    let p9 := of_not_ne (fun hu => cl18 p2 p8 hu)
    let p10 := fun hu => cl206 p9 hu
    let p11 := of_not_ne (fun hu => cl46 p1 hu p10)
    let p12 := fun hu => cl283 p11 hu
    let p13 := of_not_ne (fun hu => cl70 p0 p12 hu)
    let p14 := fun hu => cl320 p13 hu
    let p15 := fun hu => cl286 p11 hu
    let p16 := fun hu => cl574 hu a4
    let p17 := fun hu => cl601 hu p14 p15 a3 p16
    let p18 := fun hu => cl592 hu a4
    let p19 := fun hu => cl416 hu p17 a3 p18
    let p20 := fun hu => cl478 hu p17 p15
    cl14 p19 p20 a2
  have cl621 : col 7 = 1 → col 36 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl619 hu a0 a1 a2)
    let p1 := fun hu => cl87 p0 hu
    let p2 := of_not_ne (fun hu => cl616 hu a2)
    let p3 := fun hu => cl385 p2 hu
    let p4 := fun hu => cl529 hu
    let p5 := of_not_ne (fun hu => cl158 hu p3 p4)
    let p6 := fun hu => cl279 hu p5
    let p7 := fun hu => cl342 p0 hu
    let p8 := fun hu => cl373 hu p2
    let p9 := of_not_ne (fun hu => cl110 p7 p8 hu)
    let p10 := fun hu => cl275 hu p9
    let p11 := of_not_ne (fun hu => cl42 p6 hu p10)
    let p12 := fun hu => cl271 p11 hu
    let p13 := fun hu => cl168 hu p0
    let p14 := fun hu => cl592 hu a2
    let p15 := of_not_ne (fun hu => cl2 p13 p14 hu)
    let p16 := fun hu => cl164 p15 hu
    let p17 := fun hu => cl250 a0 hu
    let p18 := fun hu => cl574 hu a2
    let p19 := of_not_ne (fun hu => cl138 hu p17 p18)
    let p20 := fun hu => cl303 hu p19
    let p21 := fun hu => cl620 hu p12 p16 p20 a2
    let p22 := fun hu => cl277 p11 hu
    let p23 := of_not_ne (fun hu => cl516 p0 a1 hu p8)
    let p24 := fun hu => cl189 hu p23
    let p25 := fun hu => cl80 p23 hu
    let p26 := fun hu => cl540 hu p22 p24 p25
    let p27 := of_not_ne (fun hu => cl150 p21 hu p26)
    let p28 := fun hu => cl193 hu p27
    let p29 := of_not_ne (fun hu => cl460 p0 p1 hu a1 p28 p25)
    let p30 := fun hu => cl40 p29 hu
    let p31 := fun hu => cl292 hu p27
    let p32 := of_not_ne (fun hu => cl406 a0 hu p30 p31)
    let p33 := fun hu => cl56 p32 hu
    let p34 := fun hu => cl183 hu p19
    let p35 := fun hu => cl449 hu p33 p34 p20 p14 p27
    let p36 := fun hu => cl450 hu p33 p34 p27
    let p37 := fun hu => cl382 hu p27
    let p38 := fun hu => cl322 hu p27
    let p39 := fun hu => cl599 p36 hu p37 p38 p31 p30 a2
    cl14 p35 p39 p16
  have cl622 : col 14 ≠ 0 → col 37 ≠ 0 → col 7 = 0 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl249 a2 hu
    let p1 := fun hu => cl574 hu a3
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl304 hu p2
    let p4 := of_not_ne (fun hu => cl58 a0 p3 hu)
    let p5 := fun hu => cl299 p4 hu
    let p6 := fun hu => cl592 hu a3
    let p7 := fun hu => cl416 hu p5 a0 p6
    let p8 := fun hu => cl302 p4 hu
    let p9 := of_not_ne (fun hu => cl604 p2 hu p7 p8 a3)
    let p10 := fun hu => cl184 hu p2
    let p11 := of_not_ne (fun hu => cl453 p9 hu p5 p10)
    let p12 := of_not_ne (fun hu => cl415 p9 p5 p10 hu)
    let p13 := fun hu => cl104 p12 hu
    let p14 := of_not_ne (fun hu => cl419 p11 p13 hu)
    let p15 := fun hu => cl246 a2 hu
    let p16 := of_not_ne (fun hu => cl596 p11 p5 p10 p15 hu)
    let p17 := fun hu => cl383 p16 hu
    let p18 := of_not_ne (fun hu => cl150 a1 hu p17)
    cl322 p14 p18
  have cl623 : col 37 ≠ 0 → col 3 ≠ 2 → col 36 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl621 hu a2 a3
    let p1 := of_not_ne (fun hu => cl30 hu p0 a3)
    let p2 := of_not_ne (fun hu => cl622 hu a0 p1 a3)
    let p3 := fun hu => cl300 p2 hu
    let p4 := of_not_ne (fun hu => cl616 hu a3)
    let p5 := fun hu => cl379 hu p4
    let p6 := of_not_ne (fun hu => cl122 p3 p5 hu)
    let p7 := fun hu => cl362 hu p6
    let p8 := fun hu => cl249 p1 hu
    let p9 := fun hu => cl574 hu a3
    let p10 := of_not_ne (fun hu => cl138 p8 hu p9)
    let p11 := fun hu => cl364 hu p10
    let p12 := fun hu => cl563 hu p5 p7
    let p13 := of_not_ne (fun hu => cl413 p7 a1 p11 hu p12)
    let p14 := fun hu => cl215 hu p13
    let p15 := fun hu => cl592 hu a3
    let p16 := of_not_ne (fun hu => cl510 p14 hu a1 p15 p12)
    let p17 := fun hu => cl87 p16 hu
    let p18 := fun hu => cl243 p1 hu
    let p19 := fun hu => cl373 hu p4
    let p20 := of_not_ne (fun hu => cl516 p16 a2 hu p19)
    let p21 := fun hu => cl80 p20 hu
    let p22 := of_not_ne (fun hu => cl460 p16 p17 p18 a2 hu p21)
    let p23 := fun hu => cl193 p22 hu
    let p24 := of_not_ne (fun hu => cl150 a0 p23 hu)
    let p25 := fun hu => cl385 p4 hu
    let p26 := fun hu => cl523 a0 hu
    let p27 := of_not_ne (fun hu => cl158 hu p25 p26)
    let p28 := fun hu => cl279 hu p27
    let p29 := fun hu => cl333 p20 hu
    let p30 := of_not_ne (fun hu => cl110 p29 p19 hu)
    let p31 := fun hu => cl275 hu p30
    let p32 := of_not_ne (fun hu => cl42 p28 hu p31)
    let p33 := fun hu => cl277 p32 hu
    let p34 := fun hu => cl189 hu p20
    cl540 p24 p33 p34 p21
  have cl624 : col 21 = 0 → col 37 = 0 → col 1 ≠ 1 → col 13 ≠ 0 → col 9 ≠ 0 → col 36 ≠ 2 → col 35 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl210 hu a1
    let p2 := fun hu => cl396 hu
    let p3 := fun hu => cl369 hu a1
    let p4 := fun hu => cl385 a6 hu
    let p5 := fun hu => cl172 hu a6
    let p6 := fun hu => cl521 p5 hu
    let p7 := of_not_ne (fun hu => cl158 hu p4 p6)
    let p8 := fun hu => cl279 hu p7
    let p9 := fun hu => cl342 a0 hu
    let p10 := fun hu => cl373 hu a6
    let p11 := of_not_ne (fun hu => cl110 p9 p10 hu)
    let p12 := fun hu => cl275 hu p11
    let p13 := of_not_ne (fun hu => cl42 p8 hu p12)
    let p14 := fun hu => cl271 p13 hu
    let p15 := of_not_ne (fun hu => cl106 p3 p14 hu)
    let p16 := fun hu => cl350 hu p15
    let p17 := of_not_ne (fun hu => cl90 p2 hu p16)
    let p18 := fun hu => cl208 hu p17
    let p19 := of_not_ne (fun hu => cl18 p1 p18 hu)
    let p20 := fun hu => cl206 p19 hu
    let p21 := of_not_ne (fun hu => cl46 p0 hu p20)
    let p22 := fun hu => cl321 hu a1
    let p23 := fun hu => cl291 hu a1
    let p24 := fun hu => cl87 a0 hu
    let p25 := fun hu => cl442 hu p9 p24 a5
    let p26 := fun hu => cl192 hu a1
    let p27 := of_not_ne (fun hu => cl507 a4 hu a5 p25 p26)
    let p28 := fun hu => cl260 p27 hu
    let p29 := of_not_ne (fun hu => cl50 p23 hu p28)
    let p30 := fun hu => cl289 p29 hu
    let p31 := of_not_ne (fun hu => cl54 a3 p30 hu)
    let p32 := fun hu => cl176 hu p31
    let p33 := of_not_ne (fun hu => cl6 hu a2 p32)
    let p34 := fun hu => cl381 hu a1
    let p35 := of_not_ne (fun hu => cl485 p33 p30 hu p34)
    let p36 := fun hu => cl320 hu p35
    let p37 := of_not_ne (fun hu => cl70 p22 hu p36)
    cl283 p21 p37
  have cl625 : col 24 ≠ 2 → col 3 ≠ 2 → col 36 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl621 hu a2 a3
    let p1 := of_not_ne (fun hu => cl30 hu p0 a3)
    let p2 := fun hu => cl249 p1 hu
    let p3 := fun hu => cl574 hu a3
    let p4 := of_not_ne (fun hu => cl138 p2 hu p3)
    let p5 := fun hu => cl364 hu p4
    let p6 := of_not_ne (fun hu => cl616 hu a3)
    let p7 := fun hu => cl379 hu p6
    let p8 := fun hu => cl563 hu p7 a0
    let p9 := of_not_ne (fun hu => cl413 a0 a1 p5 hu p8)
    let p10 := fun hu => cl215 hu p9
    let p11 := of_not_ne (fun hu => cl623 hu a1 a2 a3)
    let p12 := fun hu => cl184 hu p4
    let p13 := fun hu => cl246 p1 hu
    let p14 := fun hu => cl243 p1 hu
    let p15 := fun hu => cl624 hu p11 p12 p13 p14 a2 p6
    let p16 := fun hu => cl592 hu a3
    cl510 p10 p15 a1 p16 p8
  have cl626 : col 3 ≠ 2 → col 36 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl621 hu a1 a2
    let p1 := of_not_ne (fun hu => cl30 hu p0 a2)
    let p2 := fun hu => cl246 p1 hu
    let p3 := of_not_ne (fun hu => cl623 hu a0 a1 a2)
    let p4 := fun hu => cl243 p1 hu
    let p5 := of_not_ne (fun hu => cl616 hu a2)
    let p6 := fun hu => cl379 hu p5
    let p7 := of_not_ne (fun hu => cl625 hu a0 a1 a2)
    let p8 := fun hu => cl362 p7 hu
    let p9 := of_not_ne (fun hu => cl122 hu p6 p8)
    let p10 := fun hu => cl300 hu p9
    let p11 := of_not_ne (fun hu => cl620 p3 hu a0 p10 a2)
    let p12 := fun hu => cl271 hu p11
    let p13 := of_not_ne (fun hu => cl548 p3 hu p12)
    let p14 := fun hu => cl21 p13 hu
    let p15 := fun hu => cl385 p5 hu
    let p16 := fun hu => cl529 hu
    let p17 := of_not_ne (fun hu => cl158 hu p15 p16)
    let p18 := fun hu => cl279 hu p17
    let p19 := of_not_ne (fun hu => cl42 p18 p12 hu)
    let p20 := fun hu => cl275 p19 hu
    let p21 := of_not_ne (fun hu => cl608 p3 hu p4 p14 p20 a1)
    let p22 := fun hu => cl289 p21 hu
    let p23 := fun hu => cl314 hu p7
    let p24 := fun hu => cl249 p1 hu
    let p25 := fun hu => cl574 hu a2
    let p26 := of_not_ne (fun hu => cl138 p24 hu p25)
    let p27 := fun hu => cl304 hu p26
    let p28 := of_not_ne (fun hu => cl58 p10 p27 hu)
    let p29 := fun hu => cl299 p28 hu
    let p30 := fun hu => cl592 hu a2
    let p31 := fun hu => cl416 hu p29 p10 p30
    let p32 := fun hu => cl240 p1 hu
    let p33 := fun hu => cl254 hu p7
    let p34 := of_not_ne (fun hu => cl34 p32 hu p33)
    let p35 := fun hu => cl214 hu p34
    let p36 := of_not_ne (fun hu => cl598 hu p23 p31 p35)
    let p37 := fun hu => cl184 hu p26
    let p38 := of_not_ne (fun hu => cl453 p36 hu p29 p37)
    let p39 := of_not_ne (fun hu => cl596 p38 p29 p37 p2 hu)
    let p40 := fun hu => cl296 hu p39
    cl54 p2 p22 p40
  have cl627 : col 36 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl592 hu a1
    let p1 := of_not_ne (fun hu => cl626 hu a0 a1)
    let p2 := fun hu => cl164 hu p1
    let p3 := of_not_ne (fun hu => cl2 hu p0 p2)
    let p4 := fun hu => cl165 p3 hu
    let p5 := fun hu => cl621 hu a0 a1
    let p6 := of_not_ne (fun hu => cl30 hu p5 a1)
    let p7 := fun hu => cl249 p6 hu
    let p8 := fun hu => cl574 hu a1
    let p9 := of_not_ne (fun hu => cl138 p7 hu p8)
    let p10 := fun hu => cl304 hu p9
    let p11 := of_not_ne (fun hu => cl58 p4 p10 hu)
    let p12 := fun hu => cl17 hu p1
    let p13 := fun hu => cl16 hu p1
    let p14 := of_not_ne (fun hu => cl604 p9 p12 p13 hu a1)
    cl302 p11 p14
  have cl628 : col 3 = 2 → col 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl17 hu a0
    let p1 := fun hu => cl397 hu
    let p2 := fun hu => cl574 hu a1
    let p3 := fun hu => cl592 hu a1
    let p4 := of_not_ne (fun hu => cl627 hu a1)
    let p5 := fun hu => cl418 a0 p2 p3 p4 hu
    let p6 := of_not_ne (fun hu => cl94 p1 p5 hu)
    let p7 := fun hu => cl311 hu p6
    let p8 := fun hu => cl16 hu a0
    let p9 := fun hu => cl164 hu a0
    let p10 := of_not_ne (fun hu => cl2 hu p3 p9)
    let p11 := fun hu => cl168 p10 hu
    let p12 := fun hu => cl347 hu p4
    let p13 := of_not_ne (fun hu => cl86 p11 hu p12)
    let p14 := fun hu => cl220 hu p13
    cl598 p0 p7 p8 p14
  have cl629 : col 37 = 0 → col 14 ≠ 0 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl616 hu a2)
    let p1 := fun hu => cl373 hu p0
    let p2 := fun hu => cl385 p0 hu
    let p3 := fun hu => cl529 hu
    let p4 := of_not_ne (fun hu => cl158 hu p2 p3)
    let p5 := fun hu => cl279 hu p4
    let p6 := fun hu => cl628 hu a2
    let p7 := of_not_ne (fun hu => cl620 a0 hu p6 a1 a2)
    let p8 := fun hu => cl271 hu p7
    let p9 := of_not_ne (fun hu => cl42 p5 p8 hu)
    let p10 := fun hu => cl275 p9 hu
    let p11 := of_not_ne (fun hu => cl110 hu p1 p10)
    let p12 := fun hu => cl333 hu p11
    let p13 := fun hu => cl387 a0 hu
    let p14 := fun hu => cl278 p9 hu
    let p15 := of_not_ne (fun hu => cl154 p13 hu p14)
    let p16 := fun hu => cl340 hu p15
    let p17 := of_not_ne (fun hu => cl627 hu a2)
    let p18 := fun hu => cl338 hu p17
    cl78 p12 p16 p18
  have cl630 : col 38 = 1 → col 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl616 hu a1)
    let p1 := fun hu => cl385 p0 hu
    let p2 := fun hu => cl529 hu
    let p3 := of_not_ne (fun hu => cl158 hu p1 p2)
    let p4 := fun hu => cl279 hu p3
    let p5 := fun hu => cl277 hu a0
    let p6 := of_not_ne (fun hu => cl42 p4 p5 hu)
    let p7 := fun hu => cl340 hu a0
    let p8 := of_not_ne (fun hu => cl627 hu a1)
    let p9 := fun hu => cl338 hu p8
    let p10 := of_not_ne (fun hu => cl78 hu p7 p9)
    let p11 := fun hu => cl333 p10 hu
    let p12 := fun hu => cl373 hu p0
    let p13 := of_not_ne (fun hu => cl110 p11 p12 hu)
    cl275 p6 p13
  have cl631 : col 14 ≠ 0 → col 3 = 0 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl629 hu a0 a2
    let p1 := fun hu => cl622 a0 p0 hu a2
    let p2 := of_not_ne (fun hu => cl30 p1 hu a2)
    let p3 := of_not_ne (fun hu => cl627 hu a2)
    let p4 := fun hu => cl269 hu p3
    let p5 := fun hu => cl630 hu a2
    let p6 := fun hu => cl244 p2 hu
    let p7 := of_not_ne (fun hu => cl38 hu p6 p4)
    let p8 := fun hu => cl186 hu p7
    let p9 := fun hu => cl338 hu p3
    let p10 := fun hu => cl540 hu p5 p8 p9
    let p11 := of_not_ne (fun hu => cl150 p0 hu p10)
    let p12 := fun hu => cl292 hu p11
    let p13 := of_not_ne (fun hu => cl406 p2 hu p4 p12)
    let p14 := fun hu => cl592 hu a2
    let p15 := of_not_ne (fun hu => cl416 a1 hu a0 p14)
    let p16 := fun hu => cl182 hu p15
    let p17 := fun hu => cl201 a1 hu
    cl441 p13 p16 p17 p11
  have cl632 : col 3 = 0 → col 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl631 hu a0 a1)
    let p1 := fun hu => cl300 p0 hu
    let p2 := of_not_ne (fun hu => cl616 hu a1)
    let p3 := fun hu => cl379 hu p2
    let p4 := of_not_ne (fun hu => cl122 p1 p3 hu)
    let p5 := fun hu => cl362 hu p4
    let p6 := fun hu => cl16 a0 hu
    let p7 := fun hu => cl303 p0 hu
    let p8 := fun hu => cl574 hu a1
    let p9 := of_not_ne (fun hu => cl138 p7 hu p8)
    let p10 := fun hu => cl364 hu p9
    let p11 := of_not_ne (fun hu => cl627 hu a1)
    let p12 := fun hu => cl257 hu p11
    let p13 := of_not_ne (fun hu => cl413 p5 p6 p10 p12 hu)
    cl563 p13 p3 p5
  have cl633 : col 14 = 0 → col 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl300 a0 hu
    let p1 := of_not_ne (fun hu => cl616 hu a1)
    let p2 := fun hu => cl379 hu p1
    let p3 := of_not_ne (fun hu => cl122 p0 p2 hu)
    let p4 := fun hu => cl362 hu p3
    let p5 := fun hu => cl628 hu a1
    let p6 := fun hu => cl303 a0 hu
    let p7 := fun hu => cl574 hu a1
    let p8 := of_not_ne (fun hu => cl138 p6 hu p7)
    let p9 := fun hu => cl364 hu p8
    let p10 := of_not_ne (fun hu => cl627 hu a1)
    let p11 := fun hu => cl257 hu p10
    let p12 := of_not_ne (fun hu => cl413 p4 p5 p9 p11 hu)
    cl563 p12 p2 p4
  have cl634 : col 7 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl633 hu a0
    let p1 := fun hu => cl629 hu p0 a0
    let p2 := fun hu => cl632 hu a0
    let p3 := fun hu => cl628 hu a0
    let p4 := of_not_ne (fun hu => cl14 p2 hu p3)
    let p5 := fun hu => cl196 p4 hu
    let p6 := of_not_ne (fun hu => cl627 hu a0)
    let p7 := fun hu => cl600 hu p0 p2 p5 p6 a0
    let p8 := fun hu => cl630 hu a0
    let p9 := fun hu => cl338 hu p6
    let p10 := fun hu => cl269 hu p6
    let p11 := fun hu => cl257 hu p6
    let p12 := fun hu => cl597 hu p0 p2 p5 p8 p9 p10 p11 a0
    cl150 p1 p7 p12
  have cl637 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl257 a0 hu
    let p1 := fun hu => cl242 hu a0
    cl627 p0 p1
  have cl638 : col 9 = 2 → False := fun a0 =>
    let p0 := fun hu => cl269 a0 hu
    let p1 := fun hu => cl245 hu a0
    cl627 p0 p1
  have cl639 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl248 hu a0
    cl634 p0
  have cl640 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl251 hu a0
    cl574 a0 p0
  have cl641 : col 37 = 0 → col 38 ≠ 1 → col 10 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl369 hu a0
    let p1 := fun hu => cl387 a0 hu
    let p2 := of_not_ne (fun hu => cl154 p1 a1 hu)
    let p3 := fun hu => cl278 hu p2
    let p4 := of_not_ne (fun hu => cl42 a2 hu p3)
    let p5 := fun hu => cl271 p4 hu
    let p6 := fun hu => cl396 hu
    let p7 := fun hu => cl210 hu a0
    let p8 := of_not_ne (fun hu => cl18 p7 hu a3)
    let p9 := fun hu => cl208 p8 hu
    let p10 := of_not_ne (fun hu => cl90 p6 p9 hu)
    let p11 := fun hu => cl350 p10 hu
    cl106 p0 p5 p11
  have cl642 : col 19 ≠ 2 → col 27 = 0 → col 3 = 1 → col 28 ≠ 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl333 hu a1
    let p1 := of_not_ne (fun hu => cl78 p0 hu a0)
    let p2 := fun hu => cl340 p1 hu
    let p3 := fun hu => cl273 hu a1
    let p4 := fun hu => cl394 hu
    let p5 := of_not_ne (fun hu => cl453 a2 hu a3 a4)
    let p6 := fun hu => cl286 hu p5
    let p7 := of_not_ne (fun hu => cl46 p4 p6 hu)
    let p8 := fun hu => cl206 hu p7
    let p9 := fun hu => cl641 hu p2 p3 p8
    let p10 := of_not_ne (fun hu => cl415 a2 a3 a4 hu)
    let p11 := fun hu => cl104 p10 hu
    let p12 := of_not_ne (fun hu => cl419 p5 p11 hu)
    let p13 := fun hu => cl322 p12 hu
    let p14 := of_not_ne (fun hu => cl150 p9 p13 hu)
    let p15 := of_not_ne (fun hu => cl540 p14 p2 hu a0)
    let p16 := fun hu => cl186 p15 hu
    let p17 := fun hu => cl638 hu
    let p18 := of_not_ne (fun hu => cl38 p16 hu p17)
    let p19 := fun hu => cl383 hu p14
    let p20 := of_not_ne (fun hu => cl596 p5 a3 a4 hu p19)
    let p21 := fun hu => cl288 hu p20
    let p22 := fun hu => cl293 hu p14
    let p23 := of_not_ne (fun hu => cl50 p21 hu p22)
    cl259 p18 p23
  have cl643 : col 19 = 2 → col 3 = 1 → col 36 ≠ 1 → col 28 ≠ 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl338 a0 hu
    let p1 := of_not_ne (fun hu => cl146 hu a2 p0)
    let p2 := fun hu => cl267 hu p1
    let p3 := fun hu => cl638 hu
    let p4 := of_not_ne (fun hu => cl38 p2 hu p3)
    let p5 := fun hu => cl259 p4 hu
    let p6 := fun hu => cl81 hu a0
    let p7 := of_not_ne (fun hu => cl507 p2 p3 p0 p6 hu)
    let p8 := fun hu => cl192 p7 hu
    let p9 := of_not_ne (fun hu => cl453 a1 hu a3 a4)
    let p10 := of_not_ne (fun hu => cl415 a1 a3 a4 hu)
    let p11 := fun hu => cl104 p10 hu
    let p12 := of_not_ne (fun hu => cl419 p9 p11 hu)
    let p13 := fun hu => cl322 p12 hu
    let p14 := of_not_ne (fun hu => cl150 p8 p13 hu)
    let p15 := fun hu => cl293 hu p14
    let p16 := of_not_ne (fun hu => cl50 hu p5 p15)
    let p17 := fun hu => cl383 hu p14
    let p18 := of_not_ne (fun hu => cl596 p9 a3 a4 hu p17)
    cl288 p16 p18
  have cl644 : col 3 = 1 → col 36 ≠ 1 → col 35 ≠ 1 → col 28 ≠ 2 → col 0 ≠ 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl643 hu a0 a1 a3 a5
    let p1 := fun hu => cl642 p0 hu a0 a3 a5
    let p2 := fun hu => cl163 hu a0
    let p3 := of_not_ne (fun hu => cl2 hu p2 a4)
    let p4 := fun hu => cl171 p3 hu
    let p5 := of_not_ne (fun hu => cl142 p4 a2 hu)
    let p6 := fun hu => cl374 hu p5
    let p7 := of_not_ne (fun hu => cl110 p1 hu p6)
    let p8 := fun hu => cl334 hu p7
    let p9 := of_not_ne (fun hu => cl78 hu p8 p0)
    let p10 := of_not_ne (fun hu => cl594 p3 p1 hu a2)
    let p11 := fun hu => cl347 p10 hu
    let p12 := of_not_ne (fun hu => cl146 hu a1 p11)
    cl336 p9 p12
  have cl645 : col 37 = 2 → col 38 ≠ 0 → col 19 ≠ 2 → col 18 ≠ 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl531 a0 a1 hu a2)
    let p1 := fun hu => cl187 p0 hu
    let p2 := fun hu => cl638 hu
    let p3 := of_not_ne (fun hu => cl38 hu p1 p2)
    let p4 := fun hu => cl258 p3 hu
    let p5 := fun hu => cl293 hu a0
    let p6 := of_not_ne (fun hu => cl50 p4 hu p5)
    let p7 := fun hu => cl289 p6 hu
    let p8 := fun hu => cl639 hu
    let p9 := of_not_ne (fun hu => cl54 hu p7 p8)
    let p10 := fun hu => cl174 hu p9
    let p11 := of_not_ne (fun hu => cl6 p10 a4 hu)
    let p12 := fun hu => cl294 p9 hu
    let p13 := of_not_ne (fun hu => cl586 a0 p12 hu a3)
    cl179 p11 p13
  have cl647 : col 18 ≠ 1 → col 38 ≠ 0 → col 37 ≠ 1 → col 19 ≠ 2 → col 10 ≠ 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl645 hu a1 a3 a0 a5
    let p2 := of_not_ne (fun hu => cl150 hu a2 p1)
    let p3 := of_not_ne (fun hu => cl548 p2 hu a4)
    let p4 := fun hu => cl205 p3 hu
    let p5 := of_not_ne (fun hu => cl46 p0 p4 hu)
    let p6 := fun hu => cl284 p5 hu
    let p7 := fun hu => cl321 hu p2
    let p8 := of_not_ne (fun hu => cl576 p6 p7 hu a0)
    let p9 := fun hu => cl179 hu p8
    let p10 := of_not_ne (fun hu => cl6 hu a5 p9)
    let p11 := fun hu => cl174 p10 hu
    let p12 := fun hu => cl381 hu p2
    let p13 := fun hu => cl368 p8 hu
    let p14 := of_not_ne (fun hu => cl134 p12 hu p13)
    let p15 := fun hu => cl295 hu p14
    let p16 := fun hu => cl639 hu
    cl54 p11 p15 p16
  have cl648 : col 3 = 1 → col 35 ≠ 1 → col 28 ≠ 2 → col 0 ≠ 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl196 a0 hu
    let p1 := of_not_ne (fun hu => cl644 a0 hu a1 a2 a3 a4)
    let p2 := fun hu => cl256 hu p1
    let p3 := fun hu => cl163 hu a0
    let p4 := of_not_ne (fun hu => cl2 hu p3 a3)
    let p5 := fun hu => cl168 p4 hu
    let p6 := fun hu => cl149 p1 hu
    let p7 := fun hu => cl606 hu p2 p5 p6
    let p8 := of_not_ne (fun hu => cl22 hu p0 p7)
    let p9 := fun hu => cl637 hu
    let p10 := of_not_ne (fun hu => cl34 hu p2 p9)
    cl213 p8 p10
  have cl649 : col 19 ≠ 2 → col 27 ≠ 0 → col 18 ≠ 1 → col 35 ≠ 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl534 hu a1 a3
    let p1 := fun hu => cl591 hu a0 p0 a1
    let p2 := fun hu => cl536 hu p0 a1 a0
    cl647 a2 p1 p2 a0 p0 a4
  have cl650 : col 37 = 0 → col 9 ≠ 1 → col 18 ≠ 1 → col 0 = 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl584 a0 hu a2 a1 a3)
    let p1 := fun hu => cl179 hu p0
    let p2 := of_not_ne (fun hu => cl6 hu a4 p1)
    let p3 := fun hu => cl174 p2 hu
    let p4 := fun hu => cl381 hu a0
    let p5 := fun hu => cl368 p0 hu
    let p6 := of_not_ne (fun hu => cl134 p4 hu p5)
    let p7 := fun hu => cl295 hu p6
    let p8 := fun hu => cl639 hu
    cl54 p3 p7 p8
  have cl651 : col 9 ≠ 1 → col 2 ≠ 2 → col 18 ≠ 1 → col 0 = 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl638 hu
    let p1 := of_not_ne (fun hu => cl38 hu a0 p0)
    let p2 := fun hu => cl258 p1 hu
    let p3 := fun hu => cl650 hu a0 a2 a3 a4
    let p4 := fun hu => cl186 hu p1
    let p5 := of_not_ne (fun hu => cl10 p4 hu a1)
    let p6 := fun hu => cl193 p5 hu
    let p7 := of_not_ne (fun hu => cl150 p3 p6 hu)
    let p8 := fun hu => cl293 hu p7
    let p9 := of_not_ne (fun hu => cl50 p2 hu p8)
    let p10 := fun hu => cl289 p9 hu
    let p11 := fun hu => cl639 hu
    let p12 := of_not_ne (fun hu => cl54 hu p10 p11)
    let p13 := fun hu => cl174 hu p12
    let p14 := of_not_ne (fun hu => cl6 p13 a4 hu)
    let p15 := fun hu => cl294 p12 hu
    let p16 := of_not_ne (fun hu => cl586 p7 p15 hu a2)
    cl179 p14 p16
  have cl652 : col 36 = 0 → col 21 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl255 hu a0
    let p1 := fun hu => cl637 hu
    let p2 := of_not_ne (fun hu => cl34 p0 hu p1)
    let p3 := fun hu => cl214 hu p2
    let p4 := fun hu => cl345 hu a0
    let p5 := of_not_ne (fun hu => cl86 p4 a1 hu)
    let p6 := fun hu => cl221 hu p5
    cl22 a2 p3 p6
  have cl653 : col 19 = 2 → col 36 ≠ 0 → col 18 ≠ 1 → col 0 = 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl191 hu a0
    let p1 := of_not_ne (fun hu => cl651 hu p0 a2 a3 a4)
    let p2 := fun hu => cl338 a0 hu
    let p3 := of_not_ne (fun hu => cl146 a1 hu p2)
    cl268 p1 p3
  have cl654 : col 34 = 1 → col 30 ≠ 0 → col 14 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl304 hu a0
    let p1 := of_not_ne (fun hu => cl58 a2 p0 hu)
    let p2 := fun hu => cl302 p1 hu
    let p3 := of_not_ne (fun hu => cl122 a1 hu p2)
    let p4 := fun hu => cl379 p3 hu
    let p5 := fun hu => cl299 p1 hu
    let p6 := fun hu => cl167 hu p1
    let p7 := fun hu => cl184 hu a0
    let p8 := fun hu => cl648 hu p4 p5 p6 p7
    let p9 := of_not_ne (fun hu => cl14 hu p8 a3)
    let p10 := of_not_ne (fun hu => cl416 p9 p5 a2 hu)
    let p11 := fun hu => cl169 p10 hu
    let p12 := fun hu => cl195 p9 hu
    let p13 := fun hu => cl652 hu p11 p12
    let p14 := fun hu => cl201 p9 hu
    let p15 := of_not_ne (fun hu => cl114 p14 hu p5)
    let p16 := fun hu => cl331 hu p15
    let p17 := fun hu => cl653 hu p13 p16 p10 p7
    let p18 := of_not_ne (fun hu => cl649 p17 hu p16 p4 p7)
    let p19 := fun hu => cl333 hu p18
    let p20 := of_not_ne (fun hu => cl78 p19 hu p17)
    let p21 := fun hu => cl337 p20 hu
    let p22 := fun hu => cl342 hu p18
    let p23 := of_not_ne (fun hu => cl86 p22 p11 hu)
    let p24 := fun hu => cl347 p23 hu
    cl146 p13 p21 p24
  have cl655 : col 0 = 1 → col 36 ≠ 1 → col 14 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl169 a0 hu
    let p1 := fun hu => cl163 a0 hu
    let p2 := of_not_ne (fun hu => cl14 hu p1 a3)
    let p3 := fun hu => cl195 p2 hu
    let p4 := fun hu => cl652 hu p0 p3
    let p5 := of_not_ne (fun hu => cl146 p4 a1 hu)
    let p6 := fun hu => cl347 hu p5
    let p7 := of_not_ne (fun hu => cl86 hu p0 p6)
    let p8 := fun hu => cl338 hu p5
    let p9 := fun hu => cl201 p2 hu
    let p10 := fun hu => cl166 a0 hu
    let p11 := of_not_ne (fun hu => cl58 a2 p10 hu)
    let p12 := fun hu => cl299 p11 hu
    let p13 := of_not_ne (fun hu => cl114 p9 hu p12)
    let p14 := fun hu => cl331 hu p13
    let p15 := fun hu => cl172 a0 hu
    let p16 := fun hu => cl181 hu p13
    let p17 := of_not_ne (fun hu => cl649 p8 hu p14 p15 p16)
    cl342 p7 p17
  have cl656 : col 37 = 0 → col 17 ≠ 2 → col 38 ≠ 1 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl321 hu a0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a1)
    let p3 := fun hu => cl283 hu p2
    let p4 := of_not_ne (fun hu => cl641 a0 a2 a3 hu)
    let p5 := fun hu => cl206 p4 hu
    cl46 p0 p3 p5
  have cl657 : col 37 = 2 → col 38 ≠ 1 → col 19 ≠ 2 → col 12 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl540 a0 a1 hu a2)
    let p1 := fun hu => cl186 p0 hu
    let p2 := fun hu => cl293 hu a0
    let p3 := of_not_ne (fun hu => cl50 a3 hu p2)
    let p4 := fun hu => cl259 hu p3
    let p5 := fun hu => cl638 hu
    cl38 p1 p4 p5
  have cl658 : col 17 = 2 → col 28 = 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl320 a0 hu
    let p1 := fun hu => cl73 hu a0
    let p2 := fun hu => cl419 hu p0 p1
    let p3 := of_not_ne (fun hu => cl601 a1 p0 p2 a2 hu)
    cl640 p3
  have cl659 : col 38 = 1 → col 19 ≠ 2 → col 10 ≠ 0 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl340 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu p0 a1)
    let p2 := fun hu => cl333 p1 hu
    let p3 := fun hu => cl277 hu a0
    let p4 := of_not_ne (fun hu => cl42 a2 p3 hu)
    let p5 := fun hu => cl275 p4 hu
    cl110 p2 a3 p5
  have cl660 : col 3 = 0 → col 36 ≠ 1 → col 30 ≠ 0 → col 14 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl655 hu a1 a3 a4
    let p1 := of_not_ne (fun hu => cl416 a0 hu a3 p0)
    let p2 := fun hu => cl658 hu p1 a3
    let p3 := fun hu => cl654 hu a2 a3 a4
    let p4 := fun hu => cl640 hu
    let p5 := of_not_ne (fun hu => cl138 hu p3 p4)
    let p6 := fun hu => cl363 hu p5
    let p7 := fun hu => cl162 hu a0
    let p8 := of_not_ne (fun hu => cl2 p7 p0 hu)
    let p9 := fun hu => cl167 p8 hu
    let p10 := of_not_ne (fun hu => cl58 a3 hu p9)
    let p11 := fun hu => cl301 p10 hu
    let p12 := of_not_ne (fun hu => cl122 a2 p11 hu)
    let p13 := fun hu => cl362 hu p12
    let p14 := of_not_ne (fun hu => cl98 p6 hu p13)
    let p15 := fun hu => cl253 hu p14
    let p16 := fun hu => cl637 hu
    let p17 := of_not_ne (fun hu => cl34 hu p15 p16)
    let p18 := fun hu => cl255 p17 hu
    let p19 := of_not_ne (fun hu => cl146 p18 a1 hu)
    let p20 := fun hu => cl338 hu p19
    let p21 := of_not_ne (fun hu => cl539 hu p7 p11 p9)
    let p22 := fun hu => cl373 hu p21
    let p23 := fun hu => cl543 hu p22 p11 p9
    let p24 := fun hu => cl659 hu p20 p23 p22
    let p25 := fun hu => cl656 hu p2 p24 p23
    let p26 := fun hu => cl639 hu
    let p27 := fun hu => cl183 hu p5
    let p28 := fun hu => cl449 a0 p26 p27 a3 p0 hu
    let p29 := fun hu => cl182 hu p1
    let p30 := of_not_ne (fun hu => cl6 p27 hu p29)
    let p31 := fun hu => cl175 p30 hu
    let p32 := of_not_ne (fun hu => cl54 hu p31 p26)
    let p33 := fun hu => cl288 hu p32
    let p34 := fun hu => cl657 hu p24 p20 p33
    cl150 p25 p28 p34
  have cl661 : col 23 = 1 → col 36 = 2 → col 38 ≠ 1 → col 37 ≠ 0 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl422 a4 a1 hu a0
    let p1 := of_not_ne (fun hu => cl150 a3 p0 hu)
    let p2 := fun hu => cl338 hu a1
    let p3 := of_not_ne (fun hu => cl657 p1 a2 p2 hu)
    let p4 := fun hu => cl288 p3 hu
    let p5 := fun hu => cl639 hu
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := fun hu => cl640 hu
    let p8 := fun hu => cl51 p3 hu
    let p9 := fun hu => cl417 hu p7 a4 a1 p8 a0
    let p10 := fun hu => cl383 hu p1
    let p11 := of_not_ne (fun hu => cl134 p9 hu p10)
    cl295 p6 p11
  have cl662 : col 36 = 2 → col 38 ≠ 1 → col 37 ≠ 0 → col 3 = 1 → col 0 ≠ 1 → col 30 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl397 hu
    let p1 := fun hu => cl661 hu a0 a1 a2 a4
    let p2 := of_not_ne (fun hu => cl94 p0 p1 hu)
    let p3 := fun hu => cl356 p2 hu
    let p4 := of_not_ne (fun hu => cl122 a5 hu p3)
    let p5 := fun hu => cl301 hu p4
    let p6 := of_not_ne (fun hu => cl58 a6 p5 hu)
    let p7 := fun hu => cl299 p6 hu
    let p8 := of_not_ne (fun hu => cl478 a3 p7 hu)
    let p9 := fun hu => cl338 hu a0
    let p10 := fun hu => cl379 p4 hu
    let p11 := fun hu => cl167 hu p6
    let p12 := of_not_ne (fun hu => cl648 a3 p10 p7 p11 hu)
    let p13 := fun hu => cl175 p12 hu
    let p14 := fun hu => cl639 hu
    let p15 := of_not_ne (fun hu => cl54 hu p13 p14)
    let p16 := fun hu => cl288 hu p15
    let p17 := fun hu => cl657 hu a1 p9 p16
    let p18 := of_not_ne (fun hu => cl150 a2 hu p17)
    let p19 := fun hu => cl322 hu p18
    let p20 := of_not_ne (fun hu => cl419 p8 hu p19)
    let p21 := fun hu => cl382 hu p18
    cl451 p20 p7 a3 p14 p21
  have cl663 : col 36 = 0 → col 37 ≠ 0 → col 3 = 1 → col 24 ≠ 0 → col 30 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl255 hu a0
    let p1 := fun hu => cl637 hu
    let p2 := of_not_ne (fun hu => cl34 p0 hu p1)
    let p3 := fun hu => cl253 p2 hu
    let p4 := of_not_ne (fun hu => cl98 a3 p3 hu)
    let p5 := fun hu => cl362 p4 hu
    let p6 := of_not_ne (fun hu => cl122 a4 hu p5)
    let p7 := fun hu => cl301 hu p6
    let p8 := of_not_ne (fun hu => cl58 a5 p7 hu)
    let p9 := fun hu => cl299 p8 hu
    let p10 := of_not_ne (fun hu => cl478 a2 p9 hu)
    let p11 := fun hu => cl379 p6 hu
    let p12 := fun hu => cl167 hu p8
    let p13 := of_not_ne (fun hu => cl648 a2 p11 p9 p12 hu)
    let p14 := fun hu => cl175 p13 hu
    let p15 := fun hu => cl639 hu
    let p16 := of_not_ne (fun hu => cl54 hu p14 p15)
    let p17 := fun hu => cl288 hu p16
    let p18 := fun hu => cl267 hu a0
    let p19 := fun hu => cl638 hu
    let p20 := of_not_ne (fun hu => cl38 p18 hu p19)
    let p21 := fun hu => cl259 p20 hu
    let p22 := of_not_ne (fun hu => cl50 p17 p21 hu)
    let p23 := fun hu => cl293 p22 hu
    let p24 := of_not_ne (fun hu => cl150 a1 hu p23)
    let p25 := fun hu => cl322 hu p24
    let p26 := of_not_ne (fun hu => cl419 p10 hu p25)
    let p27 := fun hu => cl382 hu p24
    cl451 p26 p9 a2 p15 p27
  have cl664 : col 14 = 2 → col 27 ≠ 0 → col 21 ≠ 2 → col 0 ≠ 1 → col 30 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl167 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a3 p0)
    let p2 := fun hu => cl302 a0 hu
    let p3 := of_not_ne (fun hu => cl122 a4 hu p2)
    let p4 := fun hu => cl379 p3 hu
    cl594 p1 a1 a2 p4
  have cl665 : col 37 ≠ 0 → col 3 = 1 → col 0 ≠ 1 → col 36 ≠ 1 → col 24 ≠ 0 → col 30 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl663 hu a0 a1 a4 a5 a6
    let p1 := of_not_ne (fun hu => cl146 p0 a3 hu)
    let p2 := of_not_ne (fun hu => cl662 p1 hu a0 a1 a2 a5 a6)
    let p3 := fun hu => cl338 hu p1
    let p4 := fun hu => cl340 hu p2
    let p5 := of_not_ne (fun hu => cl78 hu p4 p3)
    let p6 := fun hu => cl333 p5 hu
    let p7 := fun hu => cl347 hu p1
    let p8 := fun hu => cl664 hu p6 p7 a2 a5
    let p9 := of_not_ne (fun hu => cl58 a6 hu p8)
    let p10 := fun hu => cl301 p9 hu
    let p11 := of_not_ne (fun hu => cl122 a5 p10 hu)
    let p12 := of_not_ne (fun hu => cl538 p11 hu)
    let p13 := fun hu => cl373 hu p12
    let p14 := fun hu => cl543 hu p13 p10 p8
    cl659 p2 p3 p14 p13
  have cl666 : col 14 ≠ 2 → col 36 = 2 → col 37 = 0 → col 3 = 1 → col 0 ≠ 1 → col 30 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl338 hu a1
    let p1 := of_not_ne (fun hu => cl58 a6 hu a0)
    let p2 := fun hu => cl301 p1 hu
    let p3 := of_not_ne (fun hu => cl122 a5 p2 hu)
    let p4 := of_not_ne (fun hu => cl538 p3 hu)
    let p5 := fun hu => cl373 hu p4
    let p6 := fun hu => cl543 hu p5 p2 a0
    let p7 := fun hu => cl659 hu p0 p6 p5
    let p8 := of_not_ne (fun hu => cl656 a2 hu p7 p6)
    let p9 := fun hu => cl320 p8 hu
    let p10 := fun hu => cl73 hu p8
    let p11 := fun hu => cl419 hu p9 p10
    let p12 := fun hu => cl640 hu
    let p13 := fun hu => cl397 hu
    let p14 := fun hu => cl356 hu p3
    let p15 := of_not_ne (fun hu => cl94 p13 hu p14)
    cl420 a3 p11 p9 p12 a4 a1 p15
  have cl667 : col 36 = 2 → col 37 = 0 → col 3 = 1 → col 0 ≠ 1 → col 30 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl338 hu a0
    let p1 := of_not_ne (fun hu => cl666 hu a0 a1 a2 a3 a4 a5)
    let p2 := fun hu => cl347 hu a0
    let p3 := of_not_ne (fun hu => cl664 p1 hu p2 a3 a4)
    let p4 := fun hu => cl273 hu p3
    let p5 := fun hu => cl111 p3 hu
    let p6 := fun hu => cl659 hu p0 p4 p5
    let p7 := fun hu => cl394 hu
    let p8 := fun hu => cl299 p1 hu
    let p9 := of_not_ne (fun hu => cl478 a2 p8 hu)
    let p10 := fun hu => cl286 hu p9
    let p11 := of_not_ne (fun hu => cl46 p7 p10 hu)
    let p12 := fun hu => cl206 hu p11
    cl641 a1 p6 p4 p12
  have cl668 : col 3 = 1 → col 0 ≠ 1 → col 14 ≠ 0 → col 36 ≠ 1 → col 24 ≠ 0 → col 30 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl665 hu a0 a1 a3 a4 a5 a2)
    let p1 := fun hu => cl667 hu p0 a0 a1 a5 a2
    let p2 := of_not_ne (fun hu => cl146 hu a3 p1)
    let p3 := fun hu => cl267 hu p2
    let p4 := fun hu => cl638 hu
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl259 p5 hu
    let p7 := fun hu => cl394 hu
    let p8 := fun hu => cl255 hu p2
    let p9 := fun hu => cl637 hu
    let p10 := of_not_ne (fun hu => cl34 p8 hu p9)
    let p11 := fun hu => cl253 p10 hu
    let p12 := of_not_ne (fun hu => cl98 a4 p11 hu)
    let p13 := fun hu => cl362 p12 hu
    let p14 := of_not_ne (fun hu => cl122 a5 hu p13)
    let p15 := fun hu => cl301 hu p14
    let p16 := of_not_ne (fun hu => cl58 a2 p15 hu)
    let p17 := fun hu => cl299 p16 hu
    let p18 := of_not_ne (fun hu => cl478 a0 p17 hu)
    let p19 := fun hu => cl286 hu p18
    let p20 := of_not_ne (fun hu => cl46 p7 p19 hu)
    let p21 := fun hu => cl206 hu p20
    let p22 := fun hu => cl167 hu p16
    let p23 := of_not_ne (fun hu => cl2 hu a1 p22)
    let p24 := fun hu => cl171 p23 hu
    let p25 := fun hu => cl379 p14 hu
    let p26 := of_not_ne (fun hu => cl142 p24 p25 hu)
    let p27 := fun hu => cl374 hu p26
    cl608 p0 p6 p3 p21 p27 p1
  have cl669 : col 36 ≠ 1 → col 30 ≠ 0 → col 14 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl660 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => cl14 p0 hu a3)
    let p2 := fun hu => cl655 hu a0 a2 a3
    let p3 := fun hu => cl654 hu a1 a2 a3
    let p4 := fun hu => cl640 hu
    let p5 := of_not_ne (fun hu => cl138 hu p3 p4)
    let p6 := fun hu => cl363 hu p5
    cl668 p1 p2 a2 a0 p6 a1
  have cl670 : col 3 = 1 → col 0 ≠ 1 → col 2 ≠ 0 → col 8 ≠ 1 → col 36 ≠ 2 → col 34 ≠ 1 → col 30 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl637 hu
    let p1 := of_not_ne (fun hu => cl34 hu a3 p0)
    let p2 := fun hu => cl213 hu p1
    let p3 := fun hu => cl196 a0 hu
    let p4 := of_not_ne (fun hu => cl22 p2 p3 hu)
    let p5 := of_not_ne (fun hu => cl606 p4 a3 hu a4)
    let p6 := fun hu => cl342 p5 hu
    let p7 := fun hu => cl221 p4 hu
    let p8 := fun hu => cl664 hu p6 p7 a1 a6
    let p9 := fun hu => cl639 hu
    let p10 := fun hu => cl638 hu
    let p11 := of_not_ne (fun hu => cl58 a7 hu p8)
    let p12 := fun hu => cl301 p11 hu
    let p13 := of_not_ne (fun hu => cl122 a6 p12 hu)
    let p14 := fun hu => cl362 hu p13
    let p15 := fun hu => cl563 hu p12 p14
    let p16 := fun hu => cl429 p5 p8 p9 p10 p1 p0 a5 hu p15
    let p17 := fun hu => cl168 hu p5
    let p18 := of_not_ne (fun hu => cl539 hu p17 p12 p8)
    let p19 := fun hu => cl373 hu p18
    let p20 := of_not_ne (fun hu => cl516 p5 a4 hu p19)
    let p21 := fun hu => cl339 p20 hu
    let p22 := fun hu => cl80 p20 hu
    let p23 := fun hu => cl543 hu p19 p12 p8
    let p24 := fun hu => cl659 hu p22 p23 p19
    let p25 := of_not_ne (fun hu => cl154 p21 p24 hu)
    let p26 := fun hu => cl389 hu p25
    let p27 := of_not_ne (fun hu => cl150 hu p16 p26)
    let p28 := of_not_ne (fun hu => cl656 p27 hu p24 p23)
    let p29 := fun hu => cl658 p28 hu a7
    let p30 := fun hu => cl320 p28 hu
    let p31 := fun hu => cl73 hu p28
    let p32 := fun hu => cl419 hu p30 p31
    cl478 a0 p29 p32
  have cl671 : col 0 ≠ 1 → col 30 ≠ 0 → col 14 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl669 hu a1 a2 a3)
    let p1 := fun hu => cl268 hu p0
    let p2 := fun hu => cl638 hu
    let p3 := of_not_ne (fun hu => cl38 hu p1 p2)
    let p4 := fun hu => cl186 hu p3
    let p5 := fun hu => cl256 hu p0
    let p6 := fun hu => cl149 p0 hu
    let p7 := fun hu => cl654 hu a1 a2 a3
    let p8 := fun hu => cl670 hu a0 p4 p5 p6 p7 a1 a2
    let p9 := of_not_ne (fun hu => cl14 hu p8 a3)
    let p10 := of_not_ne (fun hu => cl416 p9 hu a2 a0)
    let p11 := fun hu => cl658 hu p10 a2
    let p12 := fun hu => cl346 hu p0
    let p13 := fun hu => cl162 hu p9
    let p14 := of_not_ne (fun hu => cl2 p13 a0 hu)
    let p15 := fun hu => cl170 p14 hu
    let p16 := of_not_ne (fun hu => cl86 hu p12 p15)
    let p17 := fun hu => cl167 p14 hu
    let p18 := of_not_ne (fun hu => cl58 a2 hu p17)
    let p19 := fun hu => cl301 p18 hu
    let p20 := of_not_ne (fun hu => cl539 hu p13 p19 p17)
    let p21 := fun hu => cl373 hu p20
    let p22 := of_not_ne (fun hu => cl516 p16 p6 hu p21)
    let p23 := fun hu => cl80 p22 hu
    let p24 := fun hu => cl543 hu p21 p19 p17
    let p25 := fun hu => cl659 hu p23 p24 p21
    let p26 := fun hu => cl656 hu p11 p25 p24
    let p27 := fun hu => cl639 hu
    let p28 := fun hu => cl640 hu
    let p29 := of_not_ne (fun hu => cl138 hu p7 p28)
    let p30 := fun hu => cl183 hu p29
    let p31 := fun hu => cl449 p9 p27 p30 a2 a0 hu
    let p32 := fun hu => cl339 p22 hu
    let p33 := of_not_ne (fun hu => cl154 p32 p25 hu)
    let p34 := fun hu => cl389 hu p33
    cl150 p26 p31 p34
  have cl672 : col 30 ≠ 0 → col 14 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl671 hu a0 a1 a2)
    let p1 := fun hu => cl163 p0 hu
    let p2 := of_not_ne (fun hu => cl14 hu p1 a2)
    let p3 := fun hu => cl201 p2 hu
    let p4 := fun hu => cl166 p0 hu
    let p5 := of_not_ne (fun hu => cl58 a1 p4 hu)
    let p6 := fun hu => cl299 p5 hu
    let p7 := of_not_ne (fun hu => cl114 p3 hu p6)
    let p8 := fun hu => cl331 hu p7
    let p9 := of_not_ne (fun hu => cl669 hu a0 a1 a2)
    let p10 := fun hu => cl337 hu p9
    let p11 := fun hu => cl147 hu p9
    let p12 := fun hu => cl181 hu p7
    let p13 := fun hu => cl653 hu p11 p8 p0 p12
    let p14 := of_not_ne (fun hu => cl78 hu p10 p13)
    let p15 := fun hu => cl339 p14 hu
    let p16 := fun hu => cl333 p14 hu
    let p17 := fun hu => cl172 p0 hu
    let p18 := fun hu => cl534 hu p16 p17
    let p19 := fun hu => cl536 hu p18 p16 p13
    cl647 p8 p15 p19 p13 p18 p12
  have cl673 : col 0 = 1 → col 14 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl163 a0 hu
    let p1 := of_not_ne (fun hu => cl14 hu p0 a2)
    let p2 := fun hu => cl201 p1 hu
    let p3 := fun hu => cl166 a0 hu
    let p4 := of_not_ne (fun hu => cl58 a1 p3 hu)
    let p5 := fun hu => cl299 p4 hu
    let p6 := of_not_ne (fun hu => cl114 p2 hu p5)
    let p7 := fun hu => cl331 hu p6
    let p8 := of_not_ne (fun hu => cl655 a0 hu a1 a2)
    let p9 := fun hu => cl337 hu p8
    let p10 := fun hu => cl147 hu p8
    let p11 := fun hu => cl181 hu p6
    let p12 := fun hu => cl653 hu p10 p7 a0 p11
    let p13 := of_not_ne (fun hu => cl78 hu p9 p12)
    let p14 := fun hu => cl339 p13 hu
    let p15 := fun hu => cl333 p13 hu
    let p16 := fun hu => cl172 a0 hu
    let p17 := fun hu => cl534 hu p15 p16
    let p18 := fun hu => cl536 hu p17 p15 p12
    cl647 p7 p14 p18 p12 p17 p11
  have cl674 : col 19 ≠ 2 → col 12 ≠ 0 → col 10 ≠ 0 → col 27 ≠ 1 → col 17 ≠ 2 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl659 hu a0 a2 a3
    let p1 := fun hu => cl656 hu a4 p0 a2
    let p2 := fun hu => cl657 hu p0 a0 a1
    cl150 p1 a5 p2
  have cl675 : col 36 ≠ 2 → col 19 ≠ 1 → col 19 ≠ 0 → col 12 ≠ 0 → col 27 ≠ 1 → col 21 ≠ 2 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl516 hu a0 a2 a4
    let p1 := of_not_ne (fun hu => cl86 p0 hu a5)
    let p2 := fun hu => cl346 p1 hu
    let p3 := of_not_ne (fun hu => cl146 hu p2 a0)
    let p4 := fun hu => cl267 hu p3
    let p5 := fun hu => cl638 hu
    let p6 := of_not_ne (fun hu => cl38 p4 hu p5)
    let p7 := fun hu => cl259 p6 hu
    let p8 := of_not_ne (fun hu => cl50 a3 p7 hu)
    let p9 := of_not_ne (fun hu => cl507 p4 p5 a0 a1 hu)
    let p10 := fun hu => cl192 p9 hu
    let p11 := of_not_ne (fun hu => cl150 p10 a6 hu)
    cl293 p8 p11
  have cl676 : col 3 = 0 → col 0 ≠ 1 → col 30 ≠ 1 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl162 hu a0
    let p1 := of_not_ne (fun hu => cl2 p0 a1 hu)
    let p2 := fun hu => cl167 p1 hu
    let p3 := of_not_ne (fun hu => cl58 a3 hu p2)
    let p4 := fun hu => cl304 p3 hu
    let p5 := fun hu => cl640 hu
    let p6 := of_not_ne (fun hu => cl138 hu p4 p5)
    let p7 := fun hu => cl183 hu p6
    let p8 := of_not_ne (fun hu => cl416 a0 hu a3 a1)
    let p9 := fun hu => cl182 hu p8
    let p10 := of_not_ne (fun hu => cl6 p7 hu p9)
    let p11 := fun hu => cl175 p10 hu
    let p12 := fun hu => cl639 hu
    let p13 := of_not_ne (fun hu => cl54 hu p11 p12)
    let p14 := fun hu => cl288 hu p13
    let p15 := of_not_ne (fun hu => cl539 hu p0 a2 p2)
    let p16 := fun hu => cl373 hu p15
    let p17 := fun hu => cl543 hu p16 a2 p2
    let p18 := fun hu => cl658 hu p8 a3
    let p19 := fun hu => cl519 p8 hu a3 p12 p5
    let p20 := of_not_ne (fun hu => cl674 hu p14 p17 p16 p18 p19)
    let p21 := fun hu => cl338 p20 hu
    let p22 := fun hu => cl81 hu p20
    let p23 := fun hu => cl80 hu p20
    let p24 := fun hu => cl170 p1 hu
    cl675 p21 p22 p23 p14 p16 p24 p19
  have cl677 : col 27 ≠ 1 → col 12 ≠ 0 → col 17 ≠ 2 → col 37 ≠ 1 → col 14 ≠ 2 → col 5 ≠ 1 → col 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl543 hu a0 a6 a4
    let p1 := of_not_ne (fun hu => cl674 hu a1 p0 a0 a2 a3)
    let p2 := fun hu => cl338 p1 hu
    let p3 := fun hu => cl81 hu p1
    let p4 := fun hu => cl80 hu p1
    let p5 := of_not_ne (fun hu => cl675 p2 p3 p4 a1 a0 hu a3)
    let p6 := fun hu => cl221 hu p5
    let p7 := of_not_ne (fun hu => cl22 hu a5 p6)
    let p8 := fun hu => cl213 p7 hu
    let p9 := fun hu => cl637 hu
    let p10 := of_not_ne (fun hu => cl34 p8 hu p9)
    let p11 := fun hu => cl256 p10 hu
    let p12 := of_not_ne (fun hu => cl146 hu p11 p2)
    let p13 := fun hu => cl267 hu p12
    let p14 := fun hu => cl638 hu
    let p15 := of_not_ne (fun hu => cl38 p13 hu p14)
    let p16 := fun hu => cl259 p15 hu
    let p17 := of_not_ne (fun hu => cl50 a1 p16 hu)
    let p18 := of_not_ne (fun hu => cl507 p13 p14 p2 p3 hu)
    let p19 := fun hu => cl192 p18 hu
    let p20 := of_not_ne (fun hu => cl150 p19 a3 hu)
    cl293 p17 p20
  have cl678 : col 12 ≠ 0 → col 17 ≠ 2 → col 30 ≠ 1 → col 37 ≠ 1 → col 14 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl677 hu a0 a1 a3 a4 a5 a2)
    let p1 := fun hu => cl373 p0 hu
    let p2 := of_not_ne (fun hu => cl539 p1 hu a2 a4)
    let p3 := fun hu => cl111 hu p0
    let p4 := of_not_ne (fun hu => cl594 p2 p3 hu p1)
    let p5 := fun hu => cl221 hu p4
    let p6 := of_not_ne (fun hu => cl22 hu a5 p5)
    let p7 := fun hu => cl213 p6 hu
    let p8 := fun hu => cl637 hu
    let p9 := of_not_ne (fun hu => cl34 p7 hu p8)
    let p10 := fun hu => cl256 p9 hu
    let p11 := fun hu => cl347 p4 hu
    let p12 := of_not_ne (fun hu => cl146 hu p10 p11)
    let p13 := fun hu => cl267 hu p12
    let p14 := fun hu => cl638 hu
    let p15 := of_not_ne (fun hu => cl38 p13 hu p14)
    let p16 := fun hu => cl259 p15 hu
    let p17 := of_not_ne (fun hu => cl50 a0 p16 hu)
    let p18 := fun hu => cl334 hu p0
    let p19 := of_not_ne (fun hu => cl507 p13 p14 p11 p18 hu)
    let p20 := fun hu => cl192 p19 hu
    let p21 := of_not_ne (fun hu => cl150 p20 a3 hu)
    cl293 p17 p21
  have cl679 : col 28 = 2 → col 5 ≠ 1 → col 30 ≠ 1 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl299 hu a0
    let p1 := of_not_ne (fun hu => cl58 a3 hu p0)
    let p2 := fun hu => cl304 p1 hu
    let p3 := fun hu => cl640 hu
    let p4 := of_not_ne (fun hu => cl138 hu p2 p3)
    let p5 := fun hu => cl183 hu p4
    let p6 := fun hu => cl182 hu a0
    let p7 := of_not_ne (fun hu => cl6 p5 hu p6)
    let p8 := fun hu => cl658 hu a0 a3
    let p9 := fun hu => cl639 hu
    let p10 := fun hu => cl519 a0 hu a3 p9 p3
    let p11 := of_not_ne (fun hu => cl678 hu p8 a2 p10 p0 a1)
    let p12 := fun hu => cl288 p11 hu
    let p13 := of_not_ne (fun hu => cl54 p12 hu p9)
    cl175 p7 p13
  have cl680 : col 27 = 1 → col 35 ≠ 1 → col 0 = 0 → col 12 ≠ 0 → col 37 ≠ 1 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl111 hu a0
    let p1 := of_not_ne (fun hu => cl594 a2 p0 hu a1)
    let p2 := fun hu => cl221 hu p1
    let p3 := of_not_ne (fun hu => cl22 hu a5 p2)
    let p4 := fun hu => cl213 p3 hu
    let p5 := fun hu => cl637 hu
    let p6 := of_not_ne (fun hu => cl34 p4 hu p5)
    let p7 := fun hu => cl256 p6 hu
    let p8 := fun hu => cl347 p1 hu
    let p9 := of_not_ne (fun hu => cl146 hu p7 p8)
    let p10 := fun hu => cl267 hu p9
    let p11 := fun hu => cl638 hu
    let p12 := of_not_ne (fun hu => cl38 p10 hu p11)
    let p13 := fun hu => cl259 p12 hu
    let p14 := of_not_ne (fun hu => cl50 a3 p13 hu)
    let p15 := fun hu => cl334 hu a0
    let p16 := of_not_ne (fun hu => cl507 p10 p11 p8 p15 hu)
    let p17 := fun hu => cl192 p16 hu
    let p18 := of_not_ne (fun hu => cl150 p17 a4 hu)
    cl293 p14 p18
  have cl681 : col 35 ≠ 1 → col 0 = 0 → col 12 ≠ 0 → col 37 ≠ 1 → col 17 ≠ 2 → col 5 ≠ 1 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl680 hu a0 a1 a2 a3 a5
    let p1 := of_not_ne (fun hu => cl142 a6 a0 hu)
    let p2 := fun hu => cl374 hu p1
    let p3 := of_not_ne (fun hu => cl110 hu p0 p2)
    let p4 := fun hu => cl273 hu p3
    let p5 := of_not_ne (fun hu => cl674 hu a2 p4 p0 a4 a3)
    let p6 := fun hu => cl338 p5 hu
    let p7 := fun hu => cl81 hu p5
    let p8 := fun hu => cl333 hu p3
    let p9 := of_not_ne (fun hu => cl675 p6 p7 p8 a2 p0 hu a3)
    let p10 := fun hu => cl221 hu p9
    let p11 := of_not_ne (fun hu => cl22 hu a5 p10)
    let p12 := fun hu => cl213 p11 hu
    let p13 := fun hu => cl637 hu
    let p14 := of_not_ne (fun hu => cl34 p12 hu p13)
    let p15 := fun hu => cl256 p14 hu
    let p16 := of_not_ne (fun hu => cl146 hu p15 p6)
    let p17 := fun hu => cl267 hu p16
    let p18 := fun hu => cl638 hu
    let p19 := of_not_ne (fun hu => cl38 p17 hu p18)
    let p20 := fun hu => cl259 p19 hu
    let p21 := of_not_ne (fun hu => cl50 a2 p20 hu)
    let p22 := of_not_ne (fun hu => cl507 p17 p18 p6 p7 hu)
    let p23 := fun hu => cl192 p22 hu
    let p24 := of_not_ne (fun hu => cl150 p23 a3 hu)
    cl293 p21 p24
  have cl682 : col 0 = 0 → col 12 ≠ 0 → col 35 ≠ 0 → col 37 ≠ 1 → col 17 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl681 hu a0 a1 a3 a4 a5 a2)
    let p1 := fun hu => cl385 p0 hu
    let p2 := fun hu => cl3 a0 hu
    let p3 := fun hu => cl521 p2 hu
    let p4 := of_not_ne (fun hu => cl158 hu p1 p3)
    let p5 := fun hu => cl279 hu p4
    let p6 := fun hu => cl373 hu p0
    let p7 := of_not_ne (fun hu => cl674 hu a1 p5 p6 a4 a3)
    let p8 := fun hu => cl338 p7 hu
    let p9 := fun hu => cl81 hu p7
    let p10 := fun hu => cl80 hu p7
    let p11 := of_not_ne (fun hu => cl675 p8 p9 p10 a1 p6 hu a3)
    let p12 := fun hu => cl221 hu p11
    let p13 := of_not_ne (fun hu => cl22 hu a5 p12)
    let p14 := fun hu => cl213 p13 hu
    let p15 := fun hu => cl637 hu
    let p16 := of_not_ne (fun hu => cl34 p14 hu p15)
    let p17 := fun hu => cl256 p16 hu
    let p18 := of_not_ne (fun hu => cl146 hu p17 p8)
    let p19 := fun hu => cl267 hu p18
    let p20 := fun hu => cl638 hu
    let p21 := of_not_ne (fun hu => cl38 p19 hu p20)
    let p22 := fun hu => cl259 p21 hu
    let p23 := of_not_ne (fun hu => cl50 a1 p22 hu)
    let p24 := of_not_ne (fun hu => cl507 p19 p20 p8 p9 hu)
    let p25 := fun hu => cl192 p24 hu
    let p26 := of_not_ne (fun hu => cl150 p25 a3 hu)
    cl293 p23 p26
  have cl683 : col 12 ≠ 0 → col 37 ≠ 1 → col 17 ≠ 2 → col 5 ≠ 1 → col 0 ≠ 1 → col 35 ≠ 0 → col 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl682 hu a0 a5 a1 a2 a3
    let p1 := of_not_ne (fun hu => cl2 p0 a4 hu)
    let p2 := of_not_ne (fun hu => cl678 a0 a2 a6 a1 hu a3)
    cl167 p1 p2
  have cl684 : col 37 ≠ 1 → col 18 = 1 → col 28 ≠ 2 → col 5 ≠ 1 → col 0 ≠ 1 → col 35 ≠ 0 → col 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl286 hu a1
    let p2 := of_not_ne (fun hu => cl46 p0 p1 hu)
    let p3 := fun hu => cl284 p2 hu
    let p4 := of_not_ne (fun hu => cl683 hu a0 p3 a3 a4 a5 a6)
    let p5 := fun hu => cl288 p4 hu
    let p6 := fun hu => cl639 hu
    let p7 := of_not_ne (fun hu => cl54 p5 hu p6)
    let p8 := fun hu => cl175 hu p7
    let p9 := fun hu => cl291 p4 hu
    let p10 := of_not_ne (fun hu => cl150 p9 a0 hu)
    let p11 := fun hu => cl383 hu p10
    cl596 a1 a2 p8 p5 p11
  have cl685 : col 14 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl673 hu a0 a1
    let p1 := of_not_ne (fun hu => cl672 hu a0 a1)
    let p2 := fun hu => cl123 p1 hu
    let p3 := fun hu => cl676 hu p0 p2 a0
    let p4 := of_not_ne (fun hu => cl14 p3 hu a1)
    let p5 := fun hu => cl196 p4 hu
    let p6 := fun hu => cl679 hu p5 p2 a0
    let p7 := of_not_ne (fun hu => cl478 p4 p6 hu)
    let p8 := fun hu => cl378 p1 hu
    let p9 := of_not_ne (fun hu => cl684 hu p7 p6 p5 p0 p8 p2)
    let p10 := fun hu => cl322 hu p9
    let p11 := of_not_ne (fun hu => cl419 p7 hu p10)
    let p12 := fun hu => cl639 hu
    let p13 := fun hu => cl382 hu p9
    cl451 p11 p6 p4 p12 p13
  have cl686 : col 30 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl685 hu a1)
    let p1 := fun hu => cl300 p0 hu
    let p2 := of_not_ne (fun hu => cl122 p1 a0 hu)
    let p3 := fun hu => cl362 hu p2
    let p4 := fun hu => cl303 p0 hu
    let p5 := fun hu => cl640 hu
    let p6 := of_not_ne (fun hu => cl138 p4 hu p5)
    let p7 := fun hu => cl364 hu p6
    let p8 := fun hu => cl637 hu
    let p9 := of_not_ne (fun hu => cl413 p3 a1 p7 p8 hu)
    cl563 p9 a0 p3
  have cl687 : col 0 ≠ 1 → col 37 = 1 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl686 hu a2)
    let p1 := of_not_ne (fun hu => cl685 hu a2)
    let p2 := fun hu => cl60 p1 hu
    let p3 := of_not_ne (fun hu => cl560 p0 a0 hu p2)
    let p4 := fun hu => cl372 hu p3
    let p5 := fun hu => cl379 p0 hu
    let p6 := fun hu => cl534 hu p4 p5
    let p7 := of_not_ne (fun hu => cl536 a1 p6 p4 hu)
    let p8 := fun hu => cl335 p7 hu
    let p9 := of_not_ne (fun hu => cl110 p4 hu p8)
    let p10 := fun hu => cl343 hu p9
    let p11 := fun hu => cl165 hu p1
    let p12 := of_not_ne (fun hu => cl2 p11 a0 hu)
    let p13 := fun hu => cl170 p12 hu
    let p14 := of_not_ne (fun hu => cl86 hu p10 p13)
    let p15 := fun hu => cl345 p14 hu
    let p16 := fun hu => cl193 hu a1
    let p17 := fun hu => cl191 hu p7
    let p18 := of_not_ne (fun hu => cl10 hu p16 p17)
    let p19 := fun hu => cl186 p18 hu
    let p20 := fun hu => cl638 hu
    let p21 := of_not_ne (fun hu => cl38 p19 hu p20)
    let p22 := fun hu => cl268 p21 hu
    let p23 := fun hu => cl338 p7 hu
    cl146 p15 p22 p23
  have cl688 : col 37 = 1 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl687 hu a0 a1)
    let p1 := fun hu => cl169 p0 hu
    let p2 := fun hu => cl163 p0 hu
    let p3 := of_not_ne (fun hu => cl14 hu p2 a1)
    let p4 := fun hu => cl195 p3 hu
    let p5 := fun hu => cl652 hu p1 p4
    let p6 := fun hu => cl588 hu a0 p0
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := fun hu => cl268 hu p7
    let p9 := fun hu => cl638 hu
    let p10 := of_not_ne (fun hu => cl38 hu p8 p9)
    let p11 := fun hu => cl186 hu p10
    let p12 := fun hu => cl193 hu a0
    let p13 := fun hu => cl337 hu p7
    let p14 := fun hu => cl172 p0 hu
    let p15 := of_not_ne (fun hu => cl581 hu p13 a0 p14)
    let p16 := fun hu => cl191 hu p15
    cl10 p11 p12 p16
  have cl689 : col 18 = 1 → col 12 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl685 hu a2)
    let p1 := fun hu => cl303 p0 hu
    let p2 := fun hu => cl640 hu
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl184 hu p3
    let p5 := fun hu => cl297 p0 hu
    let p6 := fun hu => cl331 a0 hu
    let p7 := of_not_ne (fun hu => cl114 p5 p6 hu)
    let p8 := fun hu => cl182 hu p7
    let p9 := of_not_ne (fun hu => cl6 hu p4 p8)
    let p10 := fun hu => cl174 p9 hu
    let p11 := fun hu => cl639 hu
    let p12 := of_not_ne (fun hu => cl54 p10 hu p11)
    let p13 := fun hu => cl295 p12 hu
    let p14 := fun hu => cl177 p9 hu
    let p15 := fun hu => cl328 a0 hu
    let p16 := of_not_ne (fun hu => cl102 p14 p15 hu)
    let p17 := fun hu => cl368 p16 hu
    let p18 := of_not_ne (fun hu => cl134 hu p13 p17)
    let p19 := fun hu => cl381 p18 hu
    let p20 := fun hu => cl688 hu a2
    let p21 := fun hu => cl289 hu p12
    let p22 := of_not_ne (fun hu => cl50 a1 p21 hu)
    let p23 := fun hu => cl293 p22 hu
    cl150 p19 p20 p23
  have cl690 : col 9 ≠ 1 → col 0 = 1 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl638 hu
    let p1 := of_not_ne (fun hu => cl38 hu a0 p0)
    let p2 := fun hu => cl258 p1 hu
    let p3 := fun hu => cl689 hu p2 a2
    let p4 := of_not_ne (fun hu => cl673 a1 hu a2)
    let p5 := fun hu => cl303 p4 hu
    let p6 := fun hu => cl640 hu
    let p7 := of_not_ne (fun hu => cl138 p5 hu p6)
    let p8 := fun hu => cl184 hu p7
    let p9 := of_not_ne (fun hu => cl651 a0 hu p3 a1 p8)
    let p10 := fun hu => cl650 hu a0 p3 a1 p8
    let p11 := fun hu => cl688 hu a2
    let p12 := of_not_ne (fun hu => cl150 p10 p11 hu)
    cl194 p9 p12
  have cl691 : col 0 = 1 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl169 a0 hu
    let p1 := fun hu => cl163 a0 hu
    let p2 := of_not_ne (fun hu => cl14 hu p1 a1)
    let p3 := fun hu => cl195 p2 hu
    let p4 := fun hu => cl652 hu p0 p3
    let p5 := of_not_ne (fun hu => cl690 hu a0 a1)
    let p6 := fun hu => cl268 p5 hu
    let p7 := of_not_ne (fun hu => cl146 p4 p6 hu)
    let p8 := fun hu => cl338 hu p7
    let p9 := fun hu => cl347 hu p7
    let p10 := of_not_ne (fun hu => cl86 hu p0 p9)
    let p11 := fun hu => cl342 p10 hu
    let p12 := fun hu => cl172 a0 hu
    let p13 := fun hu => cl534 hu p11 p12
    let p14 := fun hu => cl591 hu p8 p13 p11
    let p15 := fun hu => cl688 hu a1
    let p16 := of_not_ne (fun hu => cl673 a0 hu a1)
    let p17 := fun hu => cl303 p16 hu
    let p18 := fun hu => cl640 hu
    let p19 := of_not_ne (fun hu => cl138 p17 hu p18)
    let p20 := fun hu => cl184 hu p19
    let p21 := of_not_ne (fun hu => cl647 hu p14 p15 p8 p13 p20)
    let p22 := of_not_ne (fun hu => cl689 p21 hu a1)
    let p23 := fun hu => cl291 p22 hu
    let p24 := fun hu => cl187 hu p5
    let p25 := fun hu => cl531 hu p14 p24 p8
    cl150 p23 p15 p25
  have cl692 : col 19 ≠ 2 → col 12 = 0 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl291 a1 hu
    let p1 := fun hu => cl688 hu a2
    let p2 := of_not_ne (fun hu => cl150 p0 p1 hu)
    let p3 := fun hu => cl258 hu a1
    let p4 := fun hu => cl638 hu
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl187 hu p5
    let p7 := of_not_ne (fun hu => cl531 p2 hu p6 a0)
    let p8 := of_not_ne (fun hu => cl686 hu a2)
    let p9 := fun hu => cl691 hu a2
    let p10 := of_not_ne (fun hu => cl685 hu a2)
    let p11 := fun hu => cl60 p10 hu
    let p12 := of_not_ne (fun hu => cl560 p8 p9 hu p11)
    let p13 := fun hu => cl372 hu p12
    let p14 := fun hu => cl379 p8 hu
    let p15 := fun hu => cl534 hu p13 p14
    cl591 p7 a0 p15 p13
  have cl693 : col 12 = 0 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl258 hu a0
    let p1 := fun hu => cl638 hu
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl268 p2 hu
    let p4 := of_not_ne (fun hu => cl692 hu a0 a1)
    let p5 := fun hu => cl338 p4 hu
    let p6 := of_not_ne (fun hu => cl146 hu p3 p5)
    let p7 := fun hu => cl345 hu p6
    let p8 := of_not_ne (fun hu => cl685 hu a1)
    let p9 := fun hu => cl165 hu p8
    let p10 := fun hu => cl691 hu a1
    let p11 := of_not_ne (fun hu => cl2 p9 p10 hu)
    let p12 := fun hu => cl170 p11 hu
    let p13 := of_not_ne (fun hu => cl86 p7 hu p12)
    let p14 := of_not_ne (fun hu => cl686 hu a1)
    let p15 := fun hu => cl60 p8 hu
    let p16 := of_not_ne (fun hu => cl560 p14 p10 hu p15)
    let p17 := fun hu => cl372 hu p16
    let p18 := fun hu => cl335 p4 hu
    let p19 := of_not_ne (fun hu => cl110 p17 hu p18)
    cl343 p13 p19
  have cl694 : col 37 = 2 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl693 hu a1
    let p1 := fun hu => cl293 hu a0
    let p2 := of_not_ne (fun hu => cl50 p0 hu p1)
    let p3 := fun hu => cl289 p2 hu
    let p4 := fun hu => cl639 hu
    let p5 := of_not_ne (fun hu => cl54 hu p3 p4)
    let p6 := fun hu => cl174 hu p5
    let p7 := of_not_ne (fun hu => cl685 hu a1)
    let p8 := fun hu => cl303 p7 hu
    let p9 := fun hu => cl640 hu
    let p10 := of_not_ne (fun hu => cl138 p8 hu p9)
    let p11 := fun hu => cl184 hu p10
    let p12 := of_not_ne (fun hu => cl6 p6 p11 hu)
    let p13 := fun hu => cl294 p5 hu
    let p14 := fun hu => cl689 hu p0 a1
    let p15 := of_not_ne (fun hu => cl586 a0 p13 hu p14)
    cl179 p12 p15
  have cl695 : col 3 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl685 hu a0)
    let p1 := fun hu => cl303 p0 hu
    let p2 := fun hu => cl640 hu
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl184 hu p3
    let p5 := fun hu => cl394 hu
    let p6 := fun hu => cl688 hu a0
    let p7 := fun hu => cl694 hu a0
    let p8 := of_not_ne (fun hu => cl150 hu p6 p7)
    let p9 := of_not_ne (fun hu => cl686 hu a0)
    let p10 := fun hu => cl691 hu a0
    let p11 := fun hu => cl60 p0 hu
    let p12 := of_not_ne (fun hu => cl560 p9 p10 hu p11)
    let p13 := fun hu => cl372 hu p12
    let p14 := fun hu => cl379 p9 hu
    let p15 := fun hu => cl534 hu p13 p14
    let p16 := of_not_ne (fun hu => cl548 p8 hu p15)
    let p17 := fun hu => cl205 p16 hu
    let p18 := of_not_ne (fun hu => cl46 p5 p17 hu)
    let p19 := fun hu => cl284 p18 hu
    let p20 := fun hu => cl321 hu p8
    let p21 := fun hu => cl693 hu a0
    let p22 := fun hu => cl689 hu p21 a0
    let p23 := of_not_ne (fun hu => cl576 p19 p20 hu p22)
    let p24 := fun hu => cl179 hu p23
    let p25 := of_not_ne (fun hu => cl6 hu p4 p24)
    let p26 := fun hu => cl174 p25 hu
    let p27 := fun hu => cl381 hu p8
    let p28 := fun hu => cl368 p23 hu
    let p29 := of_not_ne (fun hu => cl134 p27 hu p28)
    let p30 := fun hu => cl295 hu p29
    let p31 := fun hu => cl639 hu
    cl54 p26 p30 p31
  have cl696 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl16 a0 hu
    cl695 p0
  have cl697 : col 3 = 1 → False := fun a0 =>
    let p0 := fun hu => cl17 a0 hu
    cl695 p0
  have cl698 : col 0 = 2 → False := fun a0 =>
    let p0 := fun hu => cl164 a0 hu
    cl695 p0
  have cl699 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl197 hu a0
    cl695 p0
  have cl700 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl200 hu a0
    cl695 p0
  have cl701 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl203 hu a0
    cl695 p0
  have cl702 : col 15 = 1 → False := fun a0 =>
    let p0 := fun hu => cl395 hu
    let p1 := fun hu => cl307 a0 hu
    let p2 := fun hu => cl700 hu
    cl82 p0 p1 p2
  have cl703 : col 20 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl395 hu
    let p1 := fun hu => cl700 hu
    cl82 p0 a0 p1
  have cl704 : col 18 = 1 → False := fun a0 =>
    let p0 := fun hu => cl325 a0 hu
    cl703 p0
  have cl705 : col 8 ≠ 0 → col 25 = 2 → col 1 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl695 hu)
    let p1 := fun hu => cl329 hu a1
    let p2 := fun hu => cl104 hu a1
    let p3 := fun hu => cl409 hu p1 a2 p2
    let p4 := fun hu => cl701 hu
    let p5 := of_not_ne (fun hu => cl114 p3 hu p4)
    let p6 := fun hu => cl298 hu p5
    let p7 := fun hu => cl637 hu
    let p8 := of_not_ne (fun hu => cl34 a0 hu p7)
    let p9 := fun hu => cl253 p8 hu
    let p10 := fun hu => cl214 hu p8
    let p11 := fun hu => cl397 hu
    let p12 := fun hu => cl697 hu
    let p13 := fun hu => cl696 hu
    let p14 := of_not_ne (fun hu => cl598 p12 hu p13 p10)
    let p15 := fun hu => cl311 p14 hu
    let p16 := of_not_ne (fun hu => cl94 p11 hu p15)
    let p17 := of_not_ne (fun hu => cl408 p0 p6 p9 p10 hu p16)
    let p18 := fun hu => cl702 hu
    let p19 := fun hu => cl314 p14 hu
    let p20 := fun hu => cl570 hu p18 p19
    let p21 := of_not_ne (fun hu => cl546 p17 p20 hu)
    let p22 := of_not_ne (fun hu => cl98 hu p9 p19)
    let p23 := fun hu => cl360 p22 hu
    let p24 := of_not_ne (fun hu => cl122 p23 p20 hu)
    cl302 p21 p24
  have cl706 : col 0 = 1 → col 36 ≠ 0 → col 37 = 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl588 hu a2 a0
    let p1 := of_not_ne (fun hu => cl146 a1 hu p0)
    let p2 := fun hu => cl337 hu p1
    let p3 := fun hu => cl172 a0 hu
    let p4 := of_not_ne (fun hu => cl581 hu p2 a2 p3)
    let p5 := fun hu => cl704 hu
    cl653 p4 a1 p5 a0 a3
  have cl707 : col 25 = 2 → col 1 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl705 hu a0 a1)
    let p1 := fun hu => cl255 p0 hu
    let p2 := fun hu => cl179 hu a0
    let p3 := of_not_ne (fun hu => cl6 hu a1 p2)
    let p4 := fun hu => cl174 p3 hu
    let p5 := fun hu => cl639 hu
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := fun hu => cl295 p6 hu
    let p8 := fun hu => cl368 a0 hu
    let p9 := of_not_ne (fun hu => cl134 hu p7 p8)
    let p10 := fun hu => cl381 p9 hu
    let p11 := of_not_ne (fun hu => cl150 p10 hu a2)
    let p12 := fun hu => cl706 hu p1 p11 a1
    let p13 := fun hu => cl698 hu
    let p14 := of_not_ne (fun hu => cl2 hu p12 p13)
    let p15 := fun hu => cl168 p14 hu
    let p16 := fun hu => cl213 hu p0
    let p17 := fun hu => cl699 hu
    let p18 := of_not_ne (fun hu => cl22 p16 hu p17)
    let p19 := fun hu => cl220 p18 hu
    let p20 := of_not_ne (fun hu => cl86 p15 p19 hu)
    let p21 := fun hu => cl347 p20 hu
    let p22 := of_not_ne (fun hu => cl146 p1 hu p21)
    let p23 := fun hu => cl268 hu p22
    let p24 := fun hu => cl638 hu
    let p25 := of_not_ne (fun hu => cl38 hu p23 p24)
    let p26 := fun hu => cl186 hu p25
    let p27 := fun hu => cl193 hu p11
    let p28 := of_not_ne (fun hu => cl10 p26 p27 hu)
    let p29 := fun hu => cl191 p28 hu
    let p30 := fun hu => cl337 hu p22
    let p31 := of_not_ne (fun hu => cl581 p29 p30 p11 hu)
    let p32 := of_not_ne (fun hu => cl486 p14 p17 p0 p21 p29 hu)
    cl145 p31 p32
  have cl708 : col 8 = 0 → col 35 ≠ 2 → col 0 = 0 → col 36 ≠ 0 → col 25 ≠ 2 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl168 a2 hu
    let p1 := fun hu => cl213 hu a0
    let p2 := fun hu => cl699 hu
    let p3 := of_not_ne (fun hu => cl22 p1 hu p2)
    let p4 := fun hu => cl220 p3 hu
    let p5 := of_not_ne (fun hu => cl86 p0 p4 hu)
    let p6 := fun hu => cl347 p5 hu
    let p7 := of_not_ne (fun hu => cl146 a3 hu p6)
    let p8 := fun hu => cl268 hu p7
    let p9 := fun hu => cl638 hu
    let p10 := of_not_ne (fun hu => cl38 hu p8 p9)
    let p11 := fun hu => cl186 hu p10
    let p12 := fun hu => cl704 hu
    let p13 := fun hu => cl577 hu p8 a4 p12 p6 p0
    let p14 := of_not_ne (fun hu => cl150 p13 hu a5)
    let p15 := fun hu => cl193 hu p14
    let p16 := fun hu => cl171 a2 hu
    let p17 := of_not_ne (fun hu => cl142 p16 hu a1)
    let p18 := fun hu => cl373 hu p17
    let p19 := of_not_ne (fun hu => cl476 a0 p18 p0 p2 p6 hu)
    let p20 := fun hu => cl191 hu p19
    cl10 p11 p15 p20
  have cl709 : col 8 = 1 → col 0 ≠ 1 → col 36 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl697 hu
    let p1 := fun hu => cl696 hu
    let p2 := fun hu => cl214 hu a0
    let p3 := of_not_ne (fun hu => cl598 p0 hu p1 p2)
    let p4 := fun hu => cl397 hu
    let p5 := of_not_ne (fun hu => cl695 hu)
    let p6 := fun hu => cl640 hu
    let p7 := fun hu => cl256 a0 hu
    let p8 := of_not_ne (fun hu => cl146 a2 p7 hu)
    let p9 := fun hu => cl418 p5 p6 a1 p8 hu
    let p10 := of_not_ne (fun hu => cl94 p4 p9 hu)
    cl311 p3 p10
  have cl710 : col 0 ≠ 1 → col 36 ≠ 0 → col 25 ≠ 2 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl698 hu
    let p1 := of_not_ne (fun hu => cl2 hu a0 p0)
    let p2 := fun hu => cl168 p1 hu
    let p3 := fun hu => cl709 hu a0 a1
    let p4 := fun hu => cl637 hu
    let p5 := of_not_ne (fun hu => cl34 hu p3 p4)
    let p6 := fun hu => cl213 hu p5
    let p7 := fun hu => cl699 hu
    let p8 := of_not_ne (fun hu => cl22 p6 hu p7)
    let p9 := fun hu => cl220 p8 hu
    let p10 := of_not_ne (fun hu => cl86 p2 p9 hu)
    let p11 := fun hu => cl347 p10 hu
    let p12 := of_not_ne (fun hu => cl146 a1 hu p11)
    let p13 := fun hu => cl268 hu p12
    let p14 := fun hu => cl638 hu
    let p15 := of_not_ne (fun hu => cl38 hu p13 p14)
    let p16 := fun hu => cl186 hu p15
    let p17 := fun hu => cl704 hu
    let p18 := fun hu => cl577 hu p13 a2 p17 p11 p2
    let p19 := of_not_ne (fun hu => cl150 p18 hu a3)
    let p20 := fun hu => cl193 hu p19
    let p21 := of_not_ne (fun hu => cl10 p16 p20 hu)
    let p22 := fun hu => cl337 hu p12
    let p23 := of_not_ne (fun hu => cl708 p5 hu p1 a1 a2 a3)
    let p24 := fun hu => cl145 hu p23
    let p25 := of_not_ne (fun hu => cl581 hu p22 p19 p24)
    cl191 p21 p25
  have cl711 : col 36 ≠ 0 → col 1 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl704 hu
    let p1 := fun hu => cl707 hu a1 a2
    let p2 := of_not_ne (fun hu => cl710 hu a0 p1 a2)
    let p3 := fun hu => cl653 hu a0 p0 p2 a1
    let p4 := fun hu => cl172 p2 hu
    let p5 := of_not_ne (fun hu => cl649 p3 hu p0 p4 a1)
    let p6 := fun hu => cl342 hu p5
    let p7 := fun hu => cl169 p2 hu
    let p8 := of_not_ne (fun hu => cl86 p6 p7 hu)
    let p9 := fun hu => cl706 p2 a0 hu a1
    let p10 := of_not_ne (fun hu => cl150 hu p9 a2)
    let p11 := of_not_ne (fun hu => cl584 p10 p1 p0 hu p2)
    let p12 := fun hu => cl268 p11 hu
    let p13 := of_not_ne (fun hu => cl146 a0 p12 hu)
    cl347 p8 p13
  have cl712 : col 36 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl695 hu)
    let p1 := fun hu => cl255 hu a0
    let p2 := fun hu => cl637 hu
    let p3 := of_not_ne (fun hu => cl34 p1 hu p2)
    let p4 := fun hu => cl253 p3 hu
    let p5 := fun hu => cl697 hu
    let p6 := fun hu => cl696 hu
    let p7 := fun hu => cl214 hu p3
    let p8 := of_not_ne (fun hu => cl598 p5 hu p6 p7)
    let p9 := fun hu => cl314 p8 hu
    let p10 := of_not_ne (fun hu => cl98 hu p4 p9)
    let p11 := fun hu => cl363 p10 hu
    let p12 := fun hu => cl640 hu
    let p13 := of_not_ne (fun hu => cl138 p11 hu p12)
    let p14 := fun hu => cl304 hu p13
    let p15 := fun hu => cl397 hu
    let p16 := fun hu => cl311 p8 hu
    let p17 := of_not_ne (fun hu => cl94 p15 hu p16)
    let p18 := of_not_ne (fun hu => cl408 p0 p14 p4 p7 hu p17)
    let p19 := fun hu => cl702 hu
    let p20 := fun hu => cl570 hu p19 p9
    let p21 := fun hu => cl360 p10 hu
    let p22 := of_not_ne (fun hu => cl122 p21 p20 hu)
    let p23 := fun hu => cl302 hu p22
    cl546 p18 p20 p23
  have cl713 : col 37 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl712 hu
    let p1 := of_not_ne (fun hu => cl695 hu)
    let p2 := of_not_ne (fun hu => cl711 p0 hu a0)
    let p3 := fun hu => cl184 p2 hu
    let p4 := fun hu => cl640 hu
    let p5 := of_not_ne (fun hu => cl138 hu p3 p4)
    let p6 := fun hu => cl7 hu p2
    let p7 := fun hu => cl496 hu p6 p1
    let p8 := of_not_ne (fun hu => cl710 hu p0 p7 a0)
    let p9 := of_not_ne (fun hu => cl583 p1 hu p5 p8)
    let p10 := fun hu => cl268 p9 hu
    let p11 := of_not_ne (fun hu => cl146 p0 p10 hu)
    let p12 := fun hu => cl588 p11 hu p8
    let p13 := of_not_ne (fun hu => cl150 hu p12 a0)
    let p14 := fun hu => cl394 hu
    let p15 := fun hu => cl178 p2 hu
    let p16 := of_not_ne (fun hu => cl102 hu p15 p7)
    let p17 := fun hu => cl704 hu
    let p18 := of_not_ne (fun hu => cl490 p16 hu p17)
    let p19 := fun hu => cl284 hu p18
    let p20 := of_not_ne (fun hu => cl46 p14 hu p19)
    let p21 := fun hu => cl205 hu p20
    let p22 := fun hu => cl169 p8 hu
    let p23 := fun hu => cl347 hu p11
    let p24 := of_not_ne (fun hu => cl86 hu p22 p23)
    let p25 := fun hu => cl342 p24 hu
    let p26 := fun hu => cl172 p8 hu
    let p27 := fun hu => cl534 hu p25 p26
    cl548 p13 p21 p27
  have cl716 : col 2 = 2 → False := fun a0 =>
    let p0 := fun hu => cl194 a0 hu
    cl713 p0
  have cl718 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl293 a0 hu
    cl713 p0
  have cl722 : col 38 = 2 → False := fun a0 =>
    let p0 := fun hu => cl389 hu a0
    cl713 p0
  have cl724 : col 13 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl713 hu)
    let p1 := fun hu => cl294 a0 hu
    let p2 := fun hu => cl174 hu a0
    let p3 := of_not_ne (fun hu => cl695 hu)
    let p4 := fun hu => cl496 hu p2 p3
    let p5 := fun hu => cl704 hu
    cl586 p0 p1 p4 p5
  have cl725 : col 13 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl724 hu
    let p1 := fun hu => cl639 hu
    cl54 p0 a0 p1
  have cl727 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl289 a0 hu
    cl725 p0
  have cl729 : col 12 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl727 hu
    let p1 := fun hu => cl718 hu
    cl50 a0 p0 p1
  have cl731 : col 9 = 0 → False := fun a0 =>
    let p0 := fun hu => cl258 a0 hu
    cl729 p0
  have cl732 : col 9 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl731 hu
    let p1 := fun hu => cl638 hu
    cl38 p0 a0 p1
  have cl733 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl187 a0 hu
    cl732 p0
  have cl736 : col 36 = 1 → False := fun a0 =>
    let p0 := fun hu => cl268 hu a0
    cl732 p0
  have cl737 : col 2 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl733 hu
    let p1 := fun hu => cl716 hu
    cl10 a0 p0 p1
  have cl738 : col 36 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl712 hu
    let p1 := fun hu => cl736 hu
    cl146 p0 p1 a0
  have cl739 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl189 hu a0
    cl737 p0
  have cl740 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl338 a0 hu
    cl738 p0
  have cl742 : col 19 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl739 hu
    let p1 := fun hu => cl740 hu
    cl78 p0 a0 p1
  have cl743 : col 38 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl742 hu)
    let p1 := fun hu => cl722 hu
    let p2 := of_not_ne (fun hu => cl154 a0 hu p1)
    cl340 p0 p2
  have cl747 : col 0 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl2 a1 a0 hu)
    let p1 := fun hu => cl164 p0 hu
    cl695 p1
  have cl750 : col 5 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl22 a1 a0 hu)
    let p1 := fun hu => cl197 hu p0
    cl695 p1
  have cl751 : col 8 ≠ 1 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl34 a1 a0 hu)
    let p1 := fun hu => cl257 p0 hu
    let p2 := fun hu => cl242 hu p0
    cl627 p1 p2
  have cl752 : col 10 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl42 hu a1 a0)
    let p1 := fun hu => cl276 p0 hu
    cl743 p1
  have cl758 : col 21 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl86 a0 a1 hu)
    let p1 := fun hu => cl347 p0 hu
    cl738 p1
  have cl763 : col 27 ≠ 0 → col 27 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl110 a0 hu a1)
    let p1 := fun hu => cl334 hu p0
    cl742 p1
  have cl783 : col 10 = 2 → col 27 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl275 a0 hu
    cl763 a1 p0
  have cl789 : col 27 ≠ 0 → col 35 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl534 hu a0 a1
    let p1 := of_not_ne (fun hu => cl752 hu p0)
    cl783 p1 a0
  have cl793 : col 8 = 1 → col 0 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl709 a0 a1 hu)
    cl712 p0
  have cl794 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl169 a0 hu
    let p1 := of_not_ne (fun hu => cl758 hu p0)
    let p2 := fun hu => cl172 a0 hu
    let p3 := of_not_ne (fun hu => cl789 hu p2)
    cl342 p1 p3
  have cl799 : col 21 = 0 → False := fun a0 =>
    let p0 := fun hu => cl168 hu a0
    let p1 := of_not_ne (fun hu => cl747 hu p0)
    cl794 p1
  have cl804 : col 5 = 0 → False := fun a0 =>
    let p0 := fun hu => cl213 a0 hu
    let p1 := of_not_ne (fun hu => cl751 hu p0)
    let p2 := of_not_ne (fun hu => cl793 p1 hu)
    cl794 p2
  have cl808 : col 5 = 1 → False := fun a0 =>
    let p0 := fun hu => cl220 a0 hu
    let p1 := of_not_ne (fun hu => cl758 hu p0)
    cl799 p1
  have cl809 : False := 
    let p0 := fun hu => cl808 hu
    let p1 := fun hu => cl804 hu
    cl750 p0 p1
  exact cl809
