import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27524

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

end PEqualNP.Outside.L_lib_27524

open PEqualNP.Outside.L_lib_27524 in
theorem PEqualNP.Outside.L_lib_27524 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 5), (0, 22), (0, 27), (1, 11), (1, 14), (1, 28), (2, 6), (2, 11), (2, 28), (3, 29), (3, 33), (3, 34), (4, 25), (4, 36), (4, 42), (5, 9), (5, 12), (6, 14), (6, 31), (7, 12), (7, 23), (7, 33), (8, 11), (8, 28), (8, 31), (9, 22), (9, 26), (9, 34), (10, 12), (10, 18), (10, 20), (11, 29), (12, 15), (12, 16), (12, 17), (12, 19), (12, 24), (12, 25), (12, 27), (12, 30), (12, 35), (12, 37), (12, 38), (12, 42), (13, 17), (13, 24), (13, 39), (13, 41), (14, 31), (15, 26), (15, 40), (16, 20), (16, 21), (17, 36), (18, 26), (18, 34), (18, 40), (19, 32), (19, 43), (20, 40), (20, 43), (21, 30), (21, 32), (21, 43), (22, 35), (22, 42), (23, 28), (23, 29), (23, 34), (24, 32), (25, 41), (26, 35), (27, 36), (28, 33), (29, 34), (30, 39), (32, 39), (36, 41), (37, 39), (37, 41), (38, 40), (38, 43)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 29) (col0 34) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 5), (0, 22), (0, 27), (1, 11), (1, 14), (1, 28), (2, 6), (2, 11), (2, 28), (3, 29), (3, 33), (3, 34), (4, 25), (4, 36), (4, 42), (5, 9), (5, 12), (6, 14), (6, 31), (7, 12), (7, 23), (7, 33), (8, 11), (8, 28), (8, 31), (9, 22), (9, 26), (9, 34), (10, 12), (10, 18), (10, 20), (11, 29), (12, 15), (12, 16), (12, 17), (12, 19), (12, 24), (12, 25), (12, 27), (12, 30), (12, 35), (12, 37), (12, 38), (12, 42), (13, 17), (13, 24), (13, 39), (13, 41), (14, 31), (15, 26), (15, 40), (16, 20), (16, 21), (17, 36), (18, 26), (18, 34), (18, 40), (19, 32), (19, 43), (20, 40), (20, 43), (21, 30), (21, 32), (21, 43), (22, 35), (22, 42), (23, 28), (23, 29), (23, 34), (24, 32), (25, 41), (26, 35), (27, 36), (28, 33), (29, 34), (30, 39), (32, 39), (36, 41), (37, 39), (37, 41), (38, 40), (38, 43)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 29) (col0 34) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 29 = 0 := perm_left (col0 29) (col0 34)
  have cv0 : col 34 = 1 := perm_right (col0 29) (col0 34) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨e76, h⟩ := peel h
  have ⟨e77, h⟩ := peel h
  have ⟨e78, h⟩ := peel h
  have ⟨e79, h⟩ := peel h
  have ⟨e80, h⟩ := peel h
  have ⟨e81, h⟩ := peel h
  have e82 := (peel h).1
  have cl0 : col 29 ≠ 0 → False := fun h => h cu0
  have cl1 : col 34 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl19 : col 4 = 0 → col 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl55 : col 13 = 0 → col 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl56 : col 13 = 0 → col 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl57 : col 13 = 1 → col 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl92 : col 22 = 0 → col 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl108 : col 26 = 0 → col 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl161 : col 39 = 1 → col 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl167 : col 41 = 0 → col 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl174 : col 43 ≠ 0 → col 43 ≠ 1 → col 43 ≠ 2 → False := fun h0 h1 h2 => fc (col 43) h0 h1 h2
  have cl178 : col 0 = 0 → col 4 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl180 : col 0 = 2 → col 4 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl182 : col 0 = 1 → col 5 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl184 : col 0 = 0 → col 22 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl185 : col 0 = 1 → col 22 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl186 : col 0 = 2 → col 22 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl187 : col 0 = 0 → col 27 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl188 : col 0 = 1 → col 27 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl189 : col 0 = 2 → col 27 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl191 : col 1 = 1 → col 11 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl192 : col 1 = 2 → col 11 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl194 : col 1 = 1 → col 14 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl195 : col 1 = 2 → col 14 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl196 : col 1 = 0 → col 28 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl200 : col 2 = 1 → col 6 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl201 : col 2 = 2 → col 6 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl203 : col 2 = 1 → col 11 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl204 : col 2 = 2 → col 11 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl205 : col 2 = 0 → col 28 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl208 : col 3 = 0 → col 29 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl213 : col 3 = 2 → col 33 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl215 : col 3 = 1 → col 34 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl217 : col 4 = 0 → col 25 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl218 : col 4 = 1 → col 25 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl219 : col 4 = 2 → col 25 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl220 : col 4 = 0 → col 36 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl221 : col 4 = 1 → col 36 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl222 : col 4 = 2 → col 36 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl223 : col 4 = 0 → col 42 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl224 : col 4 = 1 → col 42 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl225 : col 4 = 2 → col 42 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl226 : col 5 = 0 → col 9 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl228 : col 5 = 2 → col 9 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl229 : col 5 = 0 → col 12 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl231 : col 5 = 2 → col 12 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl232 : col 6 = 0 → col 14 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl233 : col 6 = 1 → col 14 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl234 : col 6 = 2 → col 14 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl235 : col 6 = 0 → col 31 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl236 : col 6 = 1 → col 31 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl237 : col 6 = 2 → col 31 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl239 : col 7 = 1 → col 12 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl243 : col 7 = 2 → col 23 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl244 : col 7 = 0 → col 33 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl248 : col 8 = 1 → col 11 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl249 : col 8 = 2 → col 11 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl250 : col 8 = 0 → col 28 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl254 : col 8 = 1 → col 31 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl255 : col 8 = 2 → col 31 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl256 : col 9 = 0 → col 22 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl258 : col 9 = 2 → col 22 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl259 : col 9 = 0 → col 26 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl261 : col 9 = 2 → col 26 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl263 : col 9 = 1 → col 34 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl265 : col 10 = 0 → col 12 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl267 : col 10 = 2 → col 12 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl268 : col 10 = 0 → col 18 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl270 : col 10 = 2 → col 18 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl271 : col 10 = 0 → col 20 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl272 : col 10 = 1 → col 20 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl274 : col 11 = 0 → col 29 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl277 : col 12 = 0 → col 15 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl279 : col 12 = 2 → col 15 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl280 : col 12 = 0 → col 16 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl282 : col 12 = 2 → col 16 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl283 : col 12 = 0 → col 17 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl285 : col 12 = 2 → col 17 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl286 : col 12 = 0 → col 19 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl287 : col 12 = 1 → col 19 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl288 : col 12 = 2 → col 19 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl289 : col 12 = 0 → col 24 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl290 : col 12 = 1 → col 24 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl291 : col 12 = 2 → col 24 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl292 : col 12 = 0 → col 25 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl294 : col 12 = 2 → col 25 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl295 : col 12 = 0 → col 27 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl297 : col 12 = 2 → col 27 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl298 : col 12 = 0 → col 30 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl300 : col 12 = 2 → col 30 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl301 : col 12 = 0 → col 35 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl303 : col 12 = 2 → col 35 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl304 : col 12 = 0 → col 37 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl305 : col 12 = 1 → col 37 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl306 : col 12 = 2 → col 37 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl307 : col 12 = 0 → col 38 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl309 : col 12 = 2 → col 38 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl310 : col 12 = 0 → col 42 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl312 : col 12 = 2 → col 42 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl313 : col 13 = 0 → col 17 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl314 : col 13 = 1 → col 17 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl315 : col 13 = 2 → col 17 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl316 : col 13 = 0 → col 24 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl317 : col 13 = 1 → col 24 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl318 : col 13 = 2 → col 24 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl319 : col 13 = 0 → col 39 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl320 : col 13 = 1 → col 39 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl321 : col 13 = 2 → col 39 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl322 : col 13 = 0 → col 41 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl323 : col 13 = 1 → col 41 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl324 : col 13 = 2 → col 41 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl325 : col 14 = 0 → col 31 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl326 : col 14 = 1 → col 31 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl327 : col 14 = 2 → col 31 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl328 : col 15 = 0 → col 26 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl329 : col 15 = 1 → col 26 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl330 : col 15 = 2 → col 26 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl331 : col 15 = 0 → col 40 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl332 : col 15 = 1 → col 40 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl333 : col 15 = 2 → col 40 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl334 : col 16 = 0 → col 20 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl335 : col 16 = 1 → col 20 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl336 : col 16 = 2 → col 20 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl337 : col 16 = 0 → col 21 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl338 : col 16 = 1 → col 21 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl339 : col 16 = 2 → col 21 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl340 : col 17 = 0 → col 36 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl341 : col 17 = 1 → col 36 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl342 : col 17 = 2 → col 36 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl343 : col 18 = 0 → col 26 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl345 : col 18 = 2 → col 26 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl347 : col 18 = 1 → col 34 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl349 : col 18 = 0 → col 40 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl351 : col 18 = 2 → col 40 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl352 : col 19 = 0 → col 32 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl353 : col 19 = 1 → col 32 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl354 : col 19 = 2 → col 32 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl355 : col 19 = 0 → col 43 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl356 : col 19 = 1 → col 43 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl357 : col 19 = 2 → col 43 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl358 : col 20 = 0 → col 40 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl359 : col 20 = 1 → col 40 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl360 : col 20 = 2 → col 40 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl361 : col 20 = 0 → col 43 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl362 : col 20 = 1 → col 43 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl363 : col 20 = 2 → col 43 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl364 : col 21 = 0 → col 30 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl365 : col 21 = 1 → col 30 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl366 : col 21 = 2 → col 30 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl367 : col 21 = 0 → col 32 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl368 : col 21 = 1 → col 32 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl369 : col 21 = 2 → col 32 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl370 : col 21 = 0 → col 43 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl371 : col 21 = 1 → col 43 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl372 : col 21 = 2 → col 43 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl373 : col 22 = 0 → col 35 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl374 : col 22 = 1 → col 35 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl375 : col 22 = 2 → col 35 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl376 : col 22 = 0 → col 42 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl377 : col 22 = 1 → col 42 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl378 : col 22 = 2 → col 42 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl381 : col 23 = 2 → col 28 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl382 : col 23 = 0 → col 29 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl386 : col 23 = 1 → col 34 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl388 : col 24 = 0 → col 32 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl389 : col 24 = 1 → col 32 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl390 : col 24 = 2 → col 32 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl391 : col 25 = 0 → col 41 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl392 : col 25 = 1 → col 41 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl393 : col 25 = 2 → col 41 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl394 : col 26 = 0 → col 35 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl395 : col 26 = 1 → col 35 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl396 : col 26 = 2 → col 35 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl397 : col 27 = 0 → col 36 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl398 : col 27 = 1 → col 36 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl399 : col 27 = 2 → col 36 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl401 : col 28 = 1 → col 33 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl406 : col 30 = 0 → col 39 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl407 : col 30 = 1 → col 39 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl408 : col 30 = 2 → col 39 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl409 : col 32 = 0 → col 39 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl410 : col 32 = 1 → col 39 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl411 : col 32 = 2 → col 39 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl412 : col 36 = 0 → col 41 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl413 : col 36 = 1 → col 41 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl414 : col 36 = 2 → col 41 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl415 : col 37 = 0 → col 39 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl416 : col 37 = 1 → col 39 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl417 : col 37 = 2 → col 39 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl418 : col 37 = 0 → col 41 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl419 : col 37 = 1 → col 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl420 : col 37 = 2 → col 41 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl421 : col 38 = 0 → col 40 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl422 : col 38 = 1 → col 40 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl423 : col 38 = 2 → col 40 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl424 : col 38 = 0 → col 43 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl425 : col 38 = 1 → col 43 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl426 : col 38 = 2 → col 43 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl431 : col 3 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl208 a0 p0
  have cl432 : col 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl215 a0 p0
  have cl433 : col 3 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl432 hu
    cl14 p0 p1 a0
  have cl434 : col 33 = 2 → False := fun a0 =>
    let p0 := fun hu => cl213 hu a0
    cl433 p0
  have cl435 : col 9 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl263 a0 p0
  have cl436 : col 11 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl274 a0 p0
  have cl437 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl347 a0 p0
  have cl438 : col 23 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl382 a0 p0
  have cl439 : col 23 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl386 a0 p0
  have cl440 : col 23 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl439 hu
    cl94 p0 p1 a0
  have cl441 : col 7 = 2 → False := fun a0 =>
    let p0 := fun hu => cl243 a0 hu
    cl440 p0
  have cl442 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl381 hu a0
    cl440 p0
  have cl443 : col 12 = 0 → col 39 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl298 a0 hu
    let p1 := fun hu => cl408 hu a1
    let p2 := of_not_ne (fun hu => cl122 p0 hu p1)
    let p3 := fun hu => cl365 hu p2
    let p4 := fun hu => cl372 hu a2
    let p5 := of_not_ne (fun hu => cl86 hu p3 p4)
    let p6 := fun hu => cl286 a0 hu
    let p7 := fun hu => cl357 hu a2
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl353 p8 hu
    let p10 := fun hu => cl411 hu a1
    let p11 := of_not_ne (fun hu => cl130 hu p9 p10)
    cl367 p5 p11
  have cl445 : col 32 = 1 → col 37 ≠ 2 → col 39 ≠ 2 → col 12 ≠ 2 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu p0 a4)
    let p2 := fun hu => cl286 hu p1
    let p3 := of_not_ne (fun hu => cl50 p2 hu a3)
    let p4 := fun hu => cl410 a0 hu
    let p5 := of_not_ne (fun hu => cl158 hu p4 a2)
    let p6 := fun hu => cl415 hu p5
    let p7 := of_not_ne (fun hu => cl150 p6 hu a1)
    cl305 p3 p7
  have cl446 : col 19 = 0 → col 32 ≠ 1 → col 37 ≠ 2 → col 13 ≠ 2 → col 39 ≠ 2 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl286 hu a0
    let p1 := of_not_ne (fun hu => cl50 p0 hu a5)
    let p2 := fun hu => cl290 p1 hu
    let p3 := fun hu => cl352 a0 hu
    let p4 := of_not_ne (fun hu => cl130 p3 a1 hu)
    let p5 := fun hu => cl390 hu p4
    let p6 := of_not_ne (fun hu => cl98 hu p2 p5)
    let p7 := fun hu => cl316 hu p6
    let p8 := of_not_ne (fun hu => cl54 p7 hu a3)
    let p9 := fun hu => cl305 p1 hu
    let p10 := of_not_ne (fun hu => cl150 hu p9 a2)
    let p11 := fun hu => cl415 p10 hu
    let p12 := of_not_ne (fun hu => cl158 p11 hu a4)
    cl320 p8 p12
  have cl447 : col 26 = 2 → col 35 ≠ 0 → col 22 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl261 hu a0
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl256 p2 hu
    let p4 := fun hu => cl396 a0 hu
    let p5 := of_not_ne (fun hu => cl142 a1 hu p4)
    let p6 := fun hu => cl374 hu p5
    cl90 p3 p6 a2
  have cl448 : col 41 = 2 → col 39 ≠ 2 → col 12 ≠ 2 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl420 hu a0
    let p1 := fun hu => cl445 hu p0 a1 a2 a3
    let p2 := fun hu => cl324 hu a0
    let p3 := fun hu => cl446 hu p1 p0 p2 a1 a2
    let p4 := of_not_ne (fun hu => cl78 p3 hu a3)
    let p5 := fun hu => cl287 hu p4
    let p6 := of_not_ne (fun hu => cl50 hu p5 a2)
    let p7 := fun hu => cl289 p6 hu
    let p8 := fun hu => cl304 p6 hu
    let p9 := of_not_ne (fun hu => cl150 p8 hu p0)
    let p10 := fun hu => cl416 p9 hu
    let p11 := of_not_ne (fun hu => cl158 hu p10 a1)
    let p12 := fun hu => cl319 hu p11
    let p13 := of_not_ne (fun hu => cl54 p12 hu p2)
    let p14 := fun hu => cl317 p13 hu
    let p15 := fun hu => cl409 hu p11
    let p16 := of_not_ne (fun hu => cl130 p15 p1 hu)
    let p17 := fun hu => cl390 hu p16
    cl98 p7 p14 p17
  have cl449 : col 18 = 2 → col 40 ≠ 1 → col 10 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl351 a0 hu
    let p1 := of_not_ne (fun hu => cl162 hu a1 p0)
    let p2 := fun hu => cl358 hu p1
    let p3 := fun hu => cl270 hu a0
    let p4 := of_not_ne (fun hu => cl42 a2 hu p3)
    let p5 := fun hu => cl272 p4 hu
    cl82 p2 p5 a3
  have cl450 : col 12 = 0 → col 22 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl277 a0 hu
    let p1 := fun hu => cl437 hu
    let p2 := fun hu => cl307 a0 hu
    let p3 := fun hu => cl426 hu a2
    let p4 := of_not_ne (fun hu => cl154 p2 hu p3)
    let p5 := fun hu => cl422 p4 hu
    let p6 := fun hu => cl265 hu a0
    let p7 := fun hu => cl363 hu a2
    let p8 := fun hu => cl449 hu p5 p6 p7
    let p9 := of_not_ne (fun hu => cl74 hu p1 p8)
    let p10 := fun hu => cl343 p9 hu
    let p11 := fun hu => cl301 a0 hu
    let p12 := fun hu => cl447 hu p11 a1
    let p13 := of_not_ne (fun hu => cl106 p10 hu p12)
    let p14 := fun hu => cl329 hu p13
    let p15 := fun hu => cl349 p9 hu
    let p16 := of_not_ne (fun hu => cl162 p15 p5 hu)
    let p17 := fun hu => cl333 hu p16
    cl62 p0 p14 p17
  have cl451 : col 31 = 2 → col 28 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl205 hu a1
    let p1 := fun hu => cl436 hu
    let p2 := fun hu => cl250 hu a1
    let p3 := fun hu => cl255 hu a0
    let p4 := of_not_ne (fun hu => cl34 p2 hu p3)
    let p5 := fun hu => cl248 p4 hu
    let p6 := of_not_ne (fun hu => cl46 p1 p5 hu)
    let p7 := fun hu => cl204 hu p6
    let p8 := of_not_ne (fun hu => cl10 p0 hu p7)
    let p9 := fun hu => cl200 p8 hu
    let p10 := fun hu => cl237 hu a0
    let p11 := of_not_ne (fun hu => cl26 hu p9 p10)
    let p12 := fun hu => cl196 hu a1
    let p13 := fun hu => cl192 hu p6
    let p14 := of_not_ne (fun hu => cl6 p12 hu p13)
    let p15 := fun hu => cl194 p14 hu
    let p16 := fun hu => cl327 hu a0
    let p17 := of_not_ne (fun hu => cl58 hu p15 p16)
    cl232 p11 p17
  have cl452 : col 14 = 0 → col 28 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl205 hu a1
    let p1 := fun hu => cl232 hu a0
    let p2 := fun hu => cl325 a0 hu
    let p3 := fun hu => cl451 hu a1
    let p4 := of_not_ne (fun hu => cl126 p2 hu p3)
    let p5 := fun hu => cl236 hu p4
    let p6 := of_not_ne (fun hu => cl26 p1 p5 hu)
    let p7 := fun hu => cl201 hu p6
    let p8 := of_not_ne (fun hu => cl10 p0 hu p7)
    let p9 := fun hu => cl436 hu
    let p10 := fun hu => cl250 hu a1
    let p11 := fun hu => cl254 hu p4
    let p12 := of_not_ne (fun hu => cl34 p10 p11 hu)
    let p13 := fun hu => cl249 p12 hu
    let p14 := of_not_ne (fun hu => cl46 p9 hu p13)
    cl203 p8 p14
  have cl453 : col 14 = 1 → col 28 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl205 hu a1
    let p1 := fun hu => cl436 hu
    let p2 := fun hu => cl196 hu a1
    let p3 := fun hu => cl194 hu a0
    let p4 := of_not_ne (fun hu => cl6 p2 p3 hu)
    let p5 := fun hu => cl192 p4 hu
    let p6 := of_not_ne (fun hu => cl46 p1 hu p5)
    let p7 := fun hu => cl203 hu p6
    let p8 := fun hu => cl326 a0 hu
    let p9 := fun hu => cl451 hu a1
    let p10 := of_not_ne (fun hu => cl126 hu p8 p9)
    let p11 := fun hu => cl235 hu p10
    let p12 := fun hu => cl233 hu a0
    let p13 := of_not_ne (fun hu => cl26 p11 p12 hu)
    let p14 := fun hu => cl201 hu p13
    cl10 p0 p7 p14
  have cl454 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl205 hu a0
    let p1 := fun hu => cl436 hu
    let p2 := fun hu => cl196 hu a0
    let p3 := fun hu => cl452 hu a0
    let p4 := fun hu => cl453 hu a0
    let p5 := of_not_ne (fun hu => cl58 p3 p4 hu)
    let p6 := fun hu => cl195 hu p5
    let p7 := of_not_ne (fun hu => cl6 p2 hu p6)
    let p8 := fun hu => cl191 p7 hu
    let p9 := of_not_ne (fun hu => cl46 p1 p8 hu)
    let p10 := fun hu => cl204 hu p9
    let p11 := of_not_ne (fun hu => cl10 p0 hu p10)
    let p12 := fun hu => cl200 p11 hu
    let p13 := fun hu => cl234 hu p5
    let p14 := of_not_ne (fun hu => cl26 hu p12 p13)
    let p15 := fun hu => cl250 hu a0
    let p16 := fun hu => cl249 hu p9
    let p17 := of_not_ne (fun hu => cl34 p15 hu p16)
    let p18 := fun hu => cl254 p17 hu
    let p19 := fun hu => cl451 hu a0
    let p20 := of_not_ne (fun hu => cl126 hu p18 p19)
    cl235 p14 p20
  have cl455 : col 28 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl454 hu
    let p1 := fun hu => cl442 hu
    cl114 p0 a0 p1
  have cl459 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl401 hu a0
    cl455 p0
  have cl460 : col 33 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl459 hu
    let p1 := fun hu => cl434 hu
    cl134 a0 p0 p1
  have cl461 : col 7 = 0 → False := fun a0 =>
    let p0 := fun hu => cl244 a0 hu
    cl460 p0
  have cl462 : col 7 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl461 hu
    let p1 := fun hu => cl441 hu
    cl30 p0 a0 p1
  have cl463 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl239 hu a0
    cl462 p0
  have cl465 : col 41 = 0 → col 36 ≠ 1 → col 4 ≠ 0 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl391 hu a0
    let p1 := of_not_ne (fun hu => cl102 p0 hu a3)
    let p2 := fun hu => cl218 hu p1
    let p3 := fun hu => cl412 hu a0
    let p4 := of_not_ne (fun hu => cl146 p3 a1 hu)
    let p5 := fun hu => cl222 hu p4
    cl18 a2 p2 p5
  have cl466 : col 39 = 0 → col 0 = 0 → col 12 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl187 a1 hu
    let p1 := fun hu => cl297 a2 hu
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl398 p2 hu
    let p4 := fun hu => cl178 a1 hu
    let p5 := fun hu => cl294 a2 hu
    let p6 := fun hu => cl465 hu p3 p4 p5
    let p7 := fun hu => cl415 hu a0
    let p8 := fun hu => cl306 a2 hu
    let p9 := of_not_ne (fun hu => cl150 p7 hu p8)
    let p10 := fun hu => cl419 p9 hu
    let p11 := of_not_ne (fun hu => cl166 p6 p10 hu)
    let p12 := fun hu => cl414 hu p11
    let p13 := of_not_ne (fun hu => cl146 hu p3 p12)
    let p14 := fun hu => cl340 hu p13
    let p15 := fun hu => cl319 hu a0
    let p16 := fun hu => cl324 hu p11
    let p17 := of_not_ne (fun hu => cl54 p15 hu p16)
    let p18 := fun hu => cl314 p17 hu
    let p19 := fun hu => cl285 a2 hu
    cl70 p14 p18 p19
  have cl467 : col 0 = 0 → col 21 = 0 → col 12 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl367 a1 hu
    let p1 := fun hu => cl466 hu a0 a2
    let p2 := fun hu => cl364 a1 hu
    let p3 := fun hu => cl300 a2 hu
    let p4 := of_not_ne (fun hu => cl122 p2 hu p3)
    let p5 := fun hu => cl407 p4 hu
    let p6 := of_not_ne (fun hu => cl158 p1 p5 hu)
    let p7 := fun hu => cl411 hu p6
    let p8 := of_not_ne (fun hu => cl130 p0 hu p7)
    let p9 := fun hu => cl389 hu p8
    let p10 := fun hu => cl291 a2 hu
    let p11 := of_not_ne (fun hu => cl98 hu p9 p10)
    let p12 := fun hu => cl316 hu p11
    let p13 := fun hu => cl321 hu p6
    let p14 := of_not_ne (fun hu => cl54 p12 hu p13)
    let p15 := fun hu => cl314 p14 hu
    let p16 := fun hu => cl285 a2 hu
    let p17 := of_not_ne (fun hu => cl70 hu p15 p16)
    let p18 := fun hu => cl340 p17 hu
    let p19 := fun hu => cl187 a0 hu
    let p20 := fun hu => cl297 a2 hu
    let p21 := of_not_ne (fun hu => cl110 p19 hu p20)
    let p22 := fun hu => cl398 p21 hu
    let p23 := fun hu => cl178 a0 hu
    let p24 := fun hu => cl294 a2 hu
    let p25 := fun hu => cl465 hu p22 p23 p24
    let p26 := fun hu => cl323 p14 hu
    let p27 := of_not_ne (fun hu => cl166 p25 p26 hu)
    let p28 := fun hu => cl414 hu p27
    cl146 p18 p22 p28
  have cl468 : col 13 = 0 → col 39 ≠ 1 → col 32 ≠ 0 → col 24 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl316 a0 hu
    let p1 := of_not_ne (fun hu => cl98 p0 hu a3)
    let p2 := fun hu => cl389 p1 hu
    let p3 := fun hu => cl319 a0 hu
    let p4 := of_not_ne (fun hu => cl158 p3 a1 hu)
    let p5 := fun hu => cl411 hu p4
    cl130 a2 p2 p5
  have cl469 : col 0 = 2 → col 4 ≠ 1 → col 26 ≠ 0 → col 12 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl180 a0 hu
    let p1 := of_not_ne (fun hu => cl18 hu a1 p0)
    let p2 := fun hu => cl223 p1 hu
    let p3 := fun hu => cl312 a3 hu
    let p4 := of_not_ne (fun hu => cl170 p2 hu p3)
    let p5 := fun hu => cl377 hu p4
    let p6 := fun hu => cl186 a0 hu
    let p7 := of_not_ne (fun hu => cl90 hu p5 p6)
    let p8 := fun hu => cl373 p7 hu
    let p9 := fun hu => cl447 hu p8 p6
    let p10 := of_not_ne (fun hu => cl106 a2 hu p9)
    let p11 := fun hu => cl303 a3 hu
    let p12 := of_not_ne (fun hu => cl142 p8 hu p11)
    cl395 p10 p12
  have cl470 : col 0 = 1 → col 26 ≠ 0 → col 12 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl185 a0 hu
    let p1 := fun hu => cl182 a0 hu
    let p2 := fun hu => cl231 hu a2
    let p3 := of_not_ne (fun hu => cl22 hu p1 p2)
    let p4 := fun hu => cl226 p3 hu
    let p5 := fun hu => cl435 hu
    let p6 := of_not_ne (fun hu => cl38 p4 p5 hu)
    let p7 := fun hu => cl258 p6 hu
    let p8 := of_not_ne (fun hu => cl90 hu p0 p7)
    let p9 := fun hu => cl373 p8 hu
    let p10 := fun hu => cl261 p6 hu
    let p11 := of_not_ne (fun hu => cl106 a1 hu p10)
    let p12 := fun hu => cl395 p11 hu
    let p13 := fun hu => cl303 a2 hu
    cl142 p9 p12 p13
  have cl471 : col 13 = 1 → col 41 ≠ 0 → col 36 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl314 a0 hu
    let p1 := of_not_ne (fun hu => cl70 hu p0 a3)
    let p2 := fun hu => cl340 p1 hu
    let p3 := fun hu => cl323 a0 hu
    let p4 := of_not_ne (fun hu => cl166 a1 p3 hu)
    let p5 := fun hu => cl414 hu p4
    cl146 p2 a2 p5
  have cl472 : col 18 = 0 → col 12 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl268 hu a0
    let p1 := fun hu => cl267 hu a1
    let p2 := of_not_ne (fun hu => cl42 p0 hu p1)
    let p3 := fun hu => cl272 p2 hu
    let p4 := fun hu => cl363 hu a2
    let p5 := of_not_ne (fun hu => cl82 hu p3 p4)
    let p6 := fun hu => cl334 hu p5
    let p7 := fun hu => cl282 a1 hu
    let p8 := of_not_ne (fun hu => cl66 p6 hu p7)
    let p9 := fun hu => cl338 p8 hu
    let p10 := fun hu => cl372 hu a2
    let p11 := of_not_ne (fun hu => cl86 hu p9 p10)
    let p12 := fun hu => cl364 p11 hu
    let p13 := fun hu => cl300 a1 hu
    let p14 := of_not_ne (fun hu => cl122 p12 hu p13)
    let p15 := fun hu => cl407 p14 hu
    let p16 := fun hu => cl367 p11 hu
    let p17 := fun hu => cl291 a1 hu
    let p18 := fun hu => cl468 hu p15 p16 p17
    let p19 := fun hu => cl467 hu p11 a1
    let p20 := fun hu => cl343 a0 hu
    let p21 := fun hu => cl470 hu p20 a1
    let p22 := of_not_ne (fun hu => cl2 p19 p21 hu)
    let p23 := of_not_ne (fun hu => cl469 p22 hu p20 a1)
    let p24 := fun hu => cl221 p23 hu
    let p25 := fun hu => cl19 hu p23
    let p26 := fun hu => cl294 a1 hu
    let p27 := fun hu => cl465 hu p24 p25 p26
    let p28 := fun hu => cl285 a1 hu
    let p29 := fun hu => cl471 hu p27 p24 p28
    let p30 := of_not_ne (fun hu => cl54 p18 p29 hu)
    let p31 := fun hu => cl321 p30 hu
    let p32 := of_not_ne (fun hu => cl158 hu p15 p31)
    let p33 := fun hu => cl415 hu p32
    let p34 := fun hu => cl324 p30 hu
    let p35 := of_not_ne (fun hu => cl166 p27 hu p34)
    let p36 := fun hu => cl419 hu p35
    let p37 := fun hu => cl306 a1 hu
    cl150 p33 p36 p37
  have cl473 : col 26 = 0 → col 22 ≠ 0 → col 35 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl394 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 hu a2)
    let p2 := fun hu => cl374 hu p1
    let p3 := fun hu => cl259 hu a0
    let p4 := fun hu => cl435 hu
    let p5 := of_not_ne (fun hu => cl38 p3 p4 hu)
    let p6 := fun hu => cl258 p5 hu
    cl90 a1 p2 p6
  have cl474 : col 21 = 0 → col 13 ≠ 1 → col 41 ≠ 0 → col 12 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl364 a0 hu
    let p1 := fun hu => cl300 a3 hu
    let p2 := of_not_ne (fun hu => cl122 p0 hu p1)
    let p3 := fun hu => cl407 p2 hu
    let p4 := fun hu => cl367 a0 hu
    let p5 := fun hu => cl291 a3 hu
    let p6 := fun hu => cl468 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => cl54 p6 a1 hu)
    let p8 := fun hu => cl321 p7 hu
    let p9 := of_not_ne (fun hu => cl158 hu p3 p8)
    let p10 := fun hu => cl415 hu p9
    let p11 := fun hu => cl324 p7 hu
    let p12 := of_not_ne (fun hu => cl166 a2 hu p11)
    let p13 := fun hu => cl419 hu p12
    let p14 := fun hu => cl306 a3 hu
    cl150 p10 p13 p14
  have cl475 : col 4 ≠ 0 → col 36 ≠ 1 → col 12 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl294 a2 hu
    let p1 := fun hu => cl465 hu a1 a0 p0
    let p2 := fun hu => cl285 a2 hu
    let p3 := fun hu => cl471 hu p1 a1 p2
    let p4 := fun hu => cl474 hu p3 p1 a2
    let p5 := fun hu => cl372 hu a3
    let p6 := of_not_ne (fun hu => cl86 p4 hu p5)
    let p7 := fun hu => cl338 hu p6
    let p8 := fun hu => cl282 a2 hu
    let p9 := of_not_ne (fun hu => cl66 hu p7 p8)
    let p10 := fun hu => cl334 p9 hu
    let p11 := fun hu => cl363 hu a3
    let p12 := of_not_ne (fun hu => cl82 p10 hu p11)
    let p13 := fun hu => cl359 p12 hu
    let p14 := fun hu => cl472 hu a2 a3
    let p15 := fun hu => cl437 hu
    let p16 := of_not_ne (fun hu => cl74 p14 p15 hu)
    let p17 := fun hu => cl351 p16 hu
    let p18 := of_not_ne (fun hu => cl162 hu p13 p17)
    let p19 := fun hu => cl331 hu p18
    let p20 := fun hu => cl279 a2 hu
    let p21 := of_not_ne (fun hu => cl62 p19 hu p20)
    let p22 := fun hu => cl329 p21 hu
    let p23 := fun hu => cl345 p16 hu
    let p24 := of_not_ne (fun hu => cl106 hu p22 p23)
    let p25 := fun hu => cl303 a2 hu
    let p26 := of_not_ne (fun hu => cl473 p24 hu p25)
    let p27 := fun hu => cl376 p26 hu
    let p28 := fun hu => cl312 a2 hu
    let p29 := of_not_ne (fun hu => cl170 p27 hu p28)
    let p30 := fun hu => cl224 hu p29
    let p31 := of_not_ne (fun hu => cl18 a0 p30 hu)
    let p32 := fun hu => cl222 p31 hu
    let p33 := of_not_ne (fun hu => cl146 hu a1 p32)
    let p34 := fun hu => cl397 hu p33
    let p35 := fun hu => cl184 hu p26
    let p36 := fun hu => cl180 hu p31
    let p37 := of_not_ne (fun hu => cl2 p35 hu p36)
    let p38 := fun hu => cl188 p37 hu
    let p39 := fun hu => cl297 a2 hu
    cl110 p34 p38 p39
  have cl476 : col 26 ≠ 0 → col 4 = 0 → col 12 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl178 hu a1
    let p1 := fun hu => cl470 hu a0 a2
    let p2 := fun hu => cl19 a1 hu
    let p3 := fun hu => cl469 hu p2 a0 a2
    cl2 p0 p1 p3
  have cl477 : col 36 ≠ 1 → col 12 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl472 hu a1 a2
    let p1 := fun hu => cl437 hu
    let p2 := of_not_ne (fun hu => cl74 p0 p1 hu)
    let p3 := of_not_ne (fun hu => cl475 hu a0 a1 a2)
    let p4 := of_not_ne (fun hu => cl476 hu p3 a1)
    let p5 := fun hu => cl328 hu p4
    let p6 := fun hu => cl279 a1 hu
    let p7 := of_not_ne (fun hu => cl62 p5 hu p6)
    let p8 := fun hu => cl332 p7 hu
    let p9 := fun hu => cl363 hu a2
    let p10 := of_not_ne (fun hu => cl449 p2 p8 hu p9)
    let p11 := fun hu => cl271 p10 hu
    let p12 := of_not_ne (fun hu => cl82 p11 hu p9)
    let p13 := fun hu => cl335 hu p12
    let p14 := fun hu => cl282 a1 hu
    let p15 := of_not_ne (fun hu => cl66 hu p13 p14)
    let p16 := fun hu => cl337 p15 hu
    let p17 := fun hu => cl372 hu a2
    let p18 := of_not_ne (fun hu => cl86 p16 hu p17)
    let p19 := fun hu => cl368 p18 hu
    let p20 := fun hu => cl365 p18 hu
    let p21 := fun hu => cl300 a1 hu
    let p22 := of_not_ne (fun hu => cl122 hu p20 p21)
    let p23 := fun hu => cl406 p22 hu
    let p24 := fun hu => cl217 p3 hu
    let p25 := fun hu => cl294 a1 hu
    let p26 := of_not_ne (fun hu => cl102 p24 hu p25)
    let p27 := fun hu => cl392 p26 hu
    let p28 := fun hu => cl220 p3 hu
    let p29 := of_not_ne (fun hu => cl146 p28 a0 hu)
    let p30 := fun hu => cl414 p29 hu
    let p31 := of_not_ne (fun hu => cl166 hu p27 p30)
    let p32 := fun hu => cl418 hu p31
    let p33 := fun hu => cl306 a1 hu
    let p34 := of_not_ne (fun hu => cl150 p32 hu p33)
    let p35 := fun hu => cl416 p34 hu
    let p36 := of_not_ne (fun hu => cl158 p23 p35 hu)
    let p37 := fun hu => cl411 hu p36
    let p38 := of_not_ne (fun hu => cl130 hu p19 p37)
    let p39 := fun hu => cl388 hu p38
    let p40 := fun hu => cl322 hu p31
    let p41 := fun hu => cl321 hu p36
    let p42 := of_not_ne (fun hu => cl54 p40 hu p41)
    let p43 := fun hu => cl317 p42 hu
    let p44 := fun hu => cl291 a1 hu
    cl98 p39 p43 p44
  have cl478 : col 13 = 1 → col 39 ≠ 0 → col 32 ≠ 1 → col 24 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl317 a0 hu
    let p1 := of_not_ne (fun hu => cl98 hu p0 a3)
    let p2 := fun hu => cl388 p1 hu
    let p3 := fun hu => cl320 a0 hu
    let p4 := of_not_ne (fun hu => cl158 a1 p3 hu)
    let p5 := fun hu => cl411 hu p4
    cl130 p2 a2 p5
  have cl479 : col 21 = 1 → col 13 ≠ 0 → col 41 ≠ 1 → col 37 ≠ 2 → col 30 ≠ 2 → col 24 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl365 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a4)
    let p2 := fun hu => cl406 p1 hu
    let p3 := fun hu => cl368 a0 hu
    let p4 := fun hu => cl478 hu p2 p3 a5
    let p5 := of_not_ne (fun hu => cl54 a1 p4 hu)
    let p6 := fun hu => cl324 p5 hu
    let p7 := of_not_ne (fun hu => cl166 hu a2 p6)
    let p8 := fun hu => cl418 hu p7
    let p9 := fun hu => cl321 p5 hu
    let p10 := of_not_ne (fun hu => cl158 p2 hu p9)
    let p11 := fun hu => cl416 hu p10
    cl150 p8 p11 a3
  have cl480 : col 12 = 2 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl477 hu a0 a1)
    let p1 := fun hu => cl398 hu p0
    let p2 := fun hu => cl297 a0 hu
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl187 hu p3
    let p5 := fun hu => cl472 hu a0 a1
    let p6 := fun hu => cl437 hu
    let p7 := of_not_ne (fun hu => cl74 p5 p6 hu)
    let p8 := fun hu => cl341 hu p0
    let p9 := fun hu => cl285 a0 hu
    let p10 := of_not_ne (fun hu => cl70 hu p8 p9)
    let p11 := fun hu => cl313 hu p10
    let p12 := fun hu => cl413 p0 hu
    let p13 := fun hu => cl306 a0 hu
    let p14 := fun hu => cl300 a0 hu
    let p15 := fun hu => cl291 a0 hu
    let p16 := fun hu => cl479 hu p11 p12 p13 p14 p15
    let p17 := fun hu => cl372 hu a1
    let p18 := of_not_ne (fun hu => cl86 hu p16 p17)
    let p19 := fun hu => cl337 hu p18
    let p20 := fun hu => cl282 a0 hu
    let p21 := of_not_ne (fun hu => cl66 p19 hu p20)
    let p22 := fun hu => cl335 p21 hu
    let p23 := fun hu => cl363 hu a1
    let p24 := of_not_ne (fun hu => cl82 hu p22 p23)
    let p25 := fun hu => cl271 hu p24
    let p26 := of_not_ne (fun hu => cl449 p7 hu p25 p23)
    let p27 := fun hu => cl332 hu p26
    let p28 := fun hu => cl279 a0 hu
    let p29 := of_not_ne (fun hu => cl62 hu p27 p28)
    let p30 := fun hu => cl328 p29 hu
    let p31 := fun hu => cl470 hu p30 a0
    let p32 := fun hu => cl221 hu p0
    let p33 := fun hu => cl469 hu p32 p30 a0
    cl2 p4 p31 p33
  have cl481 : col 36 = 1 → col 13 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl413 a0 hu
    let p1 := fun hu => cl463 hu
    let p2 := fun hu => cl480 hu a2
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl443 p3 hu a2
    let p5 := fun hu => cl357 hu a2
    let p6 := fun hu => cl448 hu p4 p2 p5
    let p7 := of_not_ne (fun hu => cl166 hu p0 p6)
    let p8 := fun hu => cl322 hu p7
    let p9 := fun hu => cl283 p3 hu
    let p10 := fun hu => cl341 hu a0
    let p11 := of_not_ne (fun hu => cl70 p9 p10 hu)
    let p12 := fun hu => cl315 hu p11
    cl54 p8 a1 p12
  have cl482 : col 36 = 2 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl463 hu
    let p1 := fun hu => cl480 hu a1
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl295 p2 hu
    let p4 := fun hu => cl399 hu a0
    let p5 := of_not_ne (fun hu => cl110 p3 hu p4)
    let p6 := fun hu => cl188 hu p5
    let p7 := of_not_ne (fun hu => cl450 p2 hu a1)
    let p8 := fun hu => cl186 hu p7
    let p9 := of_not_ne (fun hu => cl2 hu p6 p8)
    let p10 := fun hu => cl178 p9 hu
    let p11 := fun hu => cl310 p2 hu
    let p12 := fun hu => cl378 p7 hu
    let p13 := of_not_ne (fun hu => cl170 p11 hu p12)
    let p14 := fun hu => cl224 hu p13
    let p15 := fun hu => cl222 hu a0
    cl18 p10 p14 p15
  have cl483 : col 36 = 0 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl220 hu a0
    let p1 := fun hu => cl463 hu
    let p2 := fun hu => cl480 hu a1
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl310 p3 hu
    let p5 := of_not_ne (fun hu => cl450 p3 hu a1)
    let p6 := fun hu => cl378 p5 hu
    let p7 := of_not_ne (fun hu => cl170 p4 hu p6)
    let p8 := fun hu => cl224 hu p7
    let p9 := fun hu => cl292 p3 hu
    let p10 := fun hu => cl412 a0 hu
    let p11 := fun hu => cl443 p3 hu a1
    let p12 := fun hu => cl357 hu a1
    let p13 := fun hu => cl448 hu p11 p2 p12
    let p14 := of_not_ne (fun hu => cl166 p10 hu p13)
    let p15 := fun hu => cl392 hu p14
    let p16 := of_not_ne (fun hu => cl102 p9 p15 hu)
    let p17 := fun hu => cl219 hu p16
    cl18 p0 p8 p17
  have cl484 : col 43 = 2 → False := fun a0 =>
    let p0 := fun hu => cl483 hu a0
    let p1 := fun hu => cl482 hu a0
    let p2 := of_not_ne (fun hu => cl146 p0 hu p1)
    let p3 := of_not_ne (fun hu => cl481 p2 hu a0)
    let p4 := fun hu => cl320 p3 hu
    let p5 := fun hu => cl463 hu
    let p6 := fun hu => cl480 hu a0
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl443 p7 hu a0
    let p9 := of_not_ne (fun hu => cl158 hu p4 p8)
    let p10 := fun hu => cl409 hu p9
    let p11 := fun hu => cl286 p7 hu
    let p12 := fun hu => cl357 hu a0
    let p13 := of_not_ne (fun hu => cl78 p11 hu p12)
    let p14 := fun hu => cl353 p13 hu
    let p15 := fun hu => cl289 p7 hu
    let p16 := fun hu => cl317 p3 hu
    let p17 := of_not_ne (fun hu => cl98 p15 p16 hu)
    let p18 := fun hu => cl390 p17 hu
    cl130 p10 p14 p18
  have cl485 : col 12 = 0 → col 0 = 1 → col 13 ≠ 0 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl307 a0 hu
    let p1 := fun hu => cl437 hu
    let p2 := fun hu => cl435 hu
    let p3 := fun hu => cl229 hu a0
    let p4 := fun hu => cl182 a1 hu
    let p5 := of_not_ne (fun hu => cl22 p3 p4 hu)
    let p6 := fun hu => cl228 p5 hu
    let p7 := of_not_ne (fun hu => cl38 hu p2 p6)
    let p8 := fun hu => cl259 p7 hu
    let p9 := fun hu => cl301 a0 hu
    let p10 := fun hu => cl256 p7 hu
    let p11 := fun hu => cl185 a1 hu
    let p12 := of_not_ne (fun hu => cl90 p10 p11 hu)
    let p13 := fun hu => cl375 p12 hu
    let p14 := of_not_ne (fun hu => cl142 p9 hu p13)
    let p15 := fun hu => cl395 hu p14
    let p16 := of_not_ne (fun hu => cl106 p8 p15 hu)
    let p17 := fun hu => cl345 hu p16
    let p18 := of_not_ne (fun hu => cl74 hu p1 p17)
    let p19 := fun hu => cl349 p18 hu
    let p20 := fun hu => cl277 a0 hu
    let p21 := fun hu => cl330 hu p16
    let p22 := of_not_ne (fun hu => cl62 p20 hu p21)
    let p23 := fun hu => cl332 p22 hu
    let p24 := of_not_ne (fun hu => cl162 p19 p23 hu)
    let p25 := fun hu => cl423 hu p24
    let p26 := of_not_ne (fun hu => cl154 p0 hu p25)
    let p27 := fun hu => cl425 p26 hu
    let p28 := fun hu => cl484 hu
    let p29 := of_not_ne (fun hu => cl174 hu p27 p28)
    let p30 := fun hu => cl370 hu p29
    let p31 := fun hu => cl280 a0 hu
    let p32 := fun hu => cl361 hu p29
    let p33 := fun hu => cl360 hu p24
    let p34 := of_not_ne (fun hu => cl82 p32 hu p33)
    let p35 := fun hu => cl335 hu p34
    let p36 := of_not_ne (fun hu => cl66 p31 p35 hu)
    let p37 := fun hu => cl339 p36 hu
    let p38 := of_not_ne (fun hu => cl86 p30 hu p37)
    let p39 := fun hu => cl368 p38 hu
    let p40 := fun hu => cl289 a0 hu
    let p41 := fun hu => cl283 a0 hu
    let p42 := of_not_ne (fun hu => cl70 p41 a3 hu)
    let p43 := fun hu => cl315 hu p42
    let p44 := of_not_ne (fun hu => cl54 a2 hu p43)
    let p45 := fun hu => cl317 p44 hu
    let p46 := of_not_ne (fun hu => cl98 p40 p45 hu)
    let p47 := fun hu => cl390 p46 hu
    let p48 := of_not_ne (fun hu => cl130 hu p39 p47)
    let p49 := fun hu => cl409 p48 hu
    let p50 := fun hu => cl320 p44 hu
    let p51 := fun hu => cl298 a0 hu
    let p52 := fun hu => cl365 p38 hu
    let p53 := of_not_ne (fun hu => cl122 p51 p52 hu)
    let p54 := fun hu => cl408 p53 hu
    cl158 p49 p50 p54
  have cl486 : col 0 = 1 → col 41 = 0 → col 36 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl322 hu a1
    let p1 := fun hu => cl341 hu a2
    let p2 := fun hu => cl485 hu a0 p0 p1
    let p3 := fun hu => cl463 hu
    let p4 := of_not_ne (fun hu => cl50 p2 p3 hu)
    let p5 := of_not_ne (fun hu => cl470 a0 hu p4)
    let p6 := fun hu => cl328 hu p5
    let p7 := fun hu => cl279 p4 hu
    let p8 := of_not_ne (fun hu => cl62 p6 hu p7)
    let p9 := fun hu => cl332 p8 hu
    let p10 := fun hu => cl343 hu p5
    let p11 := fun hu => cl437 hu
    let p12 := of_not_ne (fun hu => cl74 p10 p11 hu)
    let p13 := fun hu => cl351 p12 hu
    let p14 := of_not_ne (fun hu => cl162 hu p9 p13)
    let p15 := fun hu => cl421 hu p14
    let p16 := fun hu => cl309 p4 hu
    let p17 := of_not_ne (fun hu => cl154 p15 hu p16)
    let p18 := fun hu => cl425 p17 hu
    let p19 := fun hu => cl484 hu
    let p20 := of_not_ne (fun hu => cl174 hu p18 p19)
    let p21 := fun hu => cl355 hu p20
    let p22 := fun hu => cl288 p4 hu
    let p23 := of_not_ne (fun hu => cl78 p21 hu p22)
    let p24 := fun hu => cl353 p23 hu
    let p25 := fun hu => cl370 hu p20
    let p26 := fun hu => cl167 a1 hu
    let p27 := fun hu => cl306 p4 hu
    let p28 := fun hu => cl300 p4 hu
    let p29 := fun hu => cl291 p4 hu
    let p30 := fun hu => cl479 hu p0 p26 p27 p28 p29
    let p31 := of_not_ne (fun hu => cl86 p25 p30 hu)
    let p32 := fun hu => cl369 p31 hu
    let p33 := of_not_ne (fun hu => cl130 hu p24 p32)
    let p34 := fun hu => cl409 p33 hu
    let p35 := fun hu => cl478 hu p34 p24 p29
    let p36 := of_not_ne (fun hu => cl54 p0 p35 hu)
    let p37 := fun hu => cl418 hu a1
    let p38 := of_not_ne (fun hu => cl150 p37 hu p27)
    let p39 := fun hu => cl416 p38 hu
    let p40 := of_not_ne (fun hu => cl158 p34 p39 hu)
    cl321 p36 p40
  have cl487 : col 41 = 0 → col 4 = 2 → col 36 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl463 hu
    let p1 := fun hu => cl486 hu a0 a2
    let p2 := fun hu => cl180 hu a1
    let p3 := of_not_ne (fun hu => cl2 hu p1 p2)
    let p4 := fun hu => cl187 p3 hu
    let p5 := fun hu => cl398 hu a2
    let p6 := of_not_ne (fun hu => cl110 p4 p5 hu)
    let p7 := fun hu => cl297 hu p6
    let p8 := of_not_ne (fun hu => cl50 hu p0 p7)
    let p9 := fun hu => cl307 p8 hu
    let p10 := fun hu => cl437 hu
    let p11 := fun hu => cl184 p3 hu
    let p12 := fun hu => cl310 p8 hu
    let p13 := fun hu => cl225 a1 hu
    let p14 := of_not_ne (fun hu => cl170 p12 hu p13)
    let p15 := fun hu => cl377 hu p14
    let p16 := of_not_ne (fun hu => cl90 p11 p15 hu)
    let p17 := fun hu => cl375 p16 hu
    let p18 := fun hu => cl473 hu p11 p17
    let p19 := fun hu => cl301 p8 hu
    let p20 := of_not_ne (fun hu => cl142 p19 hu p17)
    let p21 := fun hu => cl395 hu p20
    let p22 := of_not_ne (fun hu => cl106 p18 p21 hu)
    let p23 := fun hu => cl345 hu p22
    let p24 := of_not_ne (fun hu => cl74 hu p10 p23)
    let p25 := fun hu => cl349 p24 hu
    let p26 := fun hu => cl277 p8 hu
    let p27 := fun hu => cl330 hu p22
    let p28 := of_not_ne (fun hu => cl62 p26 hu p27)
    let p29 := fun hu => cl332 p28 hu
    let p30 := of_not_ne (fun hu => cl162 p25 p29 hu)
    let p31 := fun hu => cl423 hu p30
    let p32 := of_not_ne (fun hu => cl154 p9 hu p31)
    let p33 := fun hu => cl425 p32 hu
    let p34 := fun hu => cl484 hu
    let p35 := of_not_ne (fun hu => cl174 hu p33 p34)
    let p36 := fun hu => cl370 hu p35
    let p37 := fun hu => cl280 p8 hu
    let p38 := fun hu => cl361 hu p35
    let p39 := fun hu => cl360 hu p30
    let p40 := of_not_ne (fun hu => cl82 p38 hu p39)
    let p41 := fun hu => cl335 hu p40
    let p42 := of_not_ne (fun hu => cl66 p37 p41 hu)
    let p43 := fun hu => cl339 p42 hu
    let p44 := of_not_ne (fun hu => cl86 p36 hu p43)
    let p45 := fun hu => cl368 p44 hu
    let p46 := fun hu => cl289 p8 hu
    let p47 := fun hu => cl322 hu a0
    let p48 := fun hu => cl283 p8 hu
    let p49 := fun hu => cl341 hu a2
    let p50 := of_not_ne (fun hu => cl70 p48 p49 hu)
    let p51 := fun hu => cl315 hu p50
    let p52 := of_not_ne (fun hu => cl54 p47 hu p51)
    let p53 := fun hu => cl317 p52 hu
    let p54 := of_not_ne (fun hu => cl98 p46 p53 hu)
    let p55 := fun hu => cl390 p54 hu
    let p56 := of_not_ne (fun hu => cl130 hu p45 p55)
    let p57 := fun hu => cl409 p56 hu
    let p58 := fun hu => cl320 p52 hu
    let p59 := fun hu => cl298 p8 hu
    let p60 := fun hu => cl365 p44 hu
    let p61 := of_not_ne (fun hu => cl122 p59 p60 hu)
    let p62 := fun hu => cl408 p61 hu
    cl158 p57 p58 p62
  have cl488 : col 0 = 0 → col 41 = 2 → col 42 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl463 hu
    let p1 := fun hu => cl187 a0 hu
    let p2 := of_not_ne (fun hu => cl110 p1 a3 hu)
    let p3 := fun hu => cl297 hu p2
    let p4 := of_not_ne (fun hu => cl50 hu p0 p3)
    let p5 := fun hu => cl304 p4 hu
    let p6 := fun hu => cl420 hu a1
    let p7 := of_not_ne (fun hu => cl150 p5 hu p6)
    let p8 := fun hu => cl416 p7 hu
    let p9 := fun hu => cl298 p4 hu
    let p10 := fun hu => cl307 p4 hu
    let p11 := fun hu => cl437 hu
    let p12 := fun hu => cl184 a0 hu
    let p13 := fun hu => cl310 p4 hu
    let p14 := of_not_ne (fun hu => cl170 p13 hu a2)
    let p15 := fun hu => cl377 hu p14
    let p16 := of_not_ne (fun hu => cl90 p12 p15 hu)
    let p17 := fun hu => cl375 p16 hu
    let p18 := fun hu => cl473 hu p12 p17
    let p19 := fun hu => cl301 p4 hu
    let p20 := of_not_ne (fun hu => cl142 p19 hu p17)
    let p21 := fun hu => cl395 hu p20
    let p22 := of_not_ne (fun hu => cl106 p18 p21 hu)
    let p23 := fun hu => cl345 hu p22
    let p24 := of_not_ne (fun hu => cl74 hu p11 p23)
    let p25 := fun hu => cl349 p24 hu
    let p26 := fun hu => cl277 p4 hu
    let p27 := fun hu => cl330 hu p22
    let p28 := of_not_ne (fun hu => cl62 p26 hu p27)
    let p29 := fun hu => cl332 p28 hu
    let p30 := of_not_ne (fun hu => cl162 p25 p29 hu)
    let p31 := fun hu => cl423 hu p30
    let p32 := of_not_ne (fun hu => cl154 p10 hu p31)
    let p33 := fun hu => cl425 p32 hu
    let p34 := fun hu => cl484 hu
    let p35 := of_not_ne (fun hu => cl174 hu p33 p34)
    let p36 := fun hu => cl370 hu p35
    let p37 := fun hu => cl280 p4 hu
    let p38 := fun hu => cl361 hu p35
    let p39 := fun hu => cl360 hu p30
    let p40 := of_not_ne (fun hu => cl82 p38 hu p39)
    let p41 := fun hu => cl335 hu p40
    let p42 := of_not_ne (fun hu => cl66 p37 p41 hu)
    let p43 := fun hu => cl339 p42 hu
    let p44 := of_not_ne (fun hu => cl86 p36 hu p43)
    let p45 := fun hu => cl365 p44 hu
    let p46 := of_not_ne (fun hu => cl122 p9 p45 hu)
    let p47 := fun hu => cl408 p46 hu
    let p48 := of_not_ne (fun hu => cl158 hu p8 p47)
    let p49 := fun hu => cl409 hu p48
    let p50 := fun hu => cl368 p44 hu
    let p51 := of_not_ne (fun hu => cl448 a1 p47 p3 hu)
    let p52 := fun hu => cl354 p51 hu
    cl130 p49 p50 p52
  have cl489 : col 12 = 0 → col 0 = 1 → col 37 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := fun hu => cl307 a0 hu
    let p2 := fun hu => cl437 hu
    let p3 := fun hu => cl435 hu
    let p4 := fun hu => cl229 hu a0
    let p5 := fun hu => cl182 a1 hu
    let p6 := of_not_ne (fun hu => cl22 p4 p5 hu)
    let p7 := fun hu => cl228 p6 hu
    let p8 := of_not_ne (fun hu => cl38 hu p3 p7)
    let p9 := fun hu => cl259 p8 hu
    let p10 := fun hu => cl301 a0 hu
    let p11 := fun hu => cl256 p8 hu
    let p12 := fun hu => cl185 a1 hu
    let p13 := of_not_ne (fun hu => cl90 p11 p12 hu)
    let p14 := fun hu => cl375 p13 hu
    let p15 := of_not_ne (fun hu => cl142 p10 hu p14)
    let p16 := fun hu => cl395 hu p15
    let p17 := of_not_ne (fun hu => cl106 p9 p16 hu)
    let p18 := fun hu => cl345 hu p17
    let p19 := of_not_ne (fun hu => cl74 hu p2 p18)
    let p20 := fun hu => cl349 p19 hu
    let p21 := fun hu => cl277 a0 hu
    let p22 := fun hu => cl330 hu p17
    let p23 := of_not_ne (fun hu => cl62 p21 hu p22)
    let p24 := fun hu => cl332 p23 hu
    let p25 := of_not_ne (fun hu => cl162 p20 p24 hu)
    let p26 := fun hu => cl423 hu p25
    let p27 := of_not_ne (fun hu => cl154 p1 hu p26)
    let p28 := fun hu => cl425 p27 hu
    let p29 := fun hu => cl484 hu
    let p30 := of_not_ne (fun hu => cl174 hu p28 p29)
    let p31 := fun hu => cl361 hu p30
    let p32 := fun hu => cl360 hu p25
    let p33 := of_not_ne (fun hu => cl82 p31 hu p32)
    let p34 := fun hu => cl335 hu p33
    let p35 := fun hu => cl370 hu p30
    let p36 := fun hu => cl298 a0 hu
    let p37 := of_not_ne (fun hu => cl485 a0 a1 hu a3)
    let p38 := fun hu => cl319 p37 hu
    let p39 := fun hu => cl304 a0 hu
    let p40 := of_not_ne (fun hu => cl150 p39 hu a2)
    let p41 := fun hu => cl416 p40 hu
    let p42 := of_not_ne (fun hu => cl158 p38 p41 hu)
    let p43 := fun hu => cl408 hu p42
    let p44 := of_not_ne (fun hu => cl122 p36 hu p43)
    let p45 := fun hu => cl365 hu p44
    let p46 := of_not_ne (fun hu => cl86 p35 p45 hu)
    let p47 := fun hu => cl339 hu p46
    cl66 p0 p34 p47
  have cl490 : col 4 = 2 → col 36 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl341 hu a1
    let p1 := fun hu => cl487 hu a0 a1
    let p2 := fun hu => cl413 a1 hu
    let p3 := of_not_ne (fun hu => cl166 p1 p2 hu)
    let p4 := fun hu => cl225 a0 hu
    let p5 := fun hu => cl398 hu a1
    let p6 := fun hu => cl488 hu p3 p4 p5
    let p7 := fun hu => cl180 hu a0
    let p8 := of_not_ne (fun hu => cl2 p6 hu p7)
    let p9 := fun hu => cl420 hu p3
    let p10 := fun hu => cl489 hu p8 p9 p0
    let p11 := fun hu => cl463 hu
    let p12 := of_not_ne (fun hu => cl50 p10 p11 hu)
    let p13 := fun hu => cl285 p12 hu
    let p14 := of_not_ne (fun hu => cl70 hu p0 p13)
    let p15 := fun hu => cl313 hu p14
    let p16 := fun hu => cl324 hu p3
    let p17 := of_not_ne (fun hu => cl54 p15 hu p16)
    let p18 := fun hu => cl317 p17 hu
    let p19 := fun hu => cl291 p12 hu
    let p20 := of_not_ne (fun hu => cl98 hu p18 p19)
    let p21 := fun hu => cl388 p20 hu
    let p22 := of_not_ne (fun hu => cl470 p8 hu p12)
    let p23 := fun hu => cl328 hu p22
    let p24 := fun hu => cl279 p12 hu
    let p25 := of_not_ne (fun hu => cl62 p23 hu p24)
    let p26 := fun hu => cl332 p25 hu
    let p27 := fun hu => cl343 hu p22
    let p28 := fun hu => cl437 hu
    let p29 := of_not_ne (fun hu => cl74 p27 p28 hu)
    let p30 := fun hu => cl351 p29 hu
    let p31 := of_not_ne (fun hu => cl162 hu p26 p30)
    let p32 := fun hu => cl421 hu p31
    let p33 := fun hu => cl309 p12 hu
    let p34 := of_not_ne (fun hu => cl154 p32 hu p33)
    let p35 := fun hu => cl425 p34 hu
    let p36 := fun hu => cl484 hu
    let p37 := of_not_ne (fun hu => cl174 hu p35 p36)
    let p38 := fun hu => cl355 hu p37
    let p39 := fun hu => cl288 p12 hu
    let p40 := of_not_ne (fun hu => cl78 p38 hu p39)
    let p41 := fun hu => cl353 p40 hu
    let p42 := fun hu => cl370 hu p37
    let p43 := fun hu => cl300 p12 hu
    let p44 := fun hu => cl479 hu p15 p2 p9 p43 p19
    let p45 := of_not_ne (fun hu => cl86 p42 p44 hu)
    let p46 := fun hu => cl369 p45 hu
    cl130 p21 p41 p46
  have cl491 : col 12 = 2 → col 36 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl413 a1 hu
    let p1 := fun hu => cl341 hu a1
    let p2 := fun hu => cl285 a0 hu
    let p3 := of_not_ne (fun hu => cl70 hu p1 p2)
    let p4 := fun hu => cl313 hu p3
    let p5 := fun hu => cl221 hu a1
    let p6 := fun hu => cl490 hu a1
    let p7 := of_not_ne (fun hu => cl18 hu p5 p6)
    let p8 := of_not_ne (fun hu => cl476 hu p7 a0)
    let p9 := fun hu => cl328 hu p8
    let p10 := fun hu => cl279 a0 hu
    let p11 := of_not_ne (fun hu => cl62 p9 hu p10)
    let p12 := fun hu => cl332 p11 hu
    let p13 := fun hu => cl343 hu p8
    let p14 := fun hu => cl437 hu
    let p15 := of_not_ne (fun hu => cl74 p13 p14 hu)
    let p16 := fun hu => cl351 p15 hu
    let p17 := of_not_ne (fun hu => cl162 hu p12 p16)
    let p18 := fun hu => cl421 hu p17
    let p19 := fun hu => cl309 a0 hu
    let p20 := of_not_ne (fun hu => cl154 p18 hu p19)
    let p21 := fun hu => cl425 p20 hu
    let p22 := fun hu => cl480 a0 hu
    let p23 := of_not_ne (fun hu => cl174 hu p21 p22)
    let p24 := fun hu => cl355 hu p23
    let p25 := fun hu => cl288 a0 hu
    let p26 := of_not_ne (fun hu => cl78 p24 hu p25)
    let p27 := fun hu => cl353 p26 hu
    let p28 := fun hu => cl370 hu p23
    let p29 := fun hu => cl306 a0 hu
    let p30 := fun hu => cl300 a0 hu
    let p31 := fun hu => cl291 a0 hu
    let p32 := fun hu => cl479 hu p4 p0 p29 p30 p31
    let p33 := of_not_ne (fun hu => cl86 p28 p32 hu)
    let p34 := fun hu => cl369 p33 hu
    let p35 := of_not_ne (fun hu => cl130 hu p27 p34)
    let p36 := fun hu => cl409 p35 hu
    let p37 := fun hu => cl478 hu p36 p27 p31
    let p38 := of_not_ne (fun hu => cl54 p4 p37 hu)
    let p39 := fun hu => cl324 p38 hu
    let p40 := of_not_ne (fun hu => cl166 hu p0 p39)
    let p41 := fun hu => cl418 hu p40
    let p42 := fun hu => cl321 p38 hu
    let p43 := of_not_ne (fun hu => cl158 p36 hu p42)
    let p44 := fun hu => cl416 hu p43
    cl150 p41 p44 p29
  have cl492 : col 36 = 1 → False := fun a0 =>
    let p0 := fun hu => cl463 hu
    let p1 := fun hu => cl491 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl221 hu a0
    let p4 := fun hu => cl490 hu a0
    let p5 := of_not_ne (fun hu => cl18 hu p3 p4)
    let p6 := fun hu => cl178 hu p5
    let p7 := fun hu => cl295 p2 hu
    let p8 := fun hu => cl398 hu a0
    let p9 := of_not_ne (fun hu => cl110 p7 p8 hu)
    let p10 := fun hu => cl189 hu p9
    let p11 := of_not_ne (fun hu => cl2 p6 hu p10)
    let p12 := fun hu => cl341 hu a0
    let p13 := of_not_ne (fun hu => cl489 p2 p11 hu p12)
    let p14 := fun hu => cl486 p11 hu a0
    let p15 := fun hu => cl413 a0 hu
    let p16 := of_not_ne (fun hu => cl166 p14 p15 hu)
    cl420 p13 p16
  have cl493 : col 37 = 2 → col 21 = 2 → col 12 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl298 a2 hu
    let p1 := fun hu => cl366 a1 hu
    let p2 := of_not_ne (fun hu => cl122 p0 hu p1)
    let p3 := fun hu => cl407 p2 hu
    let p4 := fun hu => cl417 a0 hu
    let p5 := of_not_ne (fun hu => cl158 hu p3 p4)
    let p6 := fun hu => cl319 hu p5
    let p7 := fun hu => cl289 a2 hu
    let p8 := fun hu => cl409 hu p5
    let p9 := fun hu => cl369 a1 hu
    let p10 := of_not_ne (fun hu => cl130 p8 hu p9)
    let p11 := fun hu => cl389 hu p10
    let p12 := of_not_ne (fun hu => cl98 p7 p11 hu)
    let p13 := fun hu => cl318 hu p12
    let p14 := of_not_ne (fun hu => cl54 p6 hu p13)
    let p15 := fun hu => cl323 p14 hu
    let p16 := fun hu => cl420 a0 hu
    let p17 := of_not_ne (fun hu => cl166 hu p15 p16)
    let p18 := fun hu => cl412 hu p17
    let p19 := fun hu => cl492 hu
    let p20 := fun hu => cl283 a2 hu
    let p21 := fun hu => cl314 p14 hu
    let p22 := of_not_ne (fun hu => cl70 p20 p21 hu)
    let p23 := fun hu => cl342 p22 hu
    cl146 p18 p19 p23
  have cl494 : col 13 = 2 → col 39 ≠ 1 → col 32 ≠ 2 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl321 a0 hu
    let p1 := of_not_ne (fun hu => cl158 hu a1 p0)
    let p2 := fun hu => cl409 hu p1
    let p3 := fun hu => cl318 a0 hu
    let p4 := of_not_ne (fun hu => cl98 a3 hu p3)
    let p5 := fun hu => cl389 p4 hu
    cl130 p2 p5 a2
  have cl495 : col 4 = 2 → col 0 ≠ 1 → col 22 ≠ 2 → col 42 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl180 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a1 p0)
    let p2 := fun hu => cl184 p1 hu
    let p3 := fun hu => cl225 a0 hu
    let p4 := of_not_ne (fun hu => cl170 a3 hu p3)
    let p5 := fun hu => cl377 hu p4
    cl90 p2 p5 a2
  have cl496 : col 41 = 0 → col 13 ≠ 2 → col 17 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl322 hu a0
    let p1 := of_not_ne (fun hu => cl54 p0 hu a1)
    let p2 := fun hu => cl314 p1 hu
    let p3 := fun hu => cl412 hu a0
    let p4 := fun hu => cl492 hu
    let p5 := of_not_ne (fun hu => cl146 p3 p4 hu)
    let p6 := fun hu => cl342 hu p5
    cl70 a2 p2 p6
  have cl497 : col 40 = 2 → col 20 ≠ 1 → col 38 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl360 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu a1 p0)
    let p2 := fun hu => cl361 p1 hu
    let p3 := fun hu => cl423 hu a0
    let p4 := of_not_ne (fun hu => cl154 a2 hu p3)
    let p5 := fun hu => cl425 p4 hu
    let p6 := fun hu => cl484 hu
    cl174 p2 p5 p6
  have cl498 : col 22 = 2 → col 26 ≠ 2 → col 35 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl92 hu a0
    let p1 := fun hu => cl375 a0 hu
    let p2 := fun hu => cl473 hu p0 p1
    let p3 := of_not_ne (fun hu => cl106 p2 hu a1)
    let p4 := of_not_ne (fun hu => cl142 a2 hu p1)
    cl395 p3 p4
  have cl499 : col 22 ≠ 2 → col 4 = 2 → col 12 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl310 a2 hu
    let p1 := of_not_ne (fun hu => cl495 a1 hu a0 p0)
    let p2 := fun hu => cl185 p1 hu
    let p3 := of_not_ne (fun hu => cl90 hu p2 a0)
    let p4 := fun hu => cl256 hu p3
    let p5 := fun hu => cl435 hu
    let p6 := fun hu => cl229 hu a2
    let p7 := fun hu => cl182 p1 hu
    let p8 := of_not_ne (fun hu => cl22 p6 p7 hu)
    let p9 := fun hu => cl228 p8 hu
    cl38 p4 p5 p9
  have cl500 : col 21 = 2 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl492 hu
    let p2 := fun hu => cl298 a1 hu
    let p3 := fun hu => cl366 a0 hu
    let p4 := of_not_ne (fun hu => cl122 p2 hu p3)
    let p5 := fun hu => cl407 p4 hu
    let p6 := fun hu => cl369 a0 hu
    let p7 := fun hu => cl289 a1 hu
    let p8 := fun hu => cl494 hu p5 p6 p7
    let p9 := fun hu => cl283 a1 hu
    let p10 := fun hu => cl496 hu p8 p9
    let p11 := fun hu => cl304 a1 hu
    let p12 := fun hu => cl493 hu a0 a1
    let p13 := of_not_ne (fun hu => cl150 p11 hu p12)
    let p14 := fun hu => cl419 p13 hu
    let p15 := of_not_ne (fun hu => cl166 p10 p14 hu)
    let p16 := fun hu => cl414 hu p15
    let p17 := of_not_ne (fun hu => cl146 hu p1 p16)
    let p18 := fun hu => cl220 hu p17
    let p19 := fun hu => cl292 a1 hu
    let p20 := fun hu => cl393 hu p15
    let p21 := of_not_ne (fun hu => cl102 p19 hu p20)
    let p22 := fun hu => cl218 hu p21
    let p23 := of_not_ne (fun hu => cl18 p18 p22 hu)
    let p24 := of_not_ne (fun hu => cl499 hu p23 a1)
    let p25 := fun hu => cl301 a1 hu
    let p26 := of_not_ne (fun hu => cl498 p24 hu p25)
    let p27 := fun hu => cl345 hu p26
    let p28 := of_not_ne (fun hu => cl74 hu p0 p27)
    let p29 := fun hu => cl349 p28 hu
    let p30 := fun hu => cl277 a1 hu
    let p31 := fun hu => cl330 hu p26
    let p32 := of_not_ne (fun hu => cl62 p30 hu p31)
    let p33 := fun hu => cl332 p32 hu
    let p34 := fun hu => cl280 a1 hu
    let p35 := fun hu => cl339 hu a0
    let p36 := of_not_ne (fun hu => cl66 p34 hu p35)
    let p37 := fun hu => cl335 p36 hu
    let p38 := fun hu => cl307 a1 hu
    let p39 := fun hu => cl497 hu p37 p38
    cl162 p29 p33 p39
  have cl501 : col 26 = 2 → col 40 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl345 hu a0
    let p2 := of_not_ne (fun hu => cl74 hu p0 p1)
    let p3 := fun hu => cl349 p2 hu
    let p4 := fun hu => cl330 hu a0
    let p5 := of_not_ne (fun hu => cl62 a2 hu p4)
    let p6 := fun hu => cl332 p5 hu
    cl162 p3 p6 a1
  have cl502 : col 41 = 1 → col 13 ≠ 2 → col 39 ≠ 1 → col 37 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a1)
    let p2 := fun hu => cl319 p1 hu
    let p3 := fun hu => cl419 hu a0
    let p4 := of_not_ne (fun hu => cl150 a3 p3 hu)
    let p5 := fun hu => cl417 p4 hu
    cl158 p2 a2 p5
  have cl503 : col 21 = 0 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl367 a0 hu
    let p2 := fun hu => cl286 a1 hu
    let p3 := fun hu => cl370 a0 hu
    let p4 := fun hu => cl484 hu
    let p5 := of_not_ne (fun hu => cl174 p3 hu p4)
    let p6 := fun hu => cl356 hu p5
    let p7 := of_not_ne (fun hu => cl78 p2 p6 hu)
    let p8 := fun hu => cl354 p7 hu
    let p9 := of_not_ne (fun hu => cl130 p1 hu p8)
    let p10 := fun hu => cl410 p9 hu
    let p11 := fun hu => cl289 a1 hu
    let p12 := fun hu => cl494 hu p10 p8 p11
    let p13 := fun hu => cl283 a1 hu
    let p14 := fun hu => cl496 hu p12 p13
    let p15 := fun hu => cl304 a1 hu
    let p16 := fun hu => cl502 hu p12 p10 p15
    let p17 := of_not_ne (fun hu => cl166 p14 p16 hu)
    let p18 := fun hu => cl414 hu p17
    let p19 := of_not_ne (fun hu => cl146 hu p0 p18)
    let p20 := fun hu => cl220 hu p19
    let p21 := fun hu => cl292 a1 hu
    let p22 := fun hu => cl393 hu p17
    let p23 := of_not_ne (fun hu => cl102 p21 hu p22)
    let p24 := fun hu => cl218 hu p23
    let p25 := fun hu => cl362 hu p5
    let p26 := fun hu => cl307 a1 hu
    let p27 := fun hu => cl497 hu p25 p26
    let p28 := fun hu => cl277 a1 hu
    let p29 := fun hu => cl501 hu p27 p28
    let p30 := fun hu => cl301 a1 hu
    let p31 := fun hu => cl498 hu p29 p30
    let p32 := fun hu => cl499 p31 hu a1
    cl18 p20 p24 p32
  have cl504 : col 4 = 0 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl277 a1 hu
    let p1 := fun hu => cl437 hu
    let p2 := fun hu => cl503 hu a1
    let p3 := fun hu => cl500 hu a1
    let p4 := of_not_ne (fun hu => cl86 p2 hu p3)
    let p5 := fun hu => cl371 p4 hu
    let p6 := fun hu => cl484 hu
    let p7 := of_not_ne (fun hu => cl174 hu p5 p6)
    let p8 := fun hu => cl361 hu p7
    let p9 := fun hu => cl280 a1 hu
    let p10 := fun hu => cl338 hu p4
    let p11 := of_not_ne (fun hu => cl66 p9 p10 hu)
    let p12 := fun hu => cl336 p11 hu
    let p13 := of_not_ne (fun hu => cl82 p8 hu p12)
    let p14 := fun hu => cl359 p13 hu
    let p15 := fun hu => cl265 hu a1
    let p16 := fun hu => cl449 hu p14 p15 p12
    let p17 := of_not_ne (fun hu => cl74 hu p1 p16)
    let p18 := fun hu => cl343 p17 hu
    let p19 := fun hu => cl301 a1 hu
    let p20 := fun hu => cl178 hu a0
    let p21 := fun hu => cl295 a1 hu
    let p22 := fun hu => cl220 a0 hu
    let p23 := fun hu => cl492 hu
    let p24 := of_not_ne (fun hu => cl146 p22 p23 hu)
    let p25 := fun hu => cl399 hu p24
    let p26 := of_not_ne (fun hu => cl110 p21 hu p25)
    let p27 := fun hu => cl188 hu p26
    let p28 := of_not_ne (fun hu => cl2 p20 p27 hu)
    let p29 := fun hu => cl186 p28 hu
    let p30 := fun hu => cl447 hu p19 p29
    let p31 := of_not_ne (fun hu => cl106 p18 hu p30)
    let p32 := fun hu => cl329 hu p31
    let p33 := fun hu => cl349 p17 hu
    let p34 := of_not_ne (fun hu => cl162 p33 p14 hu)
    let p35 := fun hu => cl333 hu p34
    cl62 p0 p32 p35
  have cl505 : col 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl463 hu
    let p1 := of_not_ne (fun hu => cl50 hu p0 a0)
    let p2 := fun hu => cl503 hu p1
    let p3 := fun hu => cl500 hu p1
    let p4 := of_not_ne (fun hu => cl86 p2 hu p3)
    let p5 := fun hu => cl368 p4 hu
    let p6 := fun hu => cl492 hu
    let p7 := fun hu => cl504 hu p1
    let p8 := fun hu => cl310 p1 hu
    let p9 := fun hu => cl437 hu
    let p10 := fun hu => cl371 p4 hu
    let p11 := fun hu => cl484 hu
    let p12 := of_not_ne (fun hu => cl174 hu p10 p11)
    let p13 := fun hu => cl361 hu p12
    let p14 := fun hu => cl280 p1 hu
    let p15 := fun hu => cl338 hu p4
    let p16 := of_not_ne (fun hu => cl66 p14 p15 hu)
    let p17 := fun hu => cl336 p16 hu
    let p18 := of_not_ne (fun hu => cl82 p13 hu p17)
    let p19 := fun hu => cl359 p18 hu
    let p20 := fun hu => cl265 hu p1
    let p21 := fun hu => cl449 hu p19 p20 p17
    let p22 := of_not_ne (fun hu => cl74 hu p9 p21)
    let p23 := fun hu => cl343 p22 hu
    let p24 := fun hu => cl277 p1 hu
    let p25 := fun hu => cl349 p22 hu
    let p26 := of_not_ne (fun hu => cl162 p25 p19 hu)
    let p27 := fun hu => cl333 hu p26
    let p28 := of_not_ne (fun hu => cl62 p24 hu p27)
    let p29 := fun hu => cl329 p28 hu
    let p30 := of_not_ne (fun hu => cl106 p23 p29 hu)
    let p31 := fun hu => cl301 p1 hu
    let p32 := of_not_ne (fun hu => cl447 p30 p31 hu)
    let p33 := fun hu => cl378 p32 hu
    let p34 := of_not_ne (fun hu => cl170 p8 hu p33)
    let p35 := fun hu => cl224 hu p34
    let p36 := of_not_ne (fun hu => cl18 p7 p35 hu)
    let p37 := fun hu => cl219 p36 hu
    let p38 := fun hu => cl465 hu p6 p7 p37
    let p39 := fun hu => cl292 p1 hu
    let p40 := of_not_ne (fun hu => cl102 p39 hu p37)
    let p41 := fun hu => cl392 p40 hu
    let p42 := of_not_ne (fun hu => cl166 p38 p41 hu)
    let p43 := fun hu => cl298 p1 hu
    let p44 := fun hu => cl365 p4 hu
    let p45 := of_not_ne (fun hu => cl122 p43 p44 hu)
    let p46 := fun hu => cl408 p45 hu
    let p47 := of_not_ne (fun hu => cl448 p42 p46 a0 hu)
    let p48 := fun hu => cl354 p47 hu
    let p49 := of_not_ne (fun hu => cl130 hu p5 p48)
    let p50 := fun hu => cl304 p1 hu
    let p51 := fun hu => cl420 hu p42
    let p52 := of_not_ne (fun hu => cl150 p50 hu p51)
    let p53 := fun hu => cl416 p52 hu
    let p54 := of_not_ne (fun hu => cl158 hu p53 p46)
    cl409 p49 p54
  have cl508 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl267 a0 hu
    cl505 p0
  have cl509 : col 15 = 2 → False := fun a0 =>
    let p0 := fun hu => cl279 hu a0
    cl505 p0
  have cl511 : col 17 = 2 → False := fun a0 =>
    let p0 := fun hu => cl285 hu a0
    cl505 p0
  have cl512 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl288 hu a0
    cl505 p0
  have cl513 : col 24 = 2 → False := fun a0 =>
    let p0 := fun hu => cl291 hu a0
    cl505 p0
  have cl514 : col 25 = 2 → False := fun a0 =>
    let p0 := fun hu => cl294 hu a0
    cl505 p0
  have cl515 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl297 hu a0
    cl505 p0
  have cl516 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl300 hu a0
    cl505 p0
  have cl517 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl303 hu a0
    cl505 p0
  have cl518 : col 37 = 2 → False := fun a0 =>
    let p0 := fun hu => cl306 hu a0
    cl505 p0
  have cl519 : col 38 = 2 → False := fun a0 =>
    let p0 := fun hu => cl309 hu a0
    cl505 p0
  have cl520 : col 42 = 2 → False := fun a0 =>
    let p0 := fun hu => cl312 hu a0
    cl505 p0
  have cl521 : col 18 = 0 → col 38 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl349 a0 hu
    let p1 := fun hu => cl519 hu
    let p2 := of_not_ne (fun hu => cl154 a1 hu p1)
    let p3 := fun hu => cl422 p2 hu
    let p4 := fun hu => cl268 hu a0
    let p5 := fun hu => cl508 hu
    let p6 := of_not_ne (fun hu => cl42 p4 hu p5)
    let p7 := fun hu => cl272 p6 hu
    let p8 := fun hu => cl497 hu p7 a1
    cl162 p0 p3 p8
  have cl522 : col 38 ≠ 0 → col 26 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl519 hu
    let p1 := of_not_ne (fun hu => cl154 a0 hu p0)
    let p2 := fun hu => cl422 p1 hu
    let p3 := fun hu => cl521 hu a0
    let p4 := fun hu => cl437 hu
    let p5 := of_not_ne (fun hu => cl74 p3 p4 hu)
    let p6 := fun hu => cl351 p5 hu
    let p7 := of_not_ne (fun hu => cl162 hu p2 p6)
    let p8 := fun hu => cl331 hu p7
    let p9 := fun hu => cl345 p5 hu
    let p10 := of_not_ne (fun hu => cl106 a1 hu p9)
    let p11 := fun hu => cl329 hu p10
    let p12 := fun hu => cl509 hu
    cl62 p8 p11 p12
  have cl523 : col 39 ≠ 1 → col 4 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl490 a1 hu
    let p1 := fun hu => cl222 a1 hu
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl397 hu p2
    let p4 := fun hu => cl515 hu
    let p5 := of_not_ne (fun hu => cl110 p3 hu p4)
    let p6 := fun hu => cl188 hu p5
    let p7 := fun hu => cl180 hu a1
    let p8 := of_not_ne (fun hu => cl2 hu p6 p7)
    let p9 := fun hu => cl184 p8 hu
    let p10 := fun hu => cl517 hu
    let p11 := fun hu => cl473 hu p9 p10
    let p12 := of_not_ne (fun hu => cl522 hu p11)
    let p13 := fun hu => cl424 p12 hu
    let p14 := fun hu => cl484 hu
    let p15 := of_not_ne (fun hu => cl174 p13 hu p14)
    let p16 := fun hu => cl356 hu p15
    let p17 := fun hu => cl512 hu
    let p18 := of_not_ne (fun hu => cl78 hu p16 p17)
    let p19 := fun hu => cl412 p2 hu
    let p20 := fun hu => cl511 hu
    let p21 := fun hu => cl471 hu p19 p0 p20
    let p22 := of_not_ne (fun hu => cl505 hu)
    let p23 := fun hu => cl466 hu p8 p22
    let p24 := of_not_ne (fun hu => cl158 p23 a0 hu)
    let p25 := fun hu => cl321 hu p24
    let p26 := of_not_ne (fun hu => cl54 hu p21 p25)
    let p27 := fun hu => cl513 hu
    let p28 := of_not_ne (fun hu => cl468 p26 a0 hu p27)
    cl352 p18 p28
  have cl524 : col 4 = 2 → False := fun a0 =>
    let p0 := fun hu => cl490 a0 hu
    let p1 := fun hu => cl222 a0 hu
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl397 hu p2
    let p4 := fun hu => cl515 hu
    let p5 := of_not_ne (fun hu => cl110 p3 hu p4)
    let p6 := fun hu => cl188 hu p5
    let p7 := fun hu => cl180 hu a0
    let p8 := of_not_ne (fun hu => cl2 hu p6 p7)
    let p9 := fun hu => cl184 p8 hu
    let p10 := fun hu => cl517 hu
    let p11 := fun hu => cl473 hu p9 p10
    let p12 := of_not_ne (fun hu => cl522 hu p11)
    let p13 := fun hu => cl424 p12 hu
    let p14 := fun hu => cl484 hu
    let p15 := of_not_ne (fun hu => cl174 p13 hu p14)
    let p16 := fun hu => cl356 hu p15
    let p17 := fun hu => cl512 hu
    let p18 := of_not_ne (fun hu => cl78 hu p16 p17)
    let p19 := fun hu => cl352 p18 hu
    let p20 := of_not_ne (fun hu => cl523 hu a0)
    let p21 := fun hu => cl410 hu p20
    let p22 := fun hu => cl320 hu p20
    let p23 := fun hu => cl412 p2 hu
    let p24 := of_not_ne (fun hu => cl505 hu)
    let p25 := fun hu => cl474 hu p22 p23 p24
    let p26 := fun hu => cl371 hu p15
    let p27 := of_not_ne (fun hu => cl86 p25 p26 hu)
    let p28 := fun hu => cl369 p27 hu
    cl130 p19 p21 p28
  have cl525 : col 4 = 0 → col 41 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl217 a0 hu
    let p1 := fun hu => cl514 hu
    let p2 := of_not_ne (fun hu => cl102 p0 hu p1)
    let p3 := fun hu => cl392 p2 hu
    let p4 := fun hu => cl220 a0 hu
    let p5 := fun hu => cl492 hu
    let p6 := of_not_ne (fun hu => cl146 p4 p5 hu)
    let p7 := fun hu => cl414 p6 hu
    cl166 a1 p3 p7
  have cl526 : col 39 = 1 → col 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl320 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a1)
    let p2 := fun hu => cl322 p1 hu
    let p3 := fun hu => cl525 hu p2
    let p4 := fun hu => cl524 hu
    let p5 := of_not_ne (fun hu => cl18 p3 hu p4)
    let p6 := fun hu => cl224 p5 hu
    let p7 := fun hu => cl520 hu
    let p8 := of_not_ne (fun hu => cl170 hu p6 p7)
    let p9 := fun hu => cl376 hu p8
    let p10 := fun hu => cl517 hu
    let p11 := fun hu => cl473 hu p9 p10
    let p12 := of_not_ne (fun hu => cl522 hu p11)
    let p13 := fun hu => cl424 p12 hu
    let p14 := fun hu => cl484 hu
    let p15 := of_not_ne (fun hu => cl174 p13 hu p14)
    let p16 := fun hu => cl356 hu p15
    let p17 := fun hu => cl512 hu
    let p18 := of_not_ne (fun hu => cl78 hu p16 p17)
    let p19 := fun hu => cl352 p18 hu
    let p20 := fun hu => cl410 hu a0
    let p21 := fun hu => cl407 hu a0
    let p22 := fun hu => cl516 hu
    let p23 := of_not_ne (fun hu => cl122 hu p21 p22)
    let p24 := fun hu => cl364 hu p23
    let p25 := fun hu => cl371 hu p15
    let p26 := of_not_ne (fun hu => cl86 p24 p25 hu)
    let p27 := fun hu => cl369 p26 hu
    cl130 p19 p20 p27
  have cl527 : col 13 = 0 → col 39 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl322 a0 hu
    let p1 := fun hu => cl525 hu p0
    let p2 := fun hu => cl523 a1 hu
    let p3 := of_not_ne (fun hu => cl18 p1 hu p2)
    let p4 := fun hu => cl224 p3 hu
    let p5 := fun hu => cl520 hu
    let p6 := of_not_ne (fun hu => cl170 hu p4 p5)
    let p7 := fun hu => cl376 hu p6
    let p8 := fun hu => cl517 hu
    let p9 := fun hu => cl473 hu p7 p8
    let p10 := of_not_ne (fun hu => cl522 hu p9)
    let p11 := fun hu => cl424 p10 hu
    let p12 := fun hu => cl513 hu
    let p13 := of_not_ne (fun hu => cl468 a0 a1 hu p12)
    let p14 := fun hu => cl352 hu p13
    let p15 := fun hu => cl512 hu
    let p16 := of_not_ne (fun hu => cl78 p14 hu p15)
    let p17 := fun hu => cl356 p16 hu
    let p18 := fun hu => cl484 hu
    cl174 p11 p17 p18
  have cl528 : col 13 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl54 a0 hu a1)
    let p1 := fun hu => cl317 p0 hu
    let p2 := fun hu => cl513 hu
    let p3 := of_not_ne (fun hu => cl98 hu p1 p2)
    let p4 := fun hu => cl388 p3 hu
    let p5 := fun hu => cl492 hu
    let p6 := fun hu => cl511 hu
    let p7 := of_not_ne (fun hu => cl471 p0 hu p5 p6)
    let p8 := fun hu => cl514 hu
    let p9 := of_not_ne (fun hu => cl465 p7 p5 hu p8)
    let p10 := of_not_ne (fun hu => cl505 hu)
    let p11 := of_not_ne (fun hu => cl476 hu p9 p10)
    let p12 := fun hu => cl328 hu p11
    let p13 := fun hu => cl509 hu
    let p14 := of_not_ne (fun hu => cl62 p12 hu p13)
    let p15 := fun hu => cl332 p14 hu
    let p16 := fun hu => cl343 hu p11
    let p17 := fun hu => cl437 hu
    let p18 := of_not_ne (fun hu => cl74 p16 p17 hu)
    let p19 := fun hu => cl351 p18 hu
    let p20 := of_not_ne (fun hu => cl162 hu p15 p19)
    let p21 := fun hu => cl421 hu p20
    let p22 := fun hu => cl519 hu
    let p23 := of_not_ne (fun hu => cl154 p21 hu p22)
    let p24 := fun hu => cl425 p23 hu
    let p25 := fun hu => cl484 hu
    let p26 := of_not_ne (fun hu => cl174 hu p24 p25)
    let p27 := fun hu => cl355 hu p26
    let p28 := fun hu => cl512 hu
    let p29 := of_not_ne (fun hu => cl78 p27 hu p28)
    let p30 := fun hu => cl353 p29 hu
    let p31 := fun hu => cl370 hu p26
    let p32 := fun hu => cl323 p0 hu
    let p33 := fun hu => cl518 hu
    let p34 := fun hu => cl516 hu
    let p35 := fun hu => cl479 hu a0 p32 p33 p34 p2
    let p36 := of_not_ne (fun hu => cl86 p31 p35 hu)
    let p37 := fun hu => cl369 p36 hu
    cl130 p4 p30 p37
  have cl530 : col 13 = 0 → False := fun a0 =>
    let p0 := fun hu => cl56 a0 hu
    let p1 := fun hu => cl526 hu p0
    cl527 a0 p1
  have cl531 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl55 hu a0
    let p1 := fun hu => cl57 a0 hu
    cl528 p0 p1
  have cl532 : col 39 = 2 → False := fun a0 =>
    let p0 := fun hu => cl161 hu a0
    let p1 := fun hu => cl527 hu p0
    let p2 := fun hu => cl321 hu a0
    cl528 p1 p2
  have cl533 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl324 hu a0
    let p1 := fun hu => cl526 hu p0
    let p2 := fun hu => cl527 hu p1
    cl528 p2 p0
  have cl534 : col 4 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl525 a0 hu)
    let p1 := fun hu => cl418 hu p0
    let p2 := fun hu => cl518 hu
    let p3 := of_not_ne (fun hu => cl150 p1 hu p2)
    let p4 := fun hu => cl416 p3 hu
    let p5 := fun hu => cl532 hu
    let p6 := of_not_ne (fun hu => cl158 hu p4 p5)
    let p7 := fun hu => cl409 hu p6
    let p8 := of_not_ne (fun hu => cl505 hu)
    let p9 := of_not_ne (fun hu => cl476 hu a0 p8)
    let p10 := fun hu => cl328 hu p9
    let p11 := fun hu => cl509 hu
    let p12 := of_not_ne (fun hu => cl62 p10 hu p11)
    let p13 := fun hu => cl332 p12 hu
    let p14 := fun hu => cl343 hu p9
    let p15 := fun hu => cl437 hu
    let p16 := of_not_ne (fun hu => cl74 p14 p15 hu)
    let p17 := fun hu => cl351 p16 hu
    let p18 := of_not_ne (fun hu => cl162 hu p13 p17)
    let p19 := fun hu => cl421 hu p18
    let p20 := fun hu => cl519 hu
    let p21 := of_not_ne (fun hu => cl154 p19 hu p20)
    let p22 := fun hu => cl425 p21 hu
    let p23 := fun hu => cl484 hu
    let p24 := of_not_ne (fun hu => cl174 hu p22 p23)
    let p25 := fun hu => cl355 hu p24
    let p26 := fun hu => cl512 hu
    let p27 := of_not_ne (fun hu => cl78 p25 hu p26)
    let p28 := fun hu => cl353 p27 hu
    let p29 := fun hu => cl370 hu p24
    let p30 := fun hu => cl530 hu
    let p31 := fun hu => cl167 p0 hu
    let p32 := fun hu => cl516 hu
    let p33 := fun hu => cl513 hu
    let p34 := fun hu => cl479 hu p30 p31 p2 p32 p33
    let p35 := of_not_ne (fun hu => cl86 p29 p34 hu)
    let p36 := fun hu => cl369 p35 hu
    cl130 p7 p28 p36
  have cl535 : col 4 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl534 hu
    let p1 := fun hu => cl524 hu
    cl18 p0 a0 p1
  have cl536 : col 41 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl535 hu)
    let p1 := fun hu => cl391 hu a0
    let p2 := fun hu => cl514 hu
    let p3 := of_not_ne (fun hu => cl102 p1 hu p2)
    cl218 p0 p3
  have cl539 : col 42 = 1 → False := fun a0 =>
    let p0 := fun hu => cl224 hu a0
    cl535 p0
  have cl540 : col 21 = 0 → False := fun a0 =>
    let p0 := fun hu => cl531 hu
    let p1 := fun hu => cl536 hu
    let p2 := of_not_ne (fun hu => cl505 hu)
    cl474 a0 p0 p1 p2
  have cl541 : col 41 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl536 hu
    let p1 := fun hu => cl533 hu
    cl166 p0 a0 p1
  have cl543 : col 42 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl539 hu
    let p1 := fun hu => cl520 hu
    cl170 a0 p0 p1
  have cl544 : col 37 = 1 → False := fun a0 =>
    let p0 := fun hu => cl419 a0 hu
    cl541 p0
  have cl545 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl376 a0 hu
    cl543 p0
  have cl546 : col 37 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl544 hu
    let p1 := fun hu => cl518 hu
    cl150 a0 p0 p1
  have cl547 : col 26 = 0 → False := fun a0 =>
    let p0 := fun hu => cl545 hu
    let p1 := fun hu => cl108 a0 hu
    let p2 := fun hu => cl394 a0 hu
    let p3 := fun hu => cl498 hu p1 p2
    let p4 := of_not_ne (fun hu => cl90 p0 hu p3)
    let p5 := fun hu => cl517 hu
    let p6 := of_not_ne (fun hu => cl142 p2 hu p5)
    cl374 p4 p6
  have cl548 : col 39 = 0 → False := fun a0 =>
    let p0 := fun hu => cl415 hu a0
    cl546 p0
  have cl550 : col 39 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl548 hu
    let p1 := fun hu => cl532 hu
    cl158 p0 a0 p1
  have cl553 : col 43 = 0 → False := fun a0 =>
    let p0 := fun hu => cl424 hu a0
    let p1 := of_not_ne (fun hu => cl522 p0 hu)
    cl547 p1
  have cl555 : col 32 = 1 → False := fun a0 =>
    let p0 := fun hu => cl410 a0 hu
    cl550 p0
  have cl556 : col 43 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl553 hu
    let p1 := fun hu => cl484 hu
    cl174 p0 a0 p1
  have cl558 : col 19 = 1 → False := fun a0 =>
    let p0 := fun hu => cl356 a0 hu
    cl556 p0
  have cl560 : col 21 = 1 → False := fun a0 =>
    let p0 := fun hu => cl371 a0 hu
    cl556 p0
  have cl561 : col 19 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl558 hu
    let p1 := fun hu => cl512 hu
    cl78 a0 p0 p1
  have cl562 : col 21 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl540 hu
    let p1 := fun hu => cl560 hu
    cl86 p0 p1 a0
  have cl563 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl352 hu a0
    cl561 p0
  have cl564 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl369 hu a0
    cl562 p0
  have cl565 : False := 
    let p0 := fun hu => cl563 hu
    let p1 := fun hu => cl555 hu
    let p2 := fun hu => cl564 hu
    cl130 p0 p1 p2
  exact cl565
