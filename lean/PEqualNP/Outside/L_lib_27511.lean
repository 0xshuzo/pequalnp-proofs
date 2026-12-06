import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27511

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

end PEqualNP.Outside.L_lib_27511

open PEqualNP.Outside.L_lib_27511 in
theorem PEqualNP.Outside.L_lib_27511 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 15), (0, 17), (0, 30), (1, 7), (1, 18), (1, 23), (1, 25), (1, 34), (1, 35), (2, 11), (2, 13), (2, 40), (2, 41), (3, 9), (3, 13), (3, 14), (3, 41), (4, 16), (4, 19), (4, 31), (4, 35), (5, 11), (5, 16), (5, 19), (5, 40), (6, 19), (6, 26), (6, 31), (6, 33), (7, 15), (7, 27), (8, 18), (8, 24), (8, 26), (8, 31), (9, 15), (9, 24), (10, 15), (10, 26), (10, 33), (11, 15), (12, 29), (12, 32), (12, 34), (13, 28), (13, 36), (14, 18), (14, 24), (14, 36), (15, 16), (15, 22), (15, 35), (15, 38), (15, 39), (15, 41), (17, 20), (17, 28), (17, 37), (17, 39), (18, 27), (19, 37), (20, 23), (21, 25), (21, 29), (21, 34), (22, 24), (22, 26), (23, 29), (23, 32), (25, 32), (27, 36), (27, 38), (28, 30), (28, 40), (29, 32), (29, 40), (30, 36), (30, 38), (31, 32), (33, 37), (33, 39), (37, 40)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 29) (col0 32) (col0 n)
  have h : ∀ e ∈ [(0, 15), (0, 17), (0, 30), (1, 7), (1, 18), (1, 23), (1, 25), (1, 34), (1, 35), (2, 11), (2, 13), (2, 40), (2, 41), (3, 9), (3, 13), (3, 14), (3, 41), (4, 16), (4, 19), (4, 31), (4, 35), (5, 11), (5, 16), (5, 19), (5, 40), (6, 19), (6, 26), (6, 31), (6, 33), (7, 15), (7, 27), (8, 18), (8, 24), (8, 26), (8, 31), (9, 15), (9, 24), (10, 15), (10, 26), (10, 33), (11, 15), (12, 29), (12, 32), (12, 34), (13, 28), (13, 36), (14, 18), (14, 24), (14, 36), (15, 16), (15, 22), (15, 35), (15, 38), (15, 39), (15, 41), (17, 20), (17, 28), (17, 37), (17, 39), (18, 27), (19, 37), (20, 23), (21, 25), (21, 29), (21, 34), (22, 24), (22, 26), (23, 29), (23, 32), (25, 32), (27, 36), (27, 38), (28, 30), (28, 40), (29, 32), (29, 40), (30, 36), (30, 38), (31, 32), (33, 37), (33, 39), (37, 40)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 29) (col0 32) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 29 = 0 := perm_left (col0 29) (col0 32)
  have cv0 : col 32 = 1 := perm_right (col0 29) (col0 32) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨e56, h⟩ := peel h
  have ⟨e57, h⟩ := peel h
  have ⟨e58, h⟩ := peel h
  have ⟨e59, h⟩ := peel h
  have ⟨e60, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e75, h⟩ := peel h
  have ⟨e76, h⟩ := peel h
  have ⟨e77, h⟩ := peel h
  have ⟨e78, h⟩ := peel h
  have ⟨e79, h⟩ := peel h
  have ⟨e80, h⟩ := peel h
  have e81 := (peel h).1
  have cl0 : col 29 ≠ 0 → False := fun h => h cu0
  have cl1 : col 32 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl41 : col 9 = 1 → col 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl55 : col 13 = 0 → col 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl64 : col 15 = 0 → col 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl65 : col 15 = 1 → col 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl73 : col 17 = 1 → col 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl116 : col 28 = 0 → col 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl125 : col 30 = 1 → col 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl135 : col 33 = 0 → col 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl147 : col 36 = 0 → col 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 0 = 0 → col 15 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl171 : col 0 = 1 → col 15 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl172 : col 0 = 2 → col 15 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl173 : col 0 = 0 → col 17 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl174 : col 0 = 1 → col 17 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl175 : col 0 = 2 → col 17 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl176 : col 0 = 0 → col 30 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl177 : col 0 = 1 → col 30 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl178 : col 0 = 2 → col 30 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl180 : col 1 = 1 → col 7 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl183 : col 1 = 1 → col 18 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl187 : col 1 = 2 → col 23 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl188 : col 1 = 0 → col 25 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl191 : col 1 = 0 → col 34 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl192 : col 1 = 1 → col 34 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl195 : col 1 = 1 → col 35 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl197 : col 2 = 0 → col 11 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl198 : col 2 = 1 → col 11 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl199 : col 2 = 2 → col 11 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl200 : col 2 = 0 → col 13 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl201 : col 2 = 1 → col 13 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl202 : col 2 = 2 → col 13 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl204 : col 2 = 1 → col 40 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl205 : col 2 = 2 → col 40 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl206 : col 2 = 0 → col 41 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl207 : col 2 = 1 → col 41 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl208 : col 2 = 2 → col 41 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl209 : col 3 = 0 → col 9 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl210 : col 3 = 1 → col 9 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl211 : col 3 = 2 → col 9 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl212 : col 3 = 0 → col 13 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl213 : col 3 = 1 → col 13 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl214 : col 3 = 2 → col 13 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl215 : col 3 = 0 → col 14 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl216 : col 3 = 1 → col 14 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl217 : col 3 = 2 → col 14 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl218 : col 3 = 0 → col 41 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl219 : col 3 = 1 → col 41 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl220 : col 3 = 2 → col 41 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl221 : col 4 = 0 → col 16 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl222 : col 4 = 1 → col 16 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl223 : col 4 = 2 → col 16 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl224 : col 4 = 0 → col 19 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl225 : col 4 = 1 → col 19 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl226 : col 4 = 2 → col 19 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl227 : col 4 = 0 → col 31 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl229 : col 4 = 2 → col 31 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl230 : col 4 = 0 → col 35 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl232 : col 4 = 2 → col 35 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl233 : col 5 = 0 → col 11 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl234 : col 5 = 1 → col 11 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl235 : col 5 = 2 → col 11 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl236 : col 5 = 0 → col 16 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl238 : col 5 = 2 → col 16 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl239 : col 5 = 0 → col 19 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl240 : col 5 = 1 → col 19 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl241 : col 5 = 2 → col 19 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl243 : col 5 = 1 → col 40 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl244 : col 5 = 2 → col 40 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl245 : col 6 = 0 → col 19 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl246 : col 6 = 1 → col 19 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl247 : col 6 = 2 → col 19 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl248 : col 6 = 0 → col 26 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl249 : col 6 = 1 → col 26 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl250 : col 6 = 2 → col 26 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl251 : col 6 = 0 → col 31 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl253 : col 6 = 2 → col 31 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl254 : col 6 = 0 → col 33 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl255 : col 6 = 1 → col 33 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl256 : col 6 = 2 → col 33 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl257 : col 7 = 0 → col 15 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl259 : col 7 = 2 → col 15 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl260 : col 7 = 0 → col 27 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl262 : col 7 = 2 → col 27 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl263 : col 8 = 0 → col 18 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl265 : col 8 = 2 → col 18 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl266 : col 8 = 0 → col 24 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl267 : col 8 = 1 → col 24 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl268 : col 8 = 2 → col 24 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl269 : col 8 = 0 → col 26 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl270 : col 8 = 1 → col 26 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl271 : col 8 = 2 → col 26 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl272 : col 8 = 0 → col 31 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl274 : col 8 = 2 → col 31 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl275 : col 9 = 0 → col 15 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl276 : col 9 = 1 → col 15 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl277 : col 9 = 2 → col 15 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl278 : col 9 = 0 → col 24 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl279 : col 9 = 1 → col 24 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl280 : col 9 = 2 → col 24 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl281 : col 10 = 0 → col 15 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl282 : col 10 = 1 → col 15 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl283 : col 10 = 2 → col 15 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl284 : col 10 = 0 → col 26 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl285 : col 10 = 1 → col 26 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl286 : col 10 = 2 → col 26 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl287 : col 10 = 0 → col 33 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl288 : col 10 = 1 → col 33 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl289 : col 10 = 2 → col 33 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl290 : col 11 = 0 → col 15 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl291 : col 11 = 1 → col 15 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl292 : col 11 = 2 → col 15 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl293 : col 12 = 0 → col 29 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl297 : col 12 = 1 → col 32 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl301 : col 12 = 2 → col 34 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl302 : col 13 = 0 → col 28 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl303 : col 13 = 1 → col 28 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl304 : col 13 = 2 → col 28 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl305 : col 13 = 0 → col 36 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl306 : col 13 = 1 → col 36 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl307 : col 13 = 2 → col 36 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl308 : col 14 = 0 → col 18 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl310 : col 14 = 2 → col 18 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl311 : col 14 = 0 → col 24 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl312 : col 14 = 1 → col 24 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl313 : col 14 = 2 → col 24 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl314 : col 14 = 0 → col 36 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl315 : col 14 = 1 → col 36 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl316 : col 14 = 2 → col 36 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl317 : col 15 = 0 → col 16 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl318 : col 15 = 1 → col 16 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl319 : col 15 = 2 → col 16 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl320 : col 15 = 0 → col 22 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl321 : col 15 = 1 → col 22 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl322 : col 15 = 2 → col 22 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl323 : col 15 = 0 → col 35 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl325 : col 15 = 2 → col 35 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl326 : col 15 = 0 → col 38 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl327 : col 15 = 1 → col 38 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl328 : col 15 = 2 → col 38 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl329 : col 15 = 0 → col 39 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl330 : col 15 = 1 → col 39 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl331 : col 15 = 2 → col 39 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl332 : col 15 = 0 → col 41 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl333 : col 15 = 1 → col 41 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl334 : col 15 = 2 → col 41 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl338 : col 17 = 0 → col 28 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl339 : col 17 = 1 → col 28 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl340 : col 17 = 2 → col 28 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl341 : col 17 = 0 → col 37 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl342 : col 17 = 1 → col 37 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl343 : col 17 = 2 → col 37 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl344 : col 17 = 0 → col 39 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl345 : col 17 = 1 → col 39 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl346 : col 17 = 2 → col 39 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl347 : col 18 = 0 → col 27 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl349 : col 18 = 2 → col 27 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl350 : col 19 = 0 → col 37 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl351 : col 19 = 1 → col 37 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl352 : col 19 = 2 → col 37 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl358 : col 21 = 2 → col 25 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl359 : col 21 = 0 → col 29 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl363 : col 21 = 1 → col 34 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl365 : col 22 = 0 → col 24 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl366 : col 22 = 1 → col 24 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl367 : col 22 = 2 → col 24 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl368 : col 22 = 0 → col 26 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl369 : col 22 = 1 → col 26 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl370 : col 22 = 2 → col 26 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl371 : col 23 = 0 → col 29 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl375 : col 23 = 1 → col 32 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl378 : col 25 = 1 → col 32 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl380 : col 27 = 0 → col 36 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl381 : col 27 = 1 → col 36 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl382 : col 27 = 2 → col 36 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl383 : col 27 = 0 → col 38 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl384 : col 27 = 1 → col 38 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl385 : col 27 = 2 → col 38 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl386 : col 28 = 0 → col 30 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl387 : col 28 = 1 → col 30 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl388 : col 28 = 2 → col 30 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl389 : col 28 = 0 → col 40 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl390 : col 28 = 1 → col 40 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl391 : col 28 = 2 → col 40 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl395 : col 29 = 0 → col 40 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl398 : col 30 = 0 → col 36 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl399 : col 30 = 1 → col 36 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl400 : col 30 = 2 → col 36 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl401 : col 30 = 0 → col 38 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl402 : col 30 = 1 → col 38 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl403 : col 30 = 2 → col 38 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl405 : col 31 = 1 → col 32 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl407 : col 33 = 0 → col 37 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl408 : col 33 = 1 → col 37 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl409 : col 33 = 2 → col 37 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl410 : col 33 = 0 → col 39 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl411 : col 33 = 1 → col 39 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl412 : col 33 = 2 → col 39 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl414 : col 37 = 1 → col 40 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl415 : col 37 = 2 → col 40 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl420 : col 12 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl293 a0 p0
  have cl421 : col 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl297 a0 p0
  have cl422 : col 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl421 hu
    cl50 p0 p1 a0
  have cl423 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl301 hu a0
    cl422 p0
  have cl424 : col 21 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl359 a0 p0
  have cl425 : col 23 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl371 a0 p0
  have cl426 : col 23 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl375 a0 p0
  have cl427 : col 23 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl426 hu
    cl94 p0 p1 a0
  have cl428 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl187 a0 hu
    cl427 p0
  have cl430 : col 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl378 a0 p0
  have cl431 : col 40 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl395 p0 a0
  have cl432 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl405 a0 p0
  have cl433 : col 34 = 1 → False := fun a0 =>
    let p0 := fun hu => cl192 hu a0
    let p1 := fun hu => cl428 hu
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl188 p2 hu
    let p4 := fun hu => cl430 hu
    let p5 := fun hu => cl424 hu
    let p6 := fun hu => cl363 hu a0
    let p7 := of_not_ne (fun hu => cl86 p5 p6 hu)
    let p8 := fun hu => cl358 p7 hu
    cl102 p3 p4 p8
  have cl434 : col 34 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl433 hu
    let p1 := fun hu => cl423 hu
    cl138 a0 p0 p1
  have cl435 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl191 a0 hu
    cl434 p0
  have cl436 : col 1 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl428 hu
    cl6 p0 a0 p1
  have cl437 : col 7 = 1 → False := fun a0 =>
    let p0 := fun hu => cl180 hu a0
    cl436 p0
  have cl438 : col 18 = 1 → False := fun a0 =>
    let p0 := fun hu => cl183 hu a0
    cl436 p0
  have cl439 : col 35 = 1 → False := fun a0 =>
    let p0 := fun hu => cl195 hu a0
    cl436 p0
  have cl440 : col 26 = 2 → col 24 ≠ 0 → col 9 ≠ 1 → col 10 ≠ 0 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl286 hu a0
    let p1 := of_not_ne (fun hu => cl42 a3 hu p0)
    let p2 := fun hu => cl282 p1 hu
    let p3 := of_not_ne (fun hu => cl62 hu p2 a4)
    let p4 := fun hu => cl320 p3 hu
    let p5 := fun hu => cl370 hu a0
    let p6 := of_not_ne (fun hu => cl90 p4 hu p5)
    let p7 := fun hu => cl366 p6 hu
    let p8 := fun hu => cl275 hu p3
    let p9 := of_not_ne (fun hu => cl38 p8 a2 hu)
    let p10 := fun hu => cl280 p9 hu
    cl98 a1 p7 p10
  have cl441 : col 26 = 0 → col 8 ≠ 2 → col 24 ≠ 0 → col 9 ≠ 1 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl269 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 hu a1)
    let p2 := fun hu => cl267 p1 hu
    let p3 := of_not_ne (fun hu => cl98 a2 p2 hu)
    let p4 := fun hu => cl280 hu p3
    let p5 := of_not_ne (fun hu => cl38 hu a3 p4)
    let p6 := fun hu => cl275 p5 hu
    let p7 := fun hu => cl368 hu a0
    let p8 := fun hu => cl367 hu p3
    let p9 := of_not_ne (fun hu => cl90 p7 hu p8)
    let p10 := fun hu => cl321 hu p9
    cl62 p6 p10 a4
  have cl442 : col 36 = 2 → col 13 ≠ 1 → col 10 ≠ 0 → col 6 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl307 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu a1 p0)
    let p2 := fun hu => cl212 hu p1
    let p3 := fun hu => cl220 hu a4
    let p4 := of_not_ne (fun hu => cl14 p2 hu p3)
    let p5 := fun hu => cl216 p4 hu
    let p6 := fun hu => cl316 hu a0
    let p7 := of_not_ne (fun hu => cl58 hu p5 p6)
    let p8 := fun hu => cl308 p7 hu
    let p9 := fun hu => cl438 hu
    let p10 := of_not_ne (fun hu => cl74 p8 p9 hu)
    let p11 := fun hu => cl265 hu p10
    let p12 := fun hu => cl311 p7 hu
    let p13 := fun hu => cl210 p4 hu
    let p14 := fun hu => cl334 hu a4
    let p15 := fun hu => cl441 hu p11 p12 p13 p14
    let p16 := fun hu => cl440 hu p12 p13 a2 p14
    let p17 := of_not_ne (fun hu => cl106 p15 hu p16)
    let p18 := fun hu => cl270 hu p17
    let p19 := of_not_ne (fun hu => cl34 hu p18 p11)
    let p20 := fun hu => cl272 p19 hu
    let p21 := fun hu => cl432 hu
    let p22 := fun hu => cl249 hu p17
    let p23 := of_not_ne (fun hu => cl26 a3 p22 hu)
    let p24 := fun hu => cl253 p23 hu
    cl126 p20 p21 p24
  have cl443 : col 37 = 1 → col 38 = 2 → col 39 = 2 → col 28 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl342 hu a0
    let p1 := fun hu => cl346 hu a2
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl338 p2 hu
    let p4 := of_not_ne (fun hu => cl114 p3 hu a3)
    let p5 := fun hu => cl387 p4 hu
    let p6 := fun hu => cl403 hu a1
    let p7 := of_not_ne (fun hu => cl122 hu p5 p6)
    let p8 := fun hu => cl398 p7 hu
    let p9 := fun hu => cl303 hu p4
    let p10 := fun hu => cl408 hu a0
    let p11 := fun hu => cl412 hu a2
    let p12 := of_not_ne (fun hu => cl134 hu p10 p11)
    let p13 := fun hu => cl287 hu p12
    let p14 := fun hu => cl254 hu p12
    let p15 := fun hu => cl442 hu p9 p13 p14 a4
    let p16 := of_not_ne (fun hu => cl146 p8 hu p15)
    let p17 := fun hu => cl381 hu p16
    let p18 := fun hu => cl385 hu a1
    let p19 := of_not_ne (fun hu => cl110 hu p17 p18)
    let p20 := fun hu => cl347 hu p19
    let p21 := fun hu => cl438 hu
    let p22 := of_not_ne (fun hu => cl74 p20 p21 hu)
    let p23 := fun hu => cl265 hu p22
    let p24 := fun hu => cl315 hu p16
    let p25 := fun hu => cl310 hu p22
    let p26 := of_not_ne (fun hu => cl58 hu p24 p25)
    let p27 := fun hu => cl311 p26 hu
    let p28 := fun hu => cl215 hu p26
    let p29 := fun hu => cl220 hu a4
    let p30 := of_not_ne (fun hu => cl14 p28 hu p29)
    let p31 := fun hu => cl210 p30 hu
    let p32 := fun hu => cl328 hu a1
    let p33 := fun hu => cl441 hu p23 p27 p31 p32
    let p34 := fun hu => cl440 hu p27 p31 p13 p32
    let p35 := of_not_ne (fun hu => cl106 p33 hu p34)
    let p36 := fun hu => cl270 hu p35
    let p37 := of_not_ne (fun hu => cl34 hu p36 p23)
    let p38 := fun hu => cl272 p37 hu
    let p39 := fun hu => cl432 hu
    let p40 := fun hu => cl249 hu p35
    let p41 := of_not_ne (fun hu => cl26 p14 p40 hu)
    let p42 := fun hu => cl253 p41 hu
    cl126 p38 p39 p42
  have cl444 : col 14 = 0 → col 36 ≠ 1 → col 13 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl215 hu a0
    let p1 := of_not_ne (fun hu => cl14 p0 hu a3)
    let p2 := fun hu => cl213 p1 hu
    let p3 := fun hu => cl314 a0 hu
    let p4 := of_not_ne (fun hu => cl146 p3 a1 hu)
    let p5 := fun hu => cl307 hu p4
    cl54 a2 p2 p5
  have cl445 : col 31 = 0 → col 6 ≠ 1 → col 19 ≠ 0 → col 5 ≠ 2 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl227 hu a0
    let p2 := fun hu => cl251 hu a0
    let p3 := of_not_ne (fun hu => cl26 p2 a1 hu)
    let p4 := fun hu => cl247 p3 hu
    let p5 := of_not_ne (fun hu => cl78 a2 hu p4)
    let p6 := fun hu => cl225 hu p5
    let p7 := of_not_ne (fun hu => cl18 p1 p6 hu)
    let p8 := fun hu => cl232 p7 hu
    let p9 := of_not_ne (fun hu => cl142 hu p0 p8)
    let p10 := fun hu => cl323 hu p9
    let p11 := fun hu => cl240 hu p5
    let p12 := of_not_ne (fun hu => cl22 hu p11 a3)
    let p13 := fun hu => cl236 p12 hu
    let p14 := fun hu => cl223 p7 hu
    let p15 := of_not_ne (fun hu => cl66 p13 hu p14)
    let p16 := fun hu => cl318 hu p15
    cl62 p10 p16 a4
  have cl446 : col 24 = 2 → col 9 ≠ 0 → col 22 ≠ 1 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl367 hu a0
    let p1 := of_not_ne (fun hu => cl90 hu a2 p0)
    let p2 := fun hu => cl320 hu p1
    let p3 := fun hu => cl280 hu a0
    let p4 := of_not_ne (fun hu => cl38 a1 hu p3)
    let p5 := fun hu => cl276 p4 hu
    cl62 p2 p5 a3
  have cl447 : col 26 = 1 → col 8 ≠ 2 → col 14 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl270 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu p0 a1)
    let p2 := fun hu => cl266 p1 hu
    let p3 := fun hu => cl263 p1 hu
    let p4 := fun hu => cl438 hu
    let p5 := of_not_ne (fun hu => cl74 p3 p4 hu)
    let p6 := fun hu => cl310 hu p5
    let p7 := of_not_ne (fun hu => cl58 a2 hu p6)
    let p8 := fun hu => cl312 p7 hu
    let p9 := of_not_ne (fun hu => cl98 p2 p8 hu)
    let p10 := fun hu => cl216 hu p7
    let p11 := fun hu => cl220 hu a3
    let p12 := of_not_ne (fun hu => cl14 hu p10 p11)
    let p13 := fun hu => cl209 p12 hu
    let p14 := fun hu => cl369 hu a0
    let p15 := fun hu => cl334 hu a3
    cl446 p9 p13 p14 p15
  have cl448 : col 24 = 1 → col 8 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl267 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu p0 a1)
    let p2 := fun hu => cl263 p1 hu
    let p3 := fun hu => cl438 hu
    let p4 := fun hu => cl312 hu a0
    let p5 := of_not_ne (fun hu => cl58 a2 p4 hu)
    let p6 := fun hu => cl310 p5 hu
    cl74 p2 p3 p6
  have cl449 : col 38 = 2 → col 39 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl391 hu a2
    let p1 := fun hu => cl443 hu a0 a1 p0 a3
    let p2 := fun hu => cl415 hu a2
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := fun hu => cl407 hu p3
    let p5 := fun hu => cl412 hu a1
    let p6 := of_not_ne (fun hu => cl134 p4 hu p5)
    let p7 := fun hu => cl288 hu p6
    let p8 := fun hu => cl255 hu p6
    let p9 := fun hu => cl350 hu p3
    let p10 := fun hu => cl244 hu a2
    let p11 := fun hu => cl328 hu a0
    let p12 := fun hu => cl445 hu p8 p9 p10 p11
    let p13 := fun hu => cl432 hu
    let p14 := of_not_ne (fun hu => cl126 p12 p13 hu)
    let p15 := fun hu => cl253 hu p14
    let p16 := of_not_ne (fun hu => cl26 hu p8 p15)
    let p17 := fun hu => cl248 p16 hu
    let p18 := fun hu => cl274 hu p14
    let p19 := fun hu => cl341 hu p3
    let p20 := fun hu => cl346 hu a1
    let p21 := of_not_ne (fun hu => cl70 p19 hu p20)
    let p22 := fun hu => cl339 p21 hu
    let p23 := of_not_ne (fun hu => cl114 hu p22 p0)
    let p24 := fun hu => cl386 p23 hu
    let p25 := fun hu => cl403 hu a0
    let p26 := of_not_ne (fun hu => cl122 p24 hu p25)
    let p27 := fun hu => cl399 p26 hu
    let p28 := fun hu => cl302 hu p23
    let p29 := fun hu => cl220 hu a3
    let p30 := fun hu => cl444 hu p27 p28 p29
    let p31 := fun hu => cl447 hu p18 p30 a3
    let p32 := of_not_ne (fun hu => cl106 p17 p31 hu)
    let p33 := fun hu => cl286 hu p32
    let p34 := of_not_ne (fun hu => cl42 hu p7 p33)
    let p35 := fun hu => cl281 p34 hu
    let p36 := of_not_ne (fun hu => cl62 p35 hu p11)
    let p37 := fun hu => cl321 p36 hu
    let p38 := fun hu => cl370 hu p32
    let p39 := of_not_ne (fun hu => cl90 hu p37 p38)
    let p40 := fun hu => cl365 p39 hu
    let p41 := fun hu => cl448 hu p18 p30
    let p42 := of_not_ne (fun hu => cl98 p40 p41 hu)
    let p43 := of_not_ne (fun hu => cl446 p42 hu p37 p11)
    let p44 := fun hu => cl209 hu p43
    let p45 := fun hu => cl313 hu p42
    let p46 := of_not_ne (fun hu => cl58 p30 hu p45)
    let p47 := fun hu => cl216 hu p46
    cl14 p44 p47 p29
  have cl450 : col 14 = 1 → col 24 = 2 → col 38 ≠ 2 → col 28 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl216 hu a0
    let p1 := fun hu => cl220 hu a4
    let p2 := of_not_ne (fun hu => cl14 hu p0 p1)
    let p3 := fun hu => cl209 p2 hu
    let p4 := fun hu => cl280 hu a1
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl276 p5 hu
    let p7 := fun hu => cl334 hu a4
    let p8 := of_not_ne (fun hu => cl62 hu p6 p7)
    let p9 := fun hu => cl326 p8 hu
    let p10 := of_not_ne (fun hu => cl154 p9 hu a2)
    let p11 := fun hu => cl402 hu p10
    let p12 := fun hu => cl384 hu p10
    let p13 := fun hu => cl257 hu p8
    let p14 := fun hu => cl437 hu
    let p15 := of_not_ne (fun hu => cl30 p13 p14 hu)
    let p16 := fun hu => cl262 p15 hu
    let p17 := of_not_ne (fun hu => cl110 hu p12 p16)
    let p18 := fun hu => cl380 p17 hu
    let p19 := fun hu => cl315 a0 hu
    let p20 := of_not_ne (fun hu => cl146 p18 p19 hu)
    let p21 := fun hu => cl400 hu p20
    let p22 := of_not_ne (fun hu => cl122 hu p11 p21)
    let p23 := fun hu => cl386 hu p22
    let p24 := fun hu => cl212 p2 hu
    let p25 := fun hu => cl307 hu p20
    let p26 := of_not_ne (fun hu => cl54 p24 hu p25)
    let p27 := fun hu => cl303 p26 hu
    cl114 p23 p27 a3
  have cl451 : col 24 = 2 → col 38 ≠ 2 → col 28 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl450 hu a0 a1 a2 a3
    let p1 := fun hu => cl313 hu a0
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl215 hu p2
    let p4 := fun hu => cl220 hu a3
    let p5 := of_not_ne (fun hu => cl14 p3 hu p4)
    let p6 := fun hu => cl210 p5 hu
    let p7 := fun hu => cl280 hu a0
    let p8 := of_not_ne (fun hu => cl38 hu p6 p7)
    let p9 := fun hu => cl275 p8 hu
    let p10 := fun hu => cl334 hu a3
    let p11 := of_not_ne (fun hu => cl62 p9 hu p10)
    let p12 := fun hu => cl327 p11 hu
    let p13 := of_not_ne (fun hu => cl154 hu p12 a1)
    let p14 := fun hu => cl383 hu p13
    let p15 := fun hu => cl308 p2 hu
    let p16 := fun hu => cl438 hu
    let p17 := of_not_ne (fun hu => cl74 p15 p16 hu)
    let p18 := fun hu => cl349 p17 hu
    let p19 := of_not_ne (fun hu => cl110 p14 hu p18)
    let p20 := fun hu => cl381 p19 hu
    let p21 := of_not_ne (fun hu => cl444 p2 p20 hu p4)
    let p22 := fun hu => cl302 p21 hu
    let p23 := of_not_ne (fun hu => cl114 p22 hu a2)
    let p24 := fun hu => cl401 hu p13
    let p25 := fun hu => cl314 p2 hu
    let p26 := of_not_ne (fun hu => cl146 p25 p20 hu)
    let p27 := fun hu => cl400 hu p26
    let p28 := of_not_ne (fun hu => cl122 p24 hu p27)
    cl387 p23 p28
  have cl452 : col 36 ≠ 1 → col 14 = 0 → col 39 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl314 a1 hu
    let p1 := of_not_ne (fun hu => cl146 p0 a0 hu)
    let p2 := fun hu => cl220 hu a4
    let p3 := of_not_ne (fun hu => cl444 a1 a0 hu p2)
    let p4 := fun hu => cl55 p3 hu
    let p5 := fun hu => cl302 p3 hu
    let p6 := fun hu => cl391 hu a3
    let p7 := of_not_ne (fun hu => cl114 p5 hu p6)
    let p8 := fun hu => cl387 p7 hu
    let p9 := fun hu => cl400 hu p1
    let p10 := of_not_ne (fun hu => cl122 hu p8 p9)
    let p11 := fun hu => cl401 p10 hu
    let p12 := fun hu => cl449 hu a2 a3 a4
    let p13 := of_not_ne (fun hu => cl154 p11 hu p12)
    let p14 := fun hu => cl327 hu p13
    let p15 := fun hu => cl331 hu a2
    let p16 := of_not_ne (fun hu => cl62 hu p14 p15)
    let p17 := fun hu => cl281 hu p16
    let p18 := fun hu => cl339 hu p7
    let p19 := fun hu => cl346 hu a2
    let p20 := of_not_ne (fun hu => cl70 hu p18 p19)
    let p21 := fun hu => cl341 p20 hu
    let p22 := fun hu => cl415 hu a3
    let p23 := of_not_ne (fun hu => cl150 p21 hu p22)
    let p24 := fun hu => cl408 hu p23
    let p25 := fun hu => cl412 hu a2
    let p26 := of_not_ne (fun hu => cl134 hu p24 p25)
    let p27 := fun hu => cl254 hu p26
    cl442 p1 p4 p17 p27 a4
  have cl453 : col 14 = 0 → col 24 ≠ 0 → col 39 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl308 a0 hu
    let p1 := fun hu => cl438 hu
    let p2 := of_not_ne (fun hu => cl74 p0 p1 hu)
    let p3 := fun hu => cl265 hu p2
    let p4 := fun hu => cl215 hu a0
    let p5 := fun hu => cl220 hu a4
    let p6 := of_not_ne (fun hu => cl14 p4 hu p5)
    let p7 := fun hu => cl210 p6 hu
    let p8 := fun hu => cl331 hu a2
    let p9 := fun hu => cl441 hu p3 a1 p7 p8
    let p10 := of_not_ne (fun hu => cl452 hu a0 a2 a3 a4)
    let p11 := fun hu => cl381 hu p10
    let p12 := fun hu => cl349 p2 hu
    let p13 := of_not_ne (fun hu => cl110 hu p11 p12)
    let p14 := fun hu => cl383 p13 hu
    let p15 := fun hu => cl449 hu a2 a3 a4
    let p16 := of_not_ne (fun hu => cl154 p14 hu p15)
    let p17 := fun hu => cl327 hu p16
    let p18 := of_not_ne (fun hu => cl62 hu p17 p8)
    let p19 := fun hu => cl281 hu p18
    let p20 := fun hu => cl440 hu a1 p7 p19 p8
    let p21 := of_not_ne (fun hu => cl106 p9 hu p20)
    let p22 := fun hu => cl249 hu p21
    let p23 := fun hu => cl391 hu a3
    let p24 := fun hu => cl451 hu p15 p23 a4
    let p25 := of_not_ne (fun hu => cl98 a1 hu p24)
    let p26 := fun hu => cl267 hu p25
    let p27 := of_not_ne (fun hu => cl34 hu p26 p3)
    let p28 := fun hu => cl272 p27 hu
    let p29 := fun hu => cl432 hu
    let p30 := of_not_ne (fun hu => cl126 p28 p29 hu)
    let p31 := fun hu => cl253 hu p30
    let p32 := of_not_ne (fun hu => cl26 hu p22 p31)
    let p33 := fun hu => cl254 p32 hu
    let p34 := fun hu => cl412 hu a2
    let p35 := of_not_ne (fun hu => cl134 p33 hu p34)
    let p36 := fun hu => cl408 p35 hu
    let p37 := fun hu => cl415 hu a3
    let p38 := of_not_ne (fun hu => cl150 hu p36 p37)
    let p39 := fun hu => cl341 hu p38
    let p40 := fun hu => cl346 hu a2
    let p41 := of_not_ne (fun hu => cl70 p39 hu p40)
    let p42 := fun hu => cl339 p41 hu
    let p43 := of_not_ne (fun hu => cl114 hu p42 p23)
    let p44 := fun hu => cl386 p43 hu
    let p45 := fun hu => cl399 hu p10
    let p46 := fun hu => cl170 hu p18
    let p47 := fun hu => cl174 hu p41
    let p48 := of_not_ne (fun hu => cl2 p46 p47 hu)
    let p49 := fun hu => cl178 p48 hu
    cl122 p44 p45 p49
  have cl454 : col 37 = 0 → col 31 = 0 → col 33 ≠ 2 → col 5 ≠ 2 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := of_not_ne (fun hu => cl445 a1 hu p0 a3 a4)
    let p2 := fun hu => cl407 hu a0
    let p3 := of_not_ne (fun hu => cl134 p2 hu a2)
    cl255 p1 p3
  have cl455 : col 15 = 1 → col 30 ≠ 1 → col 0 ≠ 0 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl327 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu p0 a3)
    let p2 := fun hu => cl401 hu p1
    let p3 := fun hu => cl171 hu a0
    let p4 := of_not_ne (fun hu => cl2 a2 p3 hu)
    let p5 := fun hu => cl178 p4 hu
    cl122 p2 a1 p5
  have cl456 : col 24 ≠ 0 → col 39 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl449 hu a1 a2 a3
    let p2 := fun hu => cl391 hu a2
    let p3 := fun hu => cl451 hu p1 p2 a3
    let p4 := of_not_ne (fun hu => cl98 a0 hu p3)
    let p5 := fun hu => cl453 hu a0 a1 a2 a3
    let p6 := of_not_ne (fun hu => cl448 p4 hu p5)
    let p7 := fun hu => cl265 p6 hu
    let p8 := of_not_ne (fun hu => cl74 hu p0 p7)
    let p9 := fun hu => cl347 p8 hu
    let p10 := fun hu => cl432 hu
    let p11 := fun hu => cl274 p6 hu
    let p12 := of_not_ne (fun hu => cl126 hu p10 p11)
    let p13 := fun hu => cl412 hu a1
    let p14 := fun hu => cl244 hu a2
    let p15 := fun hu => cl331 hu a1
    let p16 := fun hu => cl454 hu p12 p13 p14 p15
    let p17 := fun hu => cl415 hu a2
    let p18 := of_not_ne (fun hu => cl150 p16 hu p17)
    let p19 := fun hu => cl342 hu p18
    let p20 := fun hu => cl346 hu a1
    let p21 := of_not_ne (fun hu => cl70 hu p19 p20)
    let p22 := fun hu => cl338 p21 hu
    let p23 := of_not_ne (fun hu => cl114 p22 hu p2)
    let p24 := fun hu => cl387 p23 hu
    let p25 := fun hu => cl173 hu p21
    let p26 := fun hu => cl455 hu p24 p25 p1
    let p27 := of_not_ne (fun hu => cl62 hu p26 p15)
    let p28 := fun hu => cl326 p27 hu
    let p29 := of_not_ne (fun hu => cl154 p28 hu p1)
    let p30 := fun hu => cl384 hu p29
    let p31 := fun hu => cl257 hu p27
    let p32 := fun hu => cl437 hu
    let p33 := of_not_ne (fun hu => cl30 p31 p32 hu)
    let p34 := fun hu => cl262 p33 hu
    cl110 p9 p30 p34
  have cl457 : col 28 = 1 → col 14 ≠ 0 → col 38 ≠ 2 → col 33 ≠ 2 → col 17 ≠ 2 → col 37 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl387 a0 hu
    let p1 := fun hu => cl339 hu a0
    let p2 := of_not_ne (fun hu => cl70 hu p1 a4)
    let p3 := fun hu => cl173 hu p2
    let p4 := fun hu => cl455 hu p0 p3 a2
    let p5 := fun hu => cl334 hu a6
    let p6 := of_not_ne (fun hu => cl62 hu p4 p5)
    let p7 := fun hu => cl326 p6 hu
    let p8 := of_not_ne (fun hu => cl154 p7 hu a2)
    let p9 := fun hu => cl384 hu p8
    let p10 := fun hu => cl257 hu p6
    let p11 := fun hu => cl437 hu
    let p12 := of_not_ne (fun hu => cl30 p10 p11 hu)
    let p13 := fun hu => cl262 p12 hu
    let p14 := of_not_ne (fun hu => cl110 hu p9 p13)
    let p15 := fun hu => cl380 p14 hu
    let p16 := fun hu => cl303 hu a0
    let p17 := fun hu => cl281 hu p6
    let p18 := fun hu => cl341 p2 hu
    let p19 := of_not_ne (fun hu => cl150 p18 hu a5)
    let p20 := fun hu => cl408 hu p19
    let p21 := of_not_ne (fun hu => cl134 hu p20 a3)
    let p22 := fun hu => cl254 hu p21
    let p23 := fun hu => cl442 hu p16 p17 p22 a6
    let p24 := of_not_ne (fun hu => cl146 p15 hu p23)
    let p25 := fun hu => cl315 hu p24
    let p26 := fun hu => cl347 hu p14
    let p27 := fun hu => cl438 hu
    let p28 := of_not_ne (fun hu => cl74 p26 p27 hu)
    let p29 := fun hu => cl310 hu p28
    cl58 a1 p25 p29
  have cl458 : col 39 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl456 hu a0 a1 a2)
    let p1 := fun hu => cl311 hu p0
    let p2 := fun hu => cl449 hu a0 a1 a2
    let p3 := fun hu => cl412 hu a0
    let p4 := fun hu => cl346 hu a0
    let p5 := fun hu => cl415 hu a1
    let p6 := fun hu => cl457 hu p1 p2 p3 p4 p5 a2
    let p7 := fun hu => cl391 hu a1
    let p8 := of_not_ne (fun hu => cl114 hu p6 p7)
    let p9 := fun hu => cl338 hu p8
    let p10 := of_not_ne (fun hu => cl70 p9 hu p4)
    let p11 := fun hu => cl342 p10 hu
    let p12 := of_not_ne (fun hu => cl150 hu p11 p5)
    let p13 := fun hu => cl407 hu p12
    let p14 := of_not_ne (fun hu => cl134 p13 hu p3)
    let p15 := fun hu => cl288 hu p14
    let p16 := fun hu => cl255 hu p14
    let p17 := fun hu => cl244 hu a1
    let p18 := fun hu => cl331 hu a0
    let p19 := fun hu => cl454 p12 hu p3 p17 p18
    let p20 := fun hu => cl432 hu
    let p21 := of_not_ne (fun hu => cl126 p19 p20 hu)
    let p22 := fun hu => cl253 hu p21
    let p23 := of_not_ne (fun hu => cl26 hu p16 p22)
    let p24 := fun hu => cl248 p23 hu
    let p25 := fun hu => cl274 hu p21
    let p26 := fun hu => cl447 hu p25 p1 a2
    let p27 := of_not_ne (fun hu => cl106 p24 p26 hu)
    let p28 := fun hu => cl286 hu p27
    let p29 := of_not_ne (fun hu => cl42 hu p15 p28)
    let p30 := fun hu => cl281 p29 hu
    let p31 := fun hu => cl365 hu p0
    let p32 := fun hu => cl370 hu p27
    let p33 := of_not_ne (fun hu => cl90 p31 hu p32)
    let p34 := fun hu => cl321 hu p33
    cl62 p30 p34 p18
  have cl459 : col 15 = 0 → col 28 = 0 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl326 a0 hu
    let p1 := fun hu => cl386 a1 hu
    let p2 := fun hu => cl170 hu a0
    let p3 := fun hu => cl338 hu a1
    let p4 := fun hu => cl329 a0 hu
    let p5 := fun hu => cl458 hu a2 a3
    let p6 := of_not_ne (fun hu => cl158 p4 hu p5)
    let p7 := fun hu => cl345 hu p6
    let p8 := of_not_ne (fun hu => cl70 p3 p7 hu)
    let p9 := fun hu => cl175 hu p8
    let p10 := of_not_ne (fun hu => cl2 p2 hu p9)
    let p11 := fun hu => cl177 p10 hu
    let p12 := of_not_ne (fun hu => cl122 p1 p11 hu)
    let p13 := fun hu => cl403 p12 hu
    let p14 := of_not_ne (fun hu => cl154 p0 hu p13)
    let p15 := fun hu => cl384 hu p14
    let p16 := fun hu => cl257 hu a0
    let p17 := fun hu => cl437 hu
    let p18 := of_not_ne (fun hu => cl30 p16 p17 hu)
    let p19 := fun hu => cl262 p18 hu
    let p20 := of_not_ne (fun hu => cl110 hu p15 p19)
    let p21 := fun hu => cl347 hu p20
    let p22 := fun hu => cl438 hu
    let p23 := of_not_ne (fun hu => cl74 p21 p22 hu)
    let p24 := fun hu => cl265 hu p23
    let p25 := fun hu => cl380 p20 hu
    let p26 := fun hu => cl400 p12 hu
    let p27 := of_not_ne (fun hu => cl146 p25 hu p26)
    let p28 := fun hu => cl315 hu p27
    let p29 := fun hu => cl310 hu p23
    let p30 := of_not_ne (fun hu => cl58 hu p28 p29)
    let p31 := fun hu => cl311 p30 hu
    let p32 := fun hu => cl215 hu p30
    let p33 := fun hu => cl220 hu a3
    let p34 := of_not_ne (fun hu => cl14 p32 hu p33)
    let p35 := fun hu => cl210 p34 hu
    let p36 := fun hu => cl64 a0 hu
    let p37 := fun hu => cl441 hu p24 p31 p35 p36
    let p38 := fun hu => cl281 hu a0
    let p39 := fun hu => cl440 hu p31 p35 p38 p36
    let p40 := of_not_ne (fun hu => cl106 p37 hu p39)
    let p41 := fun hu => cl249 hu p40
    let p42 := fun hu => cl116 a1 hu
    let p43 := fun hu => cl451 hu p13 p42 a3
    let p44 := of_not_ne (fun hu => cl98 p31 hu p43)
    let p45 := fun hu => cl267 hu p44
    let p46 := of_not_ne (fun hu => cl34 hu p45 p24)
    let p47 := fun hu => cl272 p46 hu
    let p48 := fun hu => cl432 hu
    let p49 := of_not_ne (fun hu => cl126 p47 p48 hu)
    let p50 := fun hu => cl253 hu p49
    let p51 := of_not_ne (fun hu => cl26 hu p41 p50)
    let p52 := fun hu => cl411 hu p6
    let p53 := fun hu => cl285 hu p40
    let p54 := of_not_ne (fun hu => cl42 p38 p53 hu)
    let p55 := fun hu => cl289 p54 hu
    let p56 := of_not_ne (fun hu => cl134 hu p52 p55)
    cl254 p51 p56
  have cl460 : col 14 = 0 → col 27 ≠ 0 → col 13 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl444 a0 hu a2 a3)
    let p1 := fun hu => cl381 hu p0
    let p2 := fun hu => cl308 a0 hu
    let p3 := fun hu => cl438 hu
    let p4 := of_not_ne (fun hu => cl74 p2 p3 hu)
    let p5 := fun hu => cl349 p4 hu
    cl110 a1 p1 p5
  have cl461 : col 33 ≠ 2 → col 14 ≠ 0 → col 24 ≠ 2 → col 15 = 1 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl330 a3 hu
    let p1 := fun hu => cl458 hu a4 a5
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl410 hu p2
    let p4 := of_not_ne (fun hu => cl134 p3 hu a0)
    let p5 := fun hu => cl255 hu p4
    let p6 := fun hu => cl408 p4 hu
    let p7 := fun hu => cl415 hu a4
    let p8 := of_not_ne (fun hu => cl150 hu p6 p7)
    let p9 := fun hu => cl350 hu p8
    let p10 := fun hu => cl244 hu a4
    let p11 := fun hu => cl65 a3 hu
    let p12 := fun hu => cl445 hu p5 p9 p10 p11
    let p13 := fun hu => cl432 hu
    let p14 := of_not_ne (fun hu => cl126 p12 p13 hu)
    let p15 := fun hu => cl274 hu p14
    let p16 := fun hu => cl448 hu p15 a1
    let p17 := of_not_ne (fun hu => cl98 hu p16 a2)
    let p18 := fun hu => cl365 hu p17
    let p19 := fun hu => cl321 a3 hu
    let p20 := of_not_ne (fun hu => cl90 p18 p19 hu)
    let p21 := fun hu => cl253 hu p14
    let p22 := of_not_ne (fun hu => cl26 hu p5 p21)
    let p23 := fun hu => cl248 p22 hu
    let p24 := fun hu => cl447 hu p15 a1 a5
    let p25 := of_not_ne (fun hu => cl106 p23 p24 hu)
    cl370 p20 p25
  have cl462 : col 26 = 1 → col 6 ≠ 2 → col 14 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl249 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu p0 a1)
    let p2 := fun hu => cl251 p1 hu
    let p3 := fun hu => cl432 hu
    let p4 := of_not_ne (fun hu => cl447 a0 hu a2 a3)
    let p5 := fun hu => cl274 p4 hu
    cl126 p2 p3 p5
  have cl463 : col 38 ≠ 2 → col 28 = 0 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl459 hu a1 a2 a3
    let p1 := fun hu => cl334 hu a3
    let p2 := of_not_ne (fun hu => cl62 p0 hu p1)
    let p3 := fun hu => cl321 p2 hu
    let p4 := fun hu => cl282 hu p2
    let p5 := fun hu => cl327 p2 hu
    let p6 := of_not_ne (fun hu => cl154 hu p5 a0)
    let p7 := fun hu => cl383 hu p6
    let p8 := fun hu => cl302 hu a1
    let p9 := fun hu => cl220 hu a3
    let p10 := fun hu => cl460 hu p7 p8 p9
    let p11 := fun hu => cl116 a1 hu
    let p12 := fun hu => cl451 hu a0 p11 a3
    let p13 := of_not_ne (fun hu => cl461 hu p10 p12 p2 a2 a3)
    let p14 := fun hu => cl289 hu p13
    let p15 := of_not_ne (fun hu => cl42 hu p4 p14)
    let p16 := fun hu => cl284 p15 hu
    let p17 := fun hu => cl256 hu p13
    let p18 := fun hu => cl462 hu p17 p10 a3
    let p19 := of_not_ne (fun hu => cl106 p16 p18 hu)
    let p20 := fun hu => cl370 hu p19
    let p21 := of_not_ne (fun hu => cl90 hu p3 p20)
    let p22 := fun hu => cl271 hu p19
    let p23 := fun hu => cl448 hu p22 p10
    let p24 := of_not_ne (fun hu => cl98 hu p23 p12)
    cl365 p21 p24
  have cl464 : col 24 = 2 → col 14 ≠ 0 → col 22 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl334 hu a3
    let p1 := of_not_ne (fun hu => cl446 a0 hu a2 p0)
    let p2 := fun hu => cl209 hu p1
    let p3 := fun hu => cl313 hu a0
    let p4 := of_not_ne (fun hu => cl58 a1 hu p3)
    let p5 := fun hu => cl216 hu p4
    let p6 := fun hu => cl220 hu a3
    cl14 p2 p5 p6
  have cl465 : col 28 = 0 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl459 hu a0 a1 a2
    let p1 := fun hu => cl334 hu a2
    let p2 := of_not_ne (fun hu => cl62 p0 hu p1)
    let p3 := fun hu => cl321 p2 hu
    let p4 := fun hu => cl282 hu p2
    let p5 := fun hu => cl386 a0 hu
    let p6 := of_not_ne (fun hu => cl463 hu a0 a1 a2)
    let p7 := fun hu => cl403 hu p6
    let p8 := of_not_ne (fun hu => cl122 p5 hu p7)
    let p9 := fun hu => cl399 p8 hu
    let p10 := fun hu => cl302 hu a0
    let p11 := fun hu => cl220 hu a2
    let p12 := fun hu => cl444 hu p9 p10 p11
    let p13 := fun hu => cl464 hu p12 p3 a2
    let p14 := of_not_ne (fun hu => cl461 hu p12 p13 p2 a1 a2)
    let p15 := fun hu => cl289 hu p14
    let p16 := of_not_ne (fun hu => cl42 hu p4 p15)
    let p17 := fun hu => cl284 p16 hu
    let p18 := fun hu => cl256 hu p14
    let p19 := fun hu => cl462 hu p18 p12 a2
    let p20 := of_not_ne (fun hu => cl106 p17 p19 hu)
    let p21 := fun hu => cl370 hu p20
    let p22 := of_not_ne (fun hu => cl90 hu p3 p21)
    let p23 := fun hu => cl271 hu p20
    let p24 := fun hu => cl448 hu p23 p12
    let p25 := of_not_ne (fun hu => cl98 hu p24 p13)
    cl365 p22 p25
  have cl466 : col 15 = 1 → col 14 ≠ 0 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl321 a0 hu
    let p1 := fun hu => cl282 hu a0
    let p2 := fun hu => cl464 hu a1 p0 a3
    let p3 := of_not_ne (fun hu => cl461 hu a1 p2 a0 a2 a3)
    let p4 := fun hu => cl289 hu p3
    let p5 := of_not_ne (fun hu => cl42 hu p1 p4)
    let p6 := fun hu => cl284 p5 hu
    let p7 := fun hu => cl256 hu p3
    let p8 := fun hu => cl462 hu p7 a1 a3
    let p9 := of_not_ne (fun hu => cl106 p6 p8 hu)
    let p10 := fun hu => cl370 hu p9
    let p11 := of_not_ne (fun hu => cl90 hu p0 p10)
    let p12 := fun hu => cl271 hu p9
    let p13 := fun hu => cl448 hu p12 a1
    let p14 := of_not_ne (fun hu => cl98 hu p13 p2)
    cl365 p11 p14
  have cl467 : col 36 = 0 → col 15 = 0 → col 30 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl380 hu a0
    let p1 := fun hu => cl257 hu a1
    let p2 := fun hu => cl437 hu
    let p3 := of_not_ne (fun hu => cl30 p1 p2 hu)
    let p4 := fun hu => cl262 p3 hu
    let p5 := of_not_ne (fun hu => cl110 p0 hu p4)
    let p6 := fun hu => cl326 a1 hu
    let p7 := fun hu => cl398 hu a0
    let p8 := of_not_ne (fun hu => cl122 p7 a2 hu)
    let p9 := fun hu => cl403 p8 hu
    let p10 := of_not_ne (fun hu => cl154 p6 hu p9)
    cl384 p5 p10
  have cl468 : col 36 = 1 → col 27 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl381 hu a0
    let p1 := of_not_ne (fun hu => cl110 hu p0 a1)
    let p2 := fun hu => cl347 hu p1
    let p3 := fun hu => cl438 hu
    let p4 := fun hu => cl315 hu a0
    let p5 := of_not_ne (fun hu => cl58 a2 p4 hu)
    let p6 := fun hu => cl310 p5 hu
    cl74 p2 p3 p6
  have cl469 : col 14 ≠ 0 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl465 hu a1 a2
    let p1 := fun hu => cl391 hu a1
    let p2 := of_not_ne (fun hu => cl114 p0 hu p1)
    let p3 := fun hu => cl303 hu p2
    let p4 := fun hu => cl466 hu a0 a1 a2
    let p5 := fun hu => cl334 hu a2
    let p6 := of_not_ne (fun hu => cl62 hu p4 p5)
    let p7 := fun hu => cl387 p2 hu
    let p8 := fun hu => cl467 hu p6 p7
    let p9 := fun hu => cl257 hu p6
    let p10 := fun hu => cl437 hu
    let p11 := of_not_ne (fun hu => cl30 p9 p10 hu)
    let p12 := fun hu => cl262 p11 hu
    let p13 := fun hu => cl468 hu p12 a0
    let p14 := of_not_ne (fun hu => cl146 p8 p13 hu)
    let p15 := fun hu => cl307 hu p14
    let p16 := of_not_ne (fun hu => cl54 hu p3 p15)
    let p17 := fun hu => cl212 hu p16
    let p18 := fun hu => cl316 hu p14
    let p19 := of_not_ne (fun hu => cl58 a0 hu p18)
    let p20 := fun hu => cl216 hu p19
    let p21 := fun hu => cl220 hu a2
    cl14 p17 p20 p21
  have cl470 : col 15 = 0 → col 36 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl281 hu a0
    let p1 := fun hu => cl465 hu a2 a3
    let p2 := fun hu => cl391 hu a2
    let p3 := of_not_ne (fun hu => cl114 p1 hu p2)
    let p4 := fun hu => cl303 hu p3
    let p5 := of_not_ne (fun hu => cl442 a1 p4 p0 hu a3)
    let p6 := fun hu => cl248 p5 hu
    let p7 := of_not_ne (fun hu => cl469 hu a2 a3)
    let p8 := fun hu => cl311 p7 hu
    let p9 := fun hu => cl215 hu p7
    let p10 := fun hu => cl220 hu a3
    let p11 := of_not_ne (fun hu => cl14 p9 hu p10)
    let p12 := fun hu => cl210 p11 hu
    let p13 := fun hu => cl64 a0 hu
    let p14 := fun hu => cl440 hu p8 p12 p0 p13
    let p15 := of_not_ne (fun hu => cl106 p6 hu p14)
    let p16 := fun hu => cl285 hu p15
    let p17 := fun hu => cl254 p5 hu
    let p18 := fun hu => cl329 a0 hu
    let p19 := fun hu => cl458 hu a2 a3
    let p20 := of_not_ne (fun hu => cl158 p18 hu p19)
    let p21 := fun hu => cl411 hu p20
    let p22 := of_not_ne (fun hu => cl134 p17 p21 hu)
    let p23 := fun hu => cl289 hu p22
    cl42 p0 p16 p23
  have cl471 : col 36 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl465 hu a1 a2
    let p1 := fun hu => cl391 hu a1
    let p2 := of_not_ne (fun hu => cl114 p0 hu p1)
    let p3 := fun hu => cl387 p2 hu
    let p4 := fun hu => cl400 hu a0
    let p5 := of_not_ne (fun hu => cl122 hu p3 p4)
    let p6 := fun hu => cl176 hu p5
    let p7 := fun hu => cl470 hu a0 a1 a2
    let p8 := fun hu => cl334 hu a2
    let p9 := of_not_ne (fun hu => cl62 p7 hu p8)
    let p10 := fun hu => cl171 hu p9
    let p11 := of_not_ne (fun hu => cl2 p6 p10 hu)
    let p12 := fun hu => cl330 p9 hu
    let p13 := fun hu => cl458 hu a1 a2
    let p14 := of_not_ne (fun hu => cl158 hu p12 p13)
    let p15 := fun hu => cl344 hu p14
    let p16 := fun hu => cl339 hu p2
    let p17 := of_not_ne (fun hu => cl70 p15 p16 hu)
    cl175 p11 p17
  have cl472 : col 15 = 1 → col 38 ≠ 0 → col 30 ≠ 1 → col 17 ≠ 1 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl327 a0 hu
    let p1 := of_not_ne (fun hu => cl154 a1 p0 hu)
    let p2 := fun hu => cl403 hu p1
    let p3 := of_not_ne (fun hu => cl122 hu a2 p2)
    let p4 := fun hu => cl176 hu p3
    let p5 := fun hu => cl171 hu a0
    let p6 := fun hu => cl330 a0 hu
    let p7 := of_not_ne (fun hu => cl158 hu p6 a4)
    let p8 := fun hu => cl344 hu p7
    let p9 := of_not_ne (fun hu => cl70 p8 a3 hu)
    let p10 := fun hu => cl175 hu p9
    cl2 p4 p5 p10
  have cl473 : col 40 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl469 hu a0 a1)
    let p1 := fun hu => cl314 p0 hu
    let p2 := fun hu => cl471 hu a0 a1
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl381 hu p3
    let p5 := fun hu => cl308 p0 hu
    let p6 := fun hu => cl438 hu
    let p7 := of_not_ne (fun hu => cl74 p5 p6 hu)
    let p8 := fun hu => cl349 p7 hu
    let p9 := of_not_ne (fun hu => cl110 hu p4 p8)
    let p10 := fun hu => cl383 p9 hu
    let p11 := fun hu => cl465 hu a0 a1
    let p12 := fun hu => cl391 hu a0
    let p13 := of_not_ne (fun hu => cl114 p11 hu p12)
    let p14 := fun hu => cl387 p13 hu
    let p15 := fun hu => cl339 hu p13
    let p16 := fun hu => cl458 hu a0 a1
    let p17 := fun hu => cl472 hu p10 p14 p15 p16
    let p18 := fun hu => cl334 hu a1
    let p19 := of_not_ne (fun hu => cl62 hu p17 p18)
    let p20 := fun hu => cl329 p19 hu
    let p21 := of_not_ne (fun hu => cl158 p20 hu p16)
    let p22 := fun hu => cl411 hu p21
    let p23 := fun hu => cl281 hu p19
    let p24 := fun hu => cl265 hu p7
    let p25 := fun hu => cl311 p0 hu
    let p26 := fun hu => cl215 hu p0
    let p27 := fun hu => cl220 hu a1
    let p28 := of_not_ne (fun hu => cl14 p26 hu p27)
    let p29 := fun hu => cl210 p28 hu
    let p30 := fun hu => cl441 hu p24 p25 p29 p18
    let p31 := fun hu => cl440 hu p25 p29 p23 p18
    let p32 := of_not_ne (fun hu => cl106 p30 hu p31)
    let p33 := fun hu => cl285 hu p32
    let p34 := of_not_ne (fun hu => cl42 p23 p33 hu)
    let p35 := fun hu => cl289 p34 hu
    let p36 := of_not_ne (fun hu => cl134 hu p22 p35)
    let p37 := fun hu => cl254 hu p36
    let p38 := fun hu => cl249 hu p32
    let p39 := fun hu => cl270 hu p32
    let p40 := of_not_ne (fun hu => cl34 hu p39 p24)
    let p41 := fun hu => cl272 p40 hu
    let p42 := fun hu => cl432 hu
    let p43 := of_not_ne (fun hu => cl126 p41 p42 hu)
    let p44 := fun hu => cl253 hu p43
    cl26 p37 p38 p44
  have cl474 : col 36 = 1 → col 8 ≠ 2 → col 39 = 1 → col 15 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl411 hu a2
    let p1 := fun hu => cl281 hu a3
    let p2 := fun hu => cl257 hu a3
    let p3 := fun hu => cl437 hu
    let p4 := of_not_ne (fun hu => cl30 p2 p3 hu)
    let p5 := fun hu => cl262 p4 hu
    let p6 := of_not_ne (fun hu => cl468 a0 p5 hu)
    let p7 := fun hu => cl311 p6 hu
    let p8 := fun hu => cl215 hu p6
    let p9 := fun hu => cl220 hu a4
    let p10 := of_not_ne (fun hu => cl14 p8 hu p9)
    let p11 := fun hu => cl210 p10 hu
    let p12 := fun hu => cl64 a3 hu
    let p13 := fun hu => cl441 hu a1 p7 p11 p12
    let p14 := fun hu => cl440 hu p7 p11 p1 p12
    let p15 := of_not_ne (fun hu => cl106 p13 hu p14)
    let p16 := fun hu => cl285 hu p15
    let p17 := of_not_ne (fun hu => cl42 p1 p16 hu)
    let p18 := fun hu => cl289 p17 hu
    let p19 := of_not_ne (fun hu => cl134 hu p0 p18)
    let p20 := fun hu => cl431 hu
    let p21 := fun hu => cl473 hu a4
    let p22 := of_not_ne (fun hu => cl162 p20 hu p21)
    let p23 := fun hu => cl414 hu p22
    let p24 := fun hu => cl390 hu p22
    let p25 := fun hu => cl204 hu p22
    let p26 := fun hu => cl208 hu a4
    let p27 := of_not_ne (fun hu => cl10 hu p25 p26)
    let p28 := fun hu => cl200 p27 hu
    let p29 := fun hu => cl306 hu a0
    let p30 := of_not_ne (fun hu => cl54 p28 p29 hu)
    let p31 := fun hu => cl304 p30 hu
    let p32 := of_not_ne (fun hu => cl114 hu p24 p31)
    let p33 := fun hu => cl338 hu p32
    let p34 := fun hu => cl345 hu a2
    let p35 := of_not_ne (fun hu => cl70 p33 p34 hu)
    let p36 := fun hu => cl343 p35 hu
    let p37 := of_not_ne (fun hu => cl150 hu p23 p36)
    cl407 p19 p37
  have cl475 : col 19 = 0 → col 15 = 0 → col 5 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl224 hu a0
    let p1 := fun hu => cl323 a1 hu
    let p2 := fun hu => cl439 hu
    let p3 := of_not_ne (fun hu => cl142 p1 p2 hu)
    let p4 := fun hu => cl232 hu p3
    let p5 := of_not_ne (fun hu => cl18 p0 hu p4)
    let p6 := fun hu => cl317 a1 hu
    let p7 := fun hu => cl239 hu a0
    let p8 := of_not_ne (fun hu => cl22 p7 a2 hu)
    let p9 := fun hu => cl238 p8 hu
    let p10 := of_not_ne (fun hu => cl66 p6 hu p9)
    cl222 p5 p10
  have cl476 : col 37 = 2 → col 33 ≠ 1 → col 19 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl352 hu a0
    let p1 := of_not_ne (fun hu => cl78 a2 hu p0)
    let p2 := fun hu => cl225 hu p1
    let p3 := of_not_ne (fun hu => cl18 hu p2 a3)
    let p4 := fun hu => cl227 p3 hu
    let p5 := fun hu => cl432 hu
    let p6 := fun hu => cl409 hu a0
    let p7 := of_not_ne (fun hu => cl134 hu a1 p6)
    let p8 := fun hu => cl254 hu p7
    let p9 := fun hu => cl246 hu p1
    let p10 := of_not_ne (fun hu => cl26 p8 p9 hu)
    let p11 := fun hu => cl253 p10 hu
    cl126 p4 p5 p11
  have cl477 : col 36 = 1 → col 39 = 1 → col 15 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl257 hu a2
    let p1 := fun hu => cl437 hu
    let p2 := of_not_ne (fun hu => cl30 p0 p1 hu)
    let p3 := fun hu => cl262 p2 hu
    let p4 := of_not_ne (fun hu => cl468 a0 p3 hu)
    let p5 := fun hu => cl438 hu
    let p6 := of_not_ne (fun hu => cl474 a0 hu a1 a2 a3)
    let p7 := fun hu => cl265 p6 hu
    let p8 := of_not_ne (fun hu => cl74 hu p5 p7)
    cl308 p4 p8
  have cl478 : col 39 = 1 → col 15 = 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl473 hu a2
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl390 hu p2
    let p4 := fun hu => cl414 hu p2
    let p5 := fun hu => cl411 hu a0
    let p6 := fun hu => cl243 hu p2
    let p7 := fun hu => cl475 hu a1 p6
    let p8 := fun hu => cl323 a1 hu
    let p9 := fun hu => cl439 hu
    let p10 := of_not_ne (fun hu => cl142 p8 p9 hu)
    let p11 := fun hu => cl232 hu p10
    let p12 := fun hu => cl476 hu p5 p7 p11
    let p13 := of_not_ne (fun hu => cl150 hu p4 p12)
    let p14 := fun hu => cl341 hu p13
    let p15 := fun hu => cl345 hu a0
    let p16 := of_not_ne (fun hu => cl70 p14 p15 hu)
    let p17 := fun hu => cl340 p16 hu
    let p18 := of_not_ne (fun hu => cl114 hu p3 p17)
    let p19 := fun hu => cl386 p18 hu
    let p20 := fun hu => cl170 hu a1
    let p21 := fun hu => cl175 hu p16
    let p22 := of_not_ne (fun hu => cl2 p20 hu p21)
    let p23 := fun hu => cl177 p22 hu
    let p24 := of_not_ne (fun hu => cl122 p19 p23 hu)
    let p25 := fun hu => cl467 hu a1 p23
    let p26 := fun hu => cl477 hu a0 a1 a2
    let p27 := of_not_ne (fun hu => cl146 p25 p26 hu)
    cl400 p24 p27
  have cl479 : col 33 ≠ 1 → col 33 ≠ 2 → col 19 ≠ 0 → col 4 ≠ 2 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl134 hu a0 a1)
    let p1 := fun hu => cl407 p0 hu
    let p2 := fun hu => cl476 hu a0 a2 a3
    cl150 p1 a4 p2
  have cl481 : col 6 ≠ 2 → col 14 ≠ 0 → col 15 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl329 a2 hu
    let p1 := fun hu => cl478 hu a2 a3
    let p2 := of_not_ne (fun hu => cl158 p0 p1 hu)
    let p3 := fun hu => cl412 hu p2
    let p4 := fun hu => cl431 hu
    let p5 := fun hu => cl473 hu a3
    let p6 := of_not_ne (fun hu => cl162 p4 hu p5)
    let p7 := fun hu => cl243 hu p6
    let p8 := fun hu => cl475 hu a2 p7
    let p9 := fun hu => cl323 a2 hu
    let p10 := fun hu => cl439 hu
    let p11 := of_not_ne (fun hu => cl142 p9 p10 hu)
    let p12 := fun hu => cl232 hu p11
    let p13 := fun hu => cl414 hu p6
    let p14 := of_not_ne (fun hu => cl479 hu p3 p8 p12 p13)
    let p15 := fun hu => cl255 hu p14
    let p16 := of_not_ne (fun hu => cl26 hu p15 a0)
    let p17 := fun hu => cl248 p16 hu
    let p18 := fun hu => cl462 hu a0 a1 a3
    let p19 := fun hu => cl281 hu a2
    let p20 := fun hu => cl288 hu p14
    let p21 := of_not_ne (fun hu => cl42 p19 p20 hu)
    let p22 := fun hu => cl286 p21 hu
    cl106 p17 p18 p22
  have cl482 : col 6 = 2 → col 19 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl253 a0 hu
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl227 hu p2
    let p4 := fun hu => cl247 a0 hu
    let p5 := of_not_ne (fun hu => cl78 a1 hu p4)
    let p6 := fun hu => cl225 hu p5
    cl18 p3 p6 a2
  have cl483 : col 15 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl170 hu a0
    let p1 := fun hu => cl431 hu
    let p2 := fun hu => cl473 hu a1
    let p3 := of_not_ne (fun hu => cl162 p1 hu p2)
    let p4 := fun hu => cl390 hu p3
    let p5 := fun hu => cl204 hu p3
    let p6 := fun hu => cl208 hu a1
    let p7 := of_not_ne (fun hu => cl10 hu p5 p6)
    let p8 := fun hu => cl200 p7 hu
    let p9 := fun hu => cl243 hu p3
    let p10 := fun hu => cl475 hu a0 p9
    let p11 := fun hu => cl323 a0 hu
    let p12 := fun hu => cl439 hu
    let p13 := of_not_ne (fun hu => cl142 p11 p12 hu)
    let p14 := fun hu => cl232 hu p13
    let p15 := fun hu => cl482 hu p10 p14
    let p16 := of_not_ne (fun hu => cl481 p15 hu a0 a1)
    let p17 := fun hu => cl215 hu p16
    let p18 := fun hu => cl220 hu a1
    let p19 := of_not_ne (fun hu => cl14 p17 hu p18)
    let p20 := fun hu => cl213 p19 hu
    let p21 := of_not_ne (fun hu => cl54 p8 p20 hu)
    let p22 := fun hu => cl304 p21 hu
    let p23 := of_not_ne (fun hu => cl114 hu p4 p22)
    let p24 := fun hu => cl338 hu p23
    let p25 := fun hu => cl329 a0 hu
    let p26 := fun hu => cl478 hu a0 a1
    let p27 := of_not_ne (fun hu => cl158 p25 p26 hu)
    let p28 := fun hu => cl346 hu p27
    let p29 := of_not_ne (fun hu => cl70 p24 hu p28)
    let p30 := fun hu => cl174 hu p29
    let p31 := fun hu => cl386 p23 hu
    let p32 := of_not_ne (fun hu => cl444 p16 hu p8 p18)
    let p33 := fun hu => cl399 hu p32
    let p34 := of_not_ne (fun hu => cl122 p31 p33 hu)
    let p35 := fun hu => cl178 hu p34
    cl2 p0 p30 p35
  have cl484 : col 14 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl473 hu a1
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl390 hu p2
    let p4 := fun hu => cl204 hu p2
    let p5 := fun hu => cl208 hu a1
    let p6 := of_not_ne (fun hu => cl10 hu p4 p5)
    let p7 := fun hu => cl200 p6 hu
    let p8 := fun hu => cl215 hu a0
    let p9 := fun hu => cl220 hu a1
    let p10 := of_not_ne (fun hu => cl14 p8 hu p9)
    let p11 := fun hu => cl213 p10 hu
    let p12 := of_not_ne (fun hu => cl54 p7 p11 hu)
    let p13 := fun hu => cl304 p12 hu
    let p14 := of_not_ne (fun hu => cl114 hu p3 p13)
    let p15 := fun hu => cl386 p14 hu
    let p16 := of_not_ne (fun hu => cl444 a0 hu p7 p9)
    let p17 := fun hu => cl399 hu p16
    let p18 := of_not_ne (fun hu => cl460 a0 hu p7 p9)
    let p19 := fun hu => cl383 p18 hu
    let p20 := fun hu => cl483 hu a1
    let p21 := fun hu => cl334 hu a1
    let p22 := of_not_ne (fun hu => cl62 p20 hu p21)
    let p23 := fun hu => cl327 p22 hu
    let p24 := of_not_ne (fun hu => cl154 p19 p23 hu)
    let p25 := fun hu => cl403 hu p24
    cl122 p15 p17 p25
  have cl485 : col 6 ≠ 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl473 hu a1
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl243 hu p2
    let p4 := fun hu => cl204 hu p2
    let p5 := fun hu => cl208 hu a1
    let p6 := of_not_ne (fun hu => cl10 hu p4 p5)
    let p7 := fun hu => cl197 p6 hu
    let p8 := fun hu => cl483 hu a1
    let p9 := fun hu => cl334 hu a1
    let p10 := of_not_ne (fun hu => cl62 p8 hu p9)
    let p11 := fun hu => cl291 hu p10
    let p12 := of_not_ne (fun hu => cl46 p7 p11 hu)
    let p13 := fun hu => cl235 hu p12
    let p14 := of_not_ne (fun hu => cl22 hu p3 p13)
    let p15 := fun hu => cl239 p14 hu
    let p16 := fun hu => cl445 hu a0 p15 p13 p9
    let p17 := fun hu => cl432 hu
    let p18 := of_not_ne (fun hu => cl126 p16 p17 hu)
    let p19 := fun hu => cl274 hu p18
    let p20 := fun hu => cl484 hu a1
    let p21 := fun hu => cl448 hu p19 p20
    let p22 := fun hu => cl321 p10 hu
    let p23 := fun hu => cl464 hu p20 p22 a1
    let p24 := of_not_ne (fun hu => cl98 hu p21 p23)
    let p25 := fun hu => cl365 hu p24
    let p26 := of_not_ne (fun hu => cl90 p25 p22 hu)
    let p27 := fun hu => cl253 hu p18
    let p28 := of_not_ne (fun hu => cl26 hu a0 p27)
    let p29 := fun hu => cl248 p28 hu
    let p30 := fun hu => cl447 hu p19 p20 a1
    let p31 := of_not_ne (fun hu => cl106 p29 p30 hu)
    cl370 p26 p31
  have cl486 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl483 hu a0
    let p1 := fun hu => cl334 hu a0
    let p2 := of_not_ne (fun hu => cl62 p0 hu p1)
    let p3 := fun hu => cl321 p2 hu
    let p4 := fun hu => cl282 hu p2
    let p5 := of_not_ne (fun hu => cl485 hu a0)
    let p6 := fun hu => cl255 p5 hu
    let p7 := fun hu => cl431 hu
    let p8 := fun hu => cl473 hu a0
    let p9 := of_not_ne (fun hu => cl162 p7 hu p8)
    let p10 := fun hu => cl243 hu p9
    let p11 := fun hu => cl204 hu p9
    let p12 := fun hu => cl208 hu a0
    let p13 := of_not_ne (fun hu => cl10 hu p11 p12)
    let p14 := fun hu => cl197 p13 hu
    let p15 := fun hu => cl291 hu p2
    let p16 := of_not_ne (fun hu => cl46 p14 p15 hu)
    let p17 := fun hu => cl235 hu p16
    let p18 := of_not_ne (fun hu => cl22 hu p10 p17)
    let p19 := fun hu => cl239 p18 hu
    let p20 := fun hu => cl236 p18 hu
    let p21 := fun hu => cl318 p2 hu
    let p22 := of_not_ne (fun hu => cl66 p20 p21 hu)
    let p23 := fun hu => cl223 hu p22
    let p24 := fun hu => cl414 hu p9
    let p25 := of_not_ne (fun hu => cl479 p6 hu p19 p23 p24)
    let p26 := fun hu => cl289 hu p25
    let p27 := of_not_ne (fun hu => cl42 hu p4 p26)
    let p28 := fun hu => cl284 p27 hu
    let p29 := fun hu => cl249 p5 hu
    let p30 := of_not_ne (fun hu => cl106 p28 p29 hu)
    let p31 := fun hu => cl370 hu p30
    let p32 := of_not_ne (fun hu => cl90 hu p3 p31)
    let p33 := fun hu => cl271 hu p30
    let p34 := fun hu => cl484 hu a0
    let p35 := fun hu => cl448 hu p33 p34
    let p36 := fun hu => cl464 hu p34 p3 a0
    let p37 := of_not_ne (fun hu => cl98 hu p35 p36)
    cl365 p32 p37
  have cl487 : col 30 ≠ 1 → col 30 ≠ 0 → col 36 ≠ 1 → col 15 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl467 hu a3 a0
    let p1 := of_not_ne (fun hu => cl122 a1 a0 hu)
    let p2 := fun hu => cl400 p1 hu
    cl146 p0 a2 p2
  have cl488 : col 17 = 1 → col 39 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl342 a0 hu
    let p1 := of_not_ne (fun hu => cl479 a2 hu a4 a3 p0)
    let p2 := fun hu => cl345 a0 hu
    let p3 := of_not_ne (fun hu => cl158 a1 p2 hu)
    cl412 p1 p3
  have cl489 : col 39 = 2 → col 28 ≠ 1 → col 17 ≠ 1 → col 33 ≠ 1 → col 4 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl346 hu a0
    let p1 := of_not_ne (fun hu => cl70 hu a2 p0)
    let p2 := fun hu => cl338 p1 hu
    let p3 := of_not_ne (fun hu => cl114 p2 a1 hu)
    let p4 := fun hu => cl431 hu
    let p5 := fun hu => cl412 hu a0
    let p6 := of_not_ne (fun hu => cl479 a3 p5 a5 a4 hu)
    let p7 := fun hu => cl414 p6 hu
    let p8 := of_not_ne (fun hu => cl162 p4 p7 hu)
    cl391 p3 p8
  have cl490 : col 17 = 0 → col 28 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl341 a0 hu
    let p2 := of_not_ne (fun hu => cl150 p1 hu a2)
    let p3 := fun hu => cl414 p2 hu
    let p4 := fun hu => cl338 a0 hu
    let p5 := of_not_ne (fun hu => cl114 p4 a1 hu)
    let p6 := fun hu => cl391 p5 hu
    cl162 p0 p3 p6
  have cl491 : col 28 ≠ 1 → col 17 ≠ 1 → col 36 ≠ 1 → col 15 = 0 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl170 hu a3
    let p1 := fun hu => cl490 hu a0 a4
    let p2 := of_not_ne (fun hu => cl70 p1 a1 hu)
    let p3 := fun hu => cl175 hu p2
    let p4 := of_not_ne (fun hu => cl2 p0 hu p3)
    let p5 := fun hu => cl177 p4 hu
    let p6 := fun hu => cl340 p2 hu
    let p7 := of_not_ne (fun hu => cl114 hu a0 p6)
    let p8 := fun hu => cl386 p7 hu
    cl487 p5 p8 a2 a3
  have cl492 : col 15 = 0 → col 33 ≠ 1 → col 4 ≠ 2 → col 19 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl332 a0 hu
    let p1 := fun hu => cl483 a0 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl207 hu p2
    let p4 := fun hu => cl431 hu
    let p5 := fun hu => cl329 a0 hu
    let p6 := fun hu => cl488 hu p5 a1 a2 a3
    let p7 := fun hu => cl257 hu a0
    let p8 := fun hu => cl437 hu
    let p9 := of_not_ne (fun hu => cl30 p7 p8 hu)
    let p10 := fun hu => cl262 p9 hu
    let p11 := fun hu => cl468 hu p10 a4
    let p12 := fun hu => cl476 hu a1 a3 a2
    let p13 := of_not_ne (fun hu => cl491 hu p6 p11 a0 p12)
    let p14 := fun hu => cl390 p13 hu
    let p15 := of_not_ne (fun hu => cl162 p4 p14 hu)
    let p16 := fun hu => cl205 hu p15
    let p17 := of_not_ne (fun hu => cl10 hu p3 p16)
    let p18 := fun hu => cl303 hu p13
    let p19 := fun hu => cl387 p13 hu
    let p20 := fun hu => cl467 hu a0 p19
    let p21 := of_not_ne (fun hu => cl146 p20 p11 hu)
    let p22 := fun hu => cl307 hu p21
    let p23 := of_not_ne (fun hu => cl54 hu p18 p22)
    cl200 p17 p23
  have cl493 : col 28 = 1 → col 13 ≠ 2 → col 36 ≠ 1 → col 39 ≠ 2 → col 15 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl387 a0 hu
    let p1 := fun hu => cl339 hu a0
    let p2 := of_not_ne (fun hu => cl472 a4 hu p0 p1 a3)
    let p3 := fun hu => cl401 hu p2
    let p4 := of_not_ne (fun hu => cl122 p3 p0 hu)
    let p5 := fun hu => cl303 hu a0
    let p6 := of_not_ne (fun hu => cl54 hu p5 a1)
    let p7 := fun hu => cl305 p6 hu
    let p8 := of_not_ne (fun hu => cl146 p7 a2 hu)
    cl400 p4 p8
  have cl494 : col 2 = 2 → col 11 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl199 a0 hu
    let p1 := of_not_ne (fun hu => cl46 hu a1 p0)
    let p2 := fun hu => cl233 hu p1
    let p3 := fun hu => cl431 hu
    let p4 := fun hu => cl205 a0 hu
    let p5 := of_not_ne (fun hu => cl162 p3 hu p4)
    let p6 := fun hu => cl243 hu p5
    cl22 p2 p6 a2
  have cl495 : col 26 = 2 → col 28 ≠ 2 → col 13 ≠ 1 → col 15 = 1 → col 33 ≠ 1 → col 24 ≠ 1 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl333 a3 hu
    let p1 := fun hu => cl486 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl218 hu p2
    let p4 := fun hu => cl321 a3 hu
    let p5 := fun hu => cl370 hu a0
    let p6 := of_not_ne (fun hu => cl90 hu p4 p5)
    let p7 := fun hu => cl365 p6 hu
    let p8 := of_not_ne (fun hu => cl98 p7 a5 hu)
    let p9 := fun hu => cl313 hu p8
    let p10 := of_not_ne (fun hu => cl58 a6 hu p9)
    let p11 := fun hu => cl216 hu p10
    let p12 := of_not_ne (fun hu => cl14 p3 p11 hu)
    let p13 := fun hu => cl214 p12 hu
    let p14 := of_not_ne (fun hu => cl54 hu a2 p13)
    let p15 := fun hu => cl315 p10 hu
    let p16 := fun hu => cl282 hu a3
    let p17 := fun hu => cl286 hu a0
    let p18 := of_not_ne (fun hu => cl42 hu p16 p17)
    let p19 := fun hu => cl287 p18 hu
    let p20 := of_not_ne (fun hu => cl134 p19 a4 hu)
    let p21 := fun hu => cl412 p20 hu
    let p22 := fun hu => cl493 hu p13 p15 p21 a3
    let p23 := of_not_ne (fun hu => cl114 hu p22 a1)
    cl302 p14 p23
  have cl496 : col 6 = 1 → col 31 = 2 → col 15 ≠ 2 → col 19 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl255 a0 hu
    let p1 := fun hu => cl249 a0 hu
    let p2 := fun hu => cl431 hu
    let p3 := fun hu => cl229 hu a1
    let p4 := fun hu => cl492 hu p0 p3 a3 a4
    let p5 := of_not_ne (fun hu => cl62 p4 hu a2)
    let p6 := fun hu => cl333 p5 hu
    let p7 := fun hu => cl486 hu
    let p8 := of_not_ne (fun hu => cl166 hu p6 p7)
    let p9 := fun hu => cl206 hu p8
    let p10 := fun hu => cl291 hu p5
    let p11 := fun hu => cl246 a0 hu
    let p12 := of_not_ne (fun hu => cl78 a3 p11 hu)
    let p13 := fun hu => cl241 hu p12
    let p14 := fun hu => cl494 hu p10 p13
    let p15 := of_not_ne (fun hu => cl10 p9 hu p14)
    let p16 := fun hu => cl204 p15 hu
    let p17 := of_not_ne (fun hu => cl162 p2 p16 hu)
    let p18 := fun hu => cl391 hu p17
    let p19 := fun hu => cl201 p15 hu
    let p20 := fun hu => cl274 hu a1
    let p21 := fun hu => cl448 hu p20 a4
    let p22 := fun hu => cl495 hu p18 p19 p5 p0 p21 a4
    let p23 := of_not_ne (fun hu => cl106 hu p1 p22)
    let p24 := fun hu => cl284 hu p23
    let p25 := fun hu => cl282 hu p5
    let p26 := of_not_ne (fun hu => cl42 p24 p25 hu)
    let p27 := fun hu => cl289 p26 hu
    let p28 := of_not_ne (fun hu => cl134 hu p0 p27)
    let p29 := fun hu => cl410 p28 hu
    let p30 := fun hu => cl330 p5 hu
    let p31 := of_not_ne (fun hu => cl158 p29 p30 hu)
    let p32 := of_not_ne (fun hu => cl479 p0 p27 a3 p3 hu)
    let p33 := fun hu => cl342 hu p32
    let p34 := of_not_ne (fun hu => cl489 p31 hu p33 p0 p3 a3)
    let p35 := fun hu => cl387 p34 hu
    let p36 := fun hu => cl346 hu p31
    let p37 := of_not_ne (fun hu => cl70 hu p33 p36)
    let p38 := fun hu => cl173 hu p37
    let p39 := fun hu => cl171 hu p5
    let p40 := of_not_ne (fun hu => cl2 p38 p39 hu)
    let p41 := fun hu => cl178 p40 hu
    let p42 := of_not_ne (fun hu => cl122 hu p35 p41)
    let p43 := of_not_ne (fun hu => cl455 p5 p35 p38 hu)
    let p44 := fun hu => cl385 hu p43
    let p45 := fun hu => cl468 hu p44 a4
    let p46 := fun hu => cl218 hu p8
    let p47 := fun hu => cl276 hu p5
    let p48 := of_not_ne (fun hu => cl441 p23 p20 hu p47 a2)
    let p49 := fun hu => cl278 hu p48
    let p50 := of_not_ne (fun hu => cl38 p49 p47 hu)
    let p51 := fun hu => cl211 hu p50
    let p52 := of_not_ne (fun hu => cl14 p46 hu p51)
    let p53 := fun hu => cl216 p52 hu
    let p54 := of_not_ne (fun hu => cl58 a4 p53 hu)
    let p55 := fun hu => cl316 p54 hu
    let p56 := of_not_ne (fun hu => cl146 hu p45 p55)
    cl398 p42 p56
  have cl497 : col 39 = 2 → col 17 ≠ 1 → col 37 ≠ 2 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl346 hu a0
    let p1 := of_not_ne (fun hu => cl70 hu a1 p0)
    let p2 := fun hu => cl341 p1 hu
    let p3 := fun hu => cl412 hu a0
    let p4 := of_not_ne (fun hu => cl134 a3 hu p3)
    let p5 := fun hu => cl408 p4 hu
    cl150 p2 p5 a2
  have cl498 : col 14 = 2 → col 22 ≠ 1 → col 26 ≠ 0 → col 24 ≠ 1 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl310 a0 hu
    let p2 := of_not_ne (fun hu => cl74 hu p0 p1)
    let p3 := fun hu => cl263 hu p2
    let p4 := of_not_ne (fun hu => cl34 p3 hu a4)
    let p5 := fun hu => cl270 p4 hu
    let p6 := fun hu => cl313 a0 hu
    let p7 := of_not_ne (fun hu => cl98 hu a3 p6)
    let p8 := fun hu => cl365 hu p7
    let p9 := of_not_ne (fun hu => cl90 p8 a1 hu)
    let p10 := fun hu => cl370 p9 hu
    cl106 a2 p5 p10
  have cl499 : col 40 = 2 → col 13 ≠ 2 → col 36 ≠ 1 → col 15 = 1 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl333 a3 hu
    let p1 := fun hu => cl473 a0 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl206 hu p2
    let p4 := fun hu => cl205 hu a0
    let p5 := of_not_ne (fun hu => cl10 p3 hu p4)
    let p6 := fun hu => cl201 p5 hu
    let p7 := of_not_ne (fun hu => cl54 hu p6 a1)
    let p8 := fun hu => cl302 p7 hu
    let p9 := fun hu => cl391 hu a0
    let p10 := of_not_ne (fun hu => cl114 p8 hu p9)
    let p11 := of_not_ne (fun hu => cl493 p10 a1 a2 hu a3)
    let p12 := fun hu => cl339 hu p10
    let p13 := fun hu => cl415 hu a0
    cl497 p11 p12 p13 a4
  have cl500 : col 15 = 1 → col 33 ≠ 0 → col 26 ≠ 0 → col 8 ≠ 2 → col 4 ≠ 2 → col 19 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl318 a0 hu
    let p1 := fun hu => cl333 a0 hu
    let p2 := fun hu => cl486 hu
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl206 hu p3
    let p5 := fun hu => cl431 hu
    let p6 := fun hu => cl218 hu p3
    let p7 := fun hu => cl321 a0 hu
    let p8 := fun hu => cl448 hu a3 a6
    let p9 := fun hu => cl498 hu p7 a2 p8 a3
    let p10 := of_not_ne (fun hu => cl58 a6 hu p9)
    let p11 := fun hu => cl216 hu p10
    let p12 := of_not_ne (fun hu => cl14 p6 p11 hu)
    let p13 := fun hu => cl214 p12 hu
    let p14 := fun hu => cl315 p10 hu
    let p15 := fun hu => cl499 hu p13 p14 a0 a1
    let p16 := of_not_ne (fun hu => cl162 p5 hu p15)
    let p17 := fun hu => cl204 hu p16
    let p18 := of_not_ne (fun hu => cl10 p4 p17 hu)
    let p19 := fun hu => cl291 hu a0
    let p20 := of_not_ne (fun hu => cl494 p18 p19 hu)
    let p21 := fun hu => cl238 p20 hu
    let p22 := of_not_ne (fun hu => cl66 hu p0 p21)
    let p23 := fun hu => cl221 hu p22
    let p24 := fun hu => cl241 p20 hu
    let p25 := of_not_ne (fun hu => cl78 a5 hu p24)
    let p26 := fun hu => cl225 hu p25
    cl18 p23 p26 a4
  have cl501 : col 31 = 2 → col 15 ≠ 2 → col 19 ≠ 0 → col 6 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl496 hu a0 a1 a2 a4
    let p1 := of_not_ne (fun hu => cl26 hu p0 a3)
    let p2 := fun hu => cl248 p1 hu
    let p3 := fun hu => cl254 p1 hu
    let p4 := fun hu => cl274 hu a0
    let p5 := fun hu => cl229 hu a0
    let p6 := fun hu => cl500 hu p3 p2 p4 p5 a2 a4
    let p7 := of_not_ne (fun hu => cl62 hu p6 a1)
    let p8 := fun hu => cl281 hu p7
    let p9 := of_not_ne (fun hu => cl492 p7 hu p5 a2 a4)
    let p10 := fun hu => cl288 hu p9
    let p11 := of_not_ne (fun hu => cl42 p8 p10 hu)
    let p12 := fun hu => cl286 p11 hu
    let p13 := of_not_ne (fun hu => cl106 p2 hu p12)
    let p14 := fun hu => cl270 hu p13
    let p15 := of_not_ne (fun hu => cl34 hu p14 p4)
    let p16 := fun hu => cl448 hu p4 a4
    let p17 := fun hu => cl275 hu p7
    let p18 := fun hu => cl369 hu p13
    let p19 := fun hu => cl446 hu p17 p18 a1
    let p20 := of_not_ne (fun hu => cl98 hu p16 p19)
    cl266 p15 p20
  have cl502 : col 33 ≠ 0 → col 15 = 1 → col 4 ≠ 2 → col 33 ≠ 1 → col 26 ≠ 1 → col 19 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl282 hu a1
    let p1 := of_not_ne (fun hu => cl134 a0 a3 hu)
    let p2 := fun hu => cl289 hu p1
    let p3 := of_not_ne (fun hu => cl42 hu p0 p2)
    let p4 := fun hu => cl284 p3 hu
    let p5 := of_not_ne (fun hu => cl500 a1 a0 p4 hu a2 a5 a6)
    let p6 := of_not_ne (fun hu => cl106 p4 a4 hu)
    cl271 p5 p6
  have cl503 : col 15 ≠ 2 → col 19 ≠ 0 → col 14 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl501 hu a0 a1 a3 a2
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl251 hu p2
    let p4 := of_not_ne (fun hu => cl26 p3 hu a3)
    let p5 := fun hu => cl255 p4 hu
    let p6 := fun hu => cl246 p4 hu
    let p7 := of_not_ne (fun hu => cl78 a1 p6 hu)
    let p8 := fun hu => cl226 hu p7
    let p9 := fun hu => cl492 hu p5 p8 a1 a2
    let p10 := of_not_ne (fun hu => cl62 p9 hu a0)
    let p11 := fun hu => cl249 p4 hu
    let p12 := of_not_ne (fun hu => cl502 hu p10 p8 p5 p11 a1 a2)
    let p13 := fun hu => cl410 p12 hu
    let p14 := fun hu => cl330 p10 hu
    let p15 := of_not_ne (fun hu => cl158 p13 p14 hu)
    let p16 := fun hu => cl488 hu p13 p5 p8 a1
    let p17 := of_not_ne (fun hu => cl489 p15 hu p16 p5 p8 a1)
    let p18 := fun hu => cl387 p17 hu
    let p19 := fun hu => cl346 hu p15
    let p20 := of_not_ne (fun hu => cl70 hu p16 p19)
    let p21 := fun hu => cl173 hu p20
    let p22 := fun hu => cl171 hu p10
    let p23 := of_not_ne (fun hu => cl2 p21 p22 hu)
    let p24 := fun hu => cl178 p23 hu
    let p25 := of_not_ne (fun hu => cl122 hu p18 p24)
    let p26 := fun hu => cl398 p25 hu
    let p27 := of_not_ne (fun hu => cl455 p10 p18 p21 hu)
    let p28 := fun hu => cl385 hu p27
    let p29 := fun hu => cl468 hu p28 a2
    let p30 := of_not_ne (fun hu => cl146 p26 p29 hu)
    let p31 := fun hu => cl316 hu p30
    let p32 := of_not_ne (fun hu => cl58 a2 hu p31)
    let p33 := fun hu => cl312 p32 hu
    let p34 := fun hu => cl287 hu p12
    let p35 := fun hu => cl282 hu p10
    let p36 := of_not_ne (fun hu => cl42 p34 p35 hu)
    let p37 := fun hu => cl286 p36 hu
    let p38 := of_not_ne (fun hu => cl106 hu p11 p37)
    let p39 := fun hu => cl368 hu p38
    let p40 := fun hu => cl321 p10 hu
    let p41 := of_not_ne (fun hu => cl90 p39 p40 hu)
    let p42 := fun hu => cl367 p41 hu
    let p43 := of_not_ne (fun hu => cl98 hu p33 p42)
    let p44 := fun hu => cl278 hu p43
    let p45 := fun hu => cl276 hu p10
    let p46 := fun hu => cl333 p10 hu
    let p47 := fun hu => cl486 hu
    let p48 := of_not_ne (fun hu => cl166 hu p46 p47)
    let p49 := fun hu => cl218 hu p48
    let p50 := fun hu => cl216 hu p32
    let p51 := of_not_ne (fun hu => cl14 p49 p50 hu)
    let p52 := fun hu => cl211 p51 hu
    cl38 p44 p45 p52
  have cl504 : col 3 = 2 → col 13 ≠ 1 → col 28 ≠ 2 → col 15 = 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl214 a0 hu
    let p1 := of_not_ne (fun hu => cl54 hu a1 p0)
    let p2 := fun hu => cl302 p1 hu
    let p3 := of_not_ne (fun hu => cl114 p2 hu a2)
    let p4 := fun hu => cl387 p3 hu
    let p5 := fun hu => cl305 p1 hu
    let p6 := fun hu => cl217 a0 hu
    let p7 := of_not_ne (fun hu => cl58 a4 hu p6)
    let p8 := fun hu => cl315 p7 hu
    let p9 := of_not_ne (fun hu => cl146 p5 p8 hu)
    let p10 := fun hu => cl400 hu p9
    let p11 := of_not_ne (fun hu => cl122 hu p4 p10)
    let p12 := fun hu => cl401 p11 hu
    let p13 := fun hu => cl437 hu
    let p14 := fun hu => cl259 hu a3
    let p15 := of_not_ne (fun hu => cl30 hu p13 p14)
    let p16 := fun hu => cl260 p15 hu
    let p17 := fun hu => cl382 hu p9
    let p18 := of_not_ne (fun hu => cl110 p16 hu p17)
    let p19 := fun hu => cl384 p18 hu
    let p20 := fun hu => cl328 a3 hu
    cl154 p12 p19 p20
  have cl506 : col 24 = 1 → col 22 ≠ 2 → col 6 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl432 hu
    let p1 := of_not_ne (fun hu => cl448 a0 hu a3)
    let p2 := fun hu => cl274 p1 hu
    let p3 := of_not_ne (fun hu => cl126 hu p0 p2)
    let p4 := fun hu => cl251 hu p3
    let p5 := fun hu => cl366 hu a0
    let p6 := of_not_ne (fun hu => cl90 hu p5 a1)
    let p7 := fun hu => cl368 p6 hu
    let p8 := fun hu => cl271 p1 hu
    let p9 := of_not_ne (fun hu => cl106 p7 hu p8)
    let p10 := fun hu => cl249 hu p9
    cl26 p4 p10 a2
  have cl507 : col 4 = 1 → col 2 ≠ 1 → col 16 ≠ 2 → col 11 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl222 a0 hu
    let p1 := of_not_ne (fun hu => cl66 hu p0 a2)
    let p2 := fun hu => cl236 hu p1
    let p3 := fun hu => cl225 a0 hu
    let p4 := of_not_ne (fun hu => cl78 a4 p3 hu)
    let p5 := fun hu => cl241 hu p4
    let p6 := of_not_ne (fun hu => cl22 p2 hu p5)
    let p7 := fun hu => cl234 p6 hu
    let p8 := fun hu => cl494 hu p7 p5
    let p9 := of_not_ne (fun hu => cl10 hu a1 p8)
    let p10 := of_not_ne (fun hu => cl46 hu p7 a3)
    cl197 p9 p10
  have cl508 : col 4 = 2 → col 19 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl229 a0 hu
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl251 hu p2
    let p4 := fun hu => cl226 a0 hu
    let p5 := of_not_ne (fun hu => cl78 a1 hu p4)
    let p6 := fun hu => cl246 hu p5
    cl26 p3 p6 a2
  have cl509 : col 19 ≠ 0 → col 6 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl439 hu
    let p1 := of_not_ne (fun hu => cl503 hu a0 a2 a1)
    let p2 := fun hu => cl325 p1 hu
    let p3 := of_not_ne (fun hu => cl142 hu p0 p2)
    let p4 := fun hu => cl230 hu p3
    let p5 := fun hu => cl508 hu a0 a1
    let p6 := of_not_ne (fun hu => cl18 p4 hu p5)
    let p7 := fun hu => cl319 p1 hu
    let p8 := fun hu => cl292 hu p1
    let p9 := of_not_ne (fun hu => cl507 p6 hu p7 p8 a0)
    let p10 := fun hu => cl207 p9 hu
    let p11 := fun hu => cl486 hu
    let p12 := of_not_ne (fun hu => cl166 hu p10 p11)
    let p13 := fun hu => cl218 hu p12
    let p14 := fun hu => cl201 p9 hu
    let p15 := fun hu => cl431 hu
    let p16 := fun hu => cl204 p9 hu
    let p17 := of_not_ne (fun hu => cl162 p15 p16 hu)
    let p18 := fun hu => cl391 hu p17
    let p19 := fun hu => cl504 hu p14 p18 p1 a2
    let p20 := of_not_ne (fun hu => cl14 p13 hu p19)
    let p21 := fun hu => cl210 p20 hu
    let p22 := fun hu => cl277 hu p1
    let p23 := of_not_ne (fun hu => cl38 hu p21 p22)
    let p24 := fun hu => cl278 p23 hu
    let p25 := fun hu => cl322 p1 hu
    let p26 := fun hu => cl506 hu p25 a1 a2
    let p27 := fun hu => cl216 p20 hu
    let p28 := of_not_ne (fun hu => cl58 a2 p27 hu)
    let p29 := fun hu => cl313 p28 hu
    cl98 p24 p26 p29
  have cl510 : col 3 = 1 → col 24 ≠ 1 → col 9 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl210 a0 hu
    let p1 := of_not_ne (fun hu => cl38 hu p0 a2)
    let p2 := fun hu => cl278 p1 hu
    let p3 := fun hu => cl216 a0 hu
    let p4 := of_not_ne (fun hu => cl58 a3 p3 hu)
    let p5 := fun hu => cl313 p4 hu
    cl98 p2 a1 p5
  have cl511 : col 40 = 2 → col 2 ≠ 1 → col 11 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl205 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a1 p0)
    let p2 := fun hu => cl197 p1 hu
    let p3 := fun hu => cl244 hu a0
    let p4 := of_not_ne (fun hu => cl22 a3 hu p3)
    let p5 := fun hu => cl234 p4 hu
    cl46 p2 p5 a2
  have cl512 : col 30 = 0 → col 36 ≠ 1 → col 15 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl259 hu a2
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl260 p2 hu
    let p4 := fun hu => cl401 a0 hu
    let p5 := fun hu => cl328 a2 hu
    let p6 := of_not_ne (fun hu => cl154 p4 hu p5)
    let p7 := fun hu => cl384 hu p6
    let p8 := fun hu => cl398 a0 hu
    let p9 := of_not_ne (fun hu => cl146 p8 a1 hu)
    let p10 := fun hu => cl382 hu p9
    cl110 p3 p7 p10
  have cl513 : col 40 = 1 → col 28 ≠ 2 → col 39 ≠ 2 → col 33 ≠ 1 → col 37 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl414 hu a0
    let p1 := of_not_ne (fun hu => cl150 a4 p0 hu)
    let p2 := fun hu => cl409 hu p1
    let p3 := of_not_ne (fun hu => cl134 hu a3 p2)
    let p4 := fun hu => cl410 p3 hu
    let p5 := fun hu => cl390 hu a0
    let p6 := of_not_ne (fun hu => cl114 hu p5 a1)
    let p7 := fun hu => cl338 hu p6
    let p8 := fun hu => cl343 hu p1
    let p9 := of_not_ne (fun hu => cl70 p7 hu p8)
    let p10 := fun hu => cl345 p9 hu
    cl158 p4 p10 a2
  have cl514 : col 28 ≠ 2 → col 15 = 2 → col 6 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl322 a1 hu
    let p1 := fun hu => cl506 hu p0 a2 a3
    let p2 := fun hu => cl277 hu a1
    let p3 := fun hu => cl510 hu p1 p2 a3
    let p4 := fun hu => cl431 hu
    let p5 := fun hu => cl331 a1 hu
    let p6 := of_not_ne (fun hu => cl509 hu a2 a3)
    let p7 := fun hu => cl245 hu p6
    let p8 := of_not_ne (fun hu => cl26 p7 hu a2)
    let p9 := fun hu => cl255 p8 hu
    let p10 := fun hu => cl350 p6 hu
    let p11 := fun hu => cl513 hu a0 p5 p9 p10
    let p12 := of_not_ne (fun hu => cl162 p4 p11 hu)
    let p13 := fun hu => cl292 hu a1
    let p14 := fun hu => cl239 hu p6
    let p15 := of_not_ne (fun hu => cl511 p12 hu p13 p14)
    let p16 := fun hu => cl201 p15 hu
    let p17 := fun hu => cl504 hu p16 a0 a1 a3
    let p18 := of_not_ne (fun hu => cl14 hu p3 p17)
    let p19 := fun hu => cl207 p15 hu
    let p20 := fun hu => cl334 a1 hu
    let p21 := of_not_ne (fun hu => cl166 hu p19 p20)
    cl218 p18 p21
  have cl515 : col 15 = 2 → col 6 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl509 hu a1 a2)
    let p1 := fun hu => cl245 hu p0
    let p2 := of_not_ne (fun hu => cl26 p1 hu a1)
    let p3 := fun hu => cl255 p2 hu
    let p4 := fun hu => cl350 p0 hu
    let p5 := fun hu => cl431 hu
    let p6 := of_not_ne (fun hu => cl514 hu a0 a1 a2)
    let p7 := fun hu => cl391 p6 hu
    let p8 := of_not_ne (fun hu => cl162 p5 hu p7)
    let p9 := fun hu => cl414 hu p8
    let p10 := of_not_ne (fun hu => cl150 p4 p9 hu)
    let p11 := fun hu => cl409 hu p10
    let p12 := of_not_ne (fun hu => cl134 hu p3 p11)
    let p13 := fun hu => cl410 p12 hu
    let p14 := fun hu => cl331 a0 hu
    let p15 := of_not_ne (fun hu => cl158 p13 hu p14)
    let p16 := fun hu => cl345 hu p15
    let p17 := fun hu => cl340 hu p6
    let p18 := of_not_ne (fun hu => cl70 hu p16 p17)
    let p19 := fun hu => cl173 hu p18
    let p20 := fun hu => cl172 hu a0
    let p21 := of_not_ne (fun hu => cl2 p19 hu p20)
    let p22 := fun hu => cl177 p21 hu
    let p23 := fun hu => cl388 p6 hu
    let p24 := of_not_ne (fun hu => cl122 hu p22 p23)
    let p25 := of_not_ne (fun hu => cl512 p24 hu a0)
    let p26 := fun hu => cl306 hu p25
    let p27 := fun hu => cl304 hu p6
    let p28 := of_not_ne (fun hu => cl54 hu p26 p27)
    let p29 := fun hu => cl212 hu p28
    let p30 := fun hu => cl322 a0 hu
    let p31 := fun hu => cl506 hu p30 a1 a2
    let p32 := fun hu => cl277 hu a0
    let p33 := fun hu => cl510 hu p31 p32 a2
    let p34 := fun hu => cl315 hu p25
    let p35 := of_not_ne (fun hu => cl58 a2 p34 hu)
    let p36 := fun hu => cl217 hu p35
    cl14 p29 p33 p36
  have cl516 : col 36 = 1 → col 15 = 1 → col 30 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl399 hu a0
    let p1 := of_not_ne (fun hu => cl122 hu p0 a2)
    let p2 := fun hu => cl176 hu p1
    let p3 := of_not_ne (fun hu => cl468 a0 hu a3)
    let p4 := fun hu => cl385 p3 hu
    cl455 a1 p0 p2 p4
  have cl517 : col 14 = 1 → col 24 ≠ 2 → col 3 ≠ 0 → col 9 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl312 a0 hu
    let p1 := of_not_ne (fun hu => cl98 hu p0 a1)
    let p2 := fun hu => cl278 hu p1
    let p3 := fun hu => cl216 hu a0
    let p4 := of_not_ne (fun hu => cl14 a2 p3 hu)
    let p5 := fun hu => cl211 p4 hu
    cl38 p2 a3 p5
  have cl518 : col 40 = 1 → col 30 ≠ 2 → col 6 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl509 hu a2 a3)
    let p1 := fun hu => cl243 hu a0
    let p2 := fun hu => cl475 p0 hu p1
    let p3 := fun hu => cl515 hu a2 a3
    let p4 := of_not_ne (fun hu => cl62 p2 hu p3)
    let p5 := fun hu => cl516 hu p4 a1 a3
    let p6 := fun hu => cl245 hu p0
    let p7 := of_not_ne (fun hu => cl26 p6 hu a2)
    let p8 := fun hu => cl249 p7 hu
    let p9 := fun hu => cl255 p7 hu
    let p10 := fun hu => cl350 p0 hu
    let p11 := fun hu => cl414 hu a0
    let p12 := of_not_ne (fun hu => cl150 p10 p11 hu)
    let p13 := fun hu => cl409 hu p12
    let p14 := of_not_ne (fun hu => cl134 hu p9 p13)
    let p15 := fun hu => cl287 hu p14
    let p16 := fun hu => cl282 hu p4
    let p17 := of_not_ne (fun hu => cl42 p15 p16 hu)
    let p18 := fun hu => cl286 p17 hu
    let p19 := of_not_ne (fun hu => cl106 hu p8 p18)
    let p20 := fun hu => cl368 hu p19
    let p21 := fun hu => cl321 p4 hu
    let p22 := of_not_ne (fun hu => cl90 p20 p21 hu)
    let p23 := fun hu => cl367 p22 hu
    let p24 := fun hu => cl333 p4 hu
    let p25 := fun hu => cl486 hu
    let p26 := of_not_ne (fun hu => cl166 hu p24 p25)
    let p27 := fun hu => cl218 hu p26
    let p28 := fun hu => cl276 hu p4
    let p29 := fun hu => cl517 hu p23 p27 p28
    let p30 := of_not_ne (fun hu => cl58 a3 p29 hu)
    let p31 := fun hu => cl316 p30 hu
    let p32 := of_not_ne (fun hu => cl146 hu p5 p31)
    let p33 := fun hu => cl305 hu p32
    let p34 := fun hu => cl217 hu p30
    let p35 := of_not_ne (fun hu => cl14 p27 hu p34)
    let p36 := fun hu => cl213 p35 hu
    let p37 := fun hu => cl291 hu p4
    let p38 := fun hu => cl239 hu p0
    let p39 := of_not_ne (fun hu => cl22 p38 p1 hu)
    let p40 := fun hu => cl235 p39 hu
    let p41 := of_not_ne (fun hu => cl46 hu p37 p40)
    let p42 := fun hu => cl197 hu p41
    let p43 := fun hu => cl204 hu a0
    let p44 := of_not_ne (fun hu => cl10 p42 p43 hu)
    let p45 := fun hu => cl202 p44 hu
    cl54 p33 p36 p45
  have cl519 : col 26 = 2 → col 13 ≠ 1 → col 15 = 1 → col 28 ≠ 2 → col 33 ≠ 1 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl271 hu a0
    let p1 := fun hu => cl448 hu p0 a5
    cl495 a0 a3 a1 a2 a4 p1 a5
  have cl520 : col 15 = 1 → col 17 ≠ 1 → col 37 ≠ 2 → col 28 ≠ 2 → col 2 ≠ 2 → col 30 ≠ 2 → col 6 = 1 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl255 a6 hu
    let p1 := fun hu => cl249 a6 hu
    let p2 := fun hu => cl333 a0 hu
    let p3 := fun hu => cl486 hu
    let p4 := of_not_ne (fun hu => cl166 hu p2 p3)
    let p5 := fun hu => cl206 hu p4
    let p6 := of_not_ne (fun hu => cl10 p5 hu a4)
    let p7 := fun hu => cl201 p6 hu
    let p8 := fun hu => cl519 hu p7 a0 a3 p0 a7
    let p9 := of_not_ne (fun hu => cl106 hu p1 p8)
    let p10 := fun hu => cl284 hu p9
    let p11 := fun hu => cl282 hu a0
    let p12 := of_not_ne (fun hu => cl42 p10 p11 hu)
    let p13 := fun hu => cl289 p12 hu
    let p14 := of_not_ne (fun hu => cl134 hu p0 p13)
    let p15 := fun hu => cl410 p14 hu
    let p16 := fun hu => cl330 a0 hu
    let p17 := of_not_ne (fun hu => cl158 p15 p16 hu)
    let p18 := fun hu => cl346 hu p17
    let p19 := of_not_ne (fun hu => cl70 hu a1 p18)
    let p20 := fun hu => cl516 hu a0 a5 a7
    let p21 := fun hu => cl368 hu p9
    let p22 := fun hu => cl321 a0 hu
    let p23 := of_not_ne (fun hu => cl90 p21 p22 hu)
    let p24 := fun hu => cl367 p23 hu
    let p25 := fun hu => cl218 hu p4
    let p26 := fun hu => cl276 hu a0
    let p27 := fun hu => cl517 hu p24 p25 p26
    let p28 := of_not_ne (fun hu => cl58 a7 p27 hu)
    let p29 := fun hu => cl316 p28 hu
    let p30 := of_not_ne (fun hu => cl146 hu p20 p29)
    let p31 := fun hu => cl398 hu p30
    let p32 := of_not_ne (fun hu => cl122 p31 hu a5)
    let p33 := fun hu => cl387 hu p32
    cl490 p19 p33 a2
  have cl521 : col 30 ≠ 2 → col 6 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl509 hu a1 a2)
    let p1 := fun hu => cl350 p0 hu
    let p2 := fun hu => cl431 hu
    let p3 := fun hu => cl518 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => cl162 p2 p3 hu)
    let p5 := fun hu => cl415 hu p4
    let p6 := of_not_ne (fun hu => cl150 p1 hu p5)
    let p7 := fun hu => cl342 hu p6
    let p8 := fun hu => cl391 hu p4
    let p9 := fun hu => cl205 hu p4
    let p10 := fun hu => cl245 hu p0
    let p11 := of_not_ne (fun hu => cl26 p10 hu a1)
    let p12 := fun hu => cl520 hu p7 p5 p8 p9 a0 p11 a2
    let p13 := fun hu => cl515 hu a1 a2
    let p14 := of_not_ne (fun hu => cl62 hu p12 p13)
    let p15 := fun hu => cl332 p14 hu
    let p16 := fun hu => cl486 hu
    let p17 := of_not_ne (fun hu => cl166 p15 hu p16)
    let p18 := fun hu => cl207 hu p17
    let p19 := of_not_ne (fun hu => cl10 hu p18 p9)
    let p20 := fun hu => cl200 p19 hu
    let p21 := fun hu => cl257 hu p14
    let p22 := fun hu => cl437 hu
    let p23 := of_not_ne (fun hu => cl30 p21 p22 hu)
    let p24 := fun hu => cl262 p23 hu
    let p25 := fun hu => cl468 hu p24 a2
    let p26 := of_not_ne (fun hu => cl491 hu p7 p25 p14 p5)
    let p27 := fun hu => cl303 hu p26
    let p28 := of_not_ne (fun hu => cl54 p20 p27 hu)
    let p29 := fun hu => cl387 p26 hu
    let p30 := fun hu => cl467 hu p14 p29
    let p31 := of_not_ne (fun hu => cl146 p30 p25 hu)
    cl307 p28 p31
  have cl522 : col 15 = 0 → col 30 = 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl125 hu a1
    let p1 := fun hu => cl124 hu a1
    let p2 := of_not_ne (fun hu => cl487 p0 p1 hu a0)
    let p3 := fun hu => cl257 hu a0
    let p4 := fun hu => cl437 hu
    let p5 := of_not_ne (fun hu => cl30 p3 p4 hu)
    let p6 := fun hu => cl262 p5 hu
    cl468 p2 p6 a2
  have cl523 : col 13 ≠ 1 → col 6 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl521 hu a1 a2)
    let p1 := fun hu => cl522 hu p0 a2
    let p2 := fun hu => cl515 hu a1 a2
    let p3 := of_not_ne (fun hu => cl62 p1 hu p2)
    let p4 := fun hu => cl333 p3 hu
    let p5 := fun hu => cl486 hu
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl206 hu p6
    let p8 := fun hu => cl431 hu
    let p9 := of_not_ne (fun hu => cl509 hu a1 a2)
    let p10 := fun hu => cl350 p9 hu
    let p11 := fun hu => cl125 hu p0
    let p12 := fun hu => cl403 p0 hu
    let p13 := of_not_ne (fun hu => cl455 p3 p11 hu p12)
    let p14 := fun hu => cl173 p13 hu
    let p15 := fun hu => cl245 hu p9
    let p16 := of_not_ne (fun hu => cl26 p15 hu a1)
    let p17 := fun hu => cl255 p16 hu
    let p18 := fun hu => cl249 p16 hu
    let p19 := fun hu => cl388 hu p0
    let p20 := fun hu => cl519 hu a0 p3 p19 p17 a2
    let p21 := of_not_ne (fun hu => cl106 hu p18 p20)
    let p22 := fun hu => cl284 hu p21
    let p23 := fun hu => cl282 hu p3
    let p24 := of_not_ne (fun hu => cl42 p22 p23 hu)
    let p25 := fun hu => cl289 p24 hu
    let p26 := of_not_ne (fun hu => cl134 hu p17 p25)
    let p27 := fun hu => cl410 p26 hu
    let p28 := fun hu => cl330 p3 hu
    let p29 := of_not_ne (fun hu => cl158 p27 p28 hu)
    let p30 := fun hu => cl346 hu p29
    let p31 := of_not_ne (fun hu => cl70 p14 hu p30)
    let p32 := fun hu => cl342 p31 hu
    let p33 := of_not_ne (fun hu => cl150 p10 p32 hu)
    let p34 := fun hu => cl415 p33 hu
    let p35 := of_not_ne (fun hu => cl162 p8 hu p34)
    let p36 := fun hu => cl204 hu p35
    let p37 := fun hu => cl339 p31 hu
    let p38 := of_not_ne (fun hu => cl114 hu p37 p19)
    let p39 := fun hu => cl302 hu p38
    let p40 := of_not_ne (fun hu => cl54 p39 a0 hu)
    let p41 := fun hu => cl202 hu p40
    cl10 p7 p36 p41
  have cl524 : col 6 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl521 hu a0 a1)
    let p1 := fun hu => cl522 hu p0 a1
    let p2 := fun hu => cl515 hu a0 a1
    let p3 := of_not_ne (fun hu => cl62 p1 hu p2)
    let p4 := fun hu => cl333 p3 hu
    let p5 := fun hu => cl486 hu
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl218 hu p6
    let p8 := of_not_ne (fun hu => cl523 hu a0 a1)
    let p9 := fun hu => cl213 hu p8
    let p10 := of_not_ne (fun hu => cl14 p7 p9 hu)
    let p11 := fun hu => cl217 p10 hu
    let p12 := of_not_ne (fun hu => cl58 a1 hu p11)
    let p13 := fun hu => cl276 hu p3
    let p14 := of_not_ne (fun hu => cl517 p12 hu p7 p13)
    let p15 := fun hu => cl268 hu p14
    let p16 := fun hu => cl211 p10 hu
    let p17 := of_not_ne (fun hu => cl38 hu p13 p16)
    let p18 := fun hu => cl278 p17 hu
    let p19 := fun hu => cl441 hu p15 p18 p13 p2
    let p20 := of_not_ne (fun hu => cl509 hu a0 a1)
    let p21 := fun hu => cl245 hu p20
    let p22 := of_not_ne (fun hu => cl26 p21 hu a0)
    let p23 := fun hu => cl249 p22 hu
    let p24 := of_not_ne (fun hu => cl106 p19 p23 hu)
    let p25 := fun hu => cl255 p22 hu
    let p26 := fun hu => cl350 p20 hu
    let p27 := fun hu => cl431 hu
    let p28 := fun hu => cl206 hu p6
    let p29 := fun hu => cl201 hu p8
    let p30 := of_not_ne (fun hu => cl10 p28 p29 hu)
    let p31 := fun hu => cl205 p30 hu
    let p32 := of_not_ne (fun hu => cl162 p27 hu p31)
    let p33 := fun hu => cl414 hu p32
    let p34 := of_not_ne (fun hu => cl150 p26 p33 hu)
    let p35 := fun hu => cl409 hu p34
    let p36 := of_not_ne (fun hu => cl134 hu p25 p35)
    let p37 := fun hu => cl287 hu p36
    cl440 p24 p18 p13 p37 p2
  have cl525 : col 3 = 2 → col 15 = 1 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl432 hu
    let p1 := of_not_ne (fun hu => cl524 hu a2)
    let p2 := fun hu => cl253 p1 hu
    let p3 := of_not_ne (fun hu => cl126 hu p0 p2)
    let p4 := fun hu => cl272 hu p3
    let p5 := fun hu => cl217 a0 hu
    let p6 := of_not_ne (fun hu => cl58 a2 hu p5)
    let p7 := fun hu => cl16 hu a0
    let p8 := fun hu => cl276 hu a1
    let p9 := of_not_ne (fun hu => cl517 p6 hu p7 p8)
    let p10 := fun hu => cl268 hu p9
    let p11 := of_not_ne (fun hu => cl34 p4 hu p10)
    let p12 := fun hu => cl211 a0 hu
    let p13 := of_not_ne (fun hu => cl38 hu p8 p12)
    let p14 := fun hu => cl278 p13 hu
    let p15 := fun hu => cl65 a1 hu
    let p16 := fun hu => cl441 hu p10 p14 p8 p15
    let p17 := fun hu => cl250 p1 hu
    let p18 := of_not_ne (fun hu => cl106 p16 hu p17)
    cl270 p11 p18
  have cl526 : col 40 = 1 → col 15 = 1 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl333 a1 hu
    let p1 := fun hu => cl486 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl218 hu p2
    let p4 := fun hu => cl525 hu a1 a2
    let p5 := of_not_ne (fun hu => cl14 p3 hu p4)
    let p6 := fun hu => cl213 p5 hu
    let p7 := fun hu => cl206 hu p2
    let p8 := fun hu => cl204 hu a0
    let p9 := of_not_ne (fun hu => cl10 p7 p8 hu)
    let p10 := fun hu => cl202 p9 hu
    let p11 := of_not_ne (fun hu => cl54 hu p6 p10)
    let p12 := fun hu => cl305 p11 hu
    let p13 := fun hu => cl216 p5 hu
    let p14 := of_not_ne (fun hu => cl58 a2 p13 hu)
    let p15 := fun hu => cl316 p14 hu
    let p16 := of_not_ne (fun hu => cl146 p12 hu p15)
    let p17 := fun hu => cl302 p11 hu
    let p18 := fun hu => cl390 hu a0
    let p19 := of_not_ne (fun hu => cl114 p17 p18 hu)
    let p20 := fun hu => cl388 p19 hu
    cl516 p16 a1 p20 a2
  have cl527 : col 15 = 1 → col 14 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl432 hu
    let p1 := of_not_ne (fun hu => cl524 hu a1)
    let p2 := fun hu => cl253 p1 hu
    let p3 := of_not_ne (fun hu => cl126 hu p0 p2)
    let p4 := fun hu => cl256 p1 hu
    let p5 := fun hu => cl431 hu
    let p6 := fun hu => cl526 hu a0 a1
    let p7 := of_not_ne (fun hu => cl162 p5 p6 hu)
    let p8 := fun hu => cl244 hu p7
    let p9 := fun hu => cl65 a0 hu
    let p10 := fun hu => cl454 hu p3 p4 p8 p9
    let p11 := fun hu => cl415 hu p7
    let p12 := of_not_ne (fun hu => cl150 p10 hu p11)
    let p13 := fun hu => cl342 hu p12
    let p14 := fun hu => cl408 hu p12
    let p15 := of_not_ne (fun hu => cl134 hu p14 p4)
    let p16 := fun hu => cl410 p15 hu
    let p17 := fun hu => cl330 a0 hu
    let p18 := of_not_ne (fun hu => cl158 p16 p17 hu)
    let p19 := fun hu => cl346 hu p18
    let p20 := of_not_ne (fun hu => cl70 hu p13 p19)
    let p21 := of_not_ne (fun hu => cl490 p20 hu p11)
    let p22 := fun hu => cl387 p21 hu
    let p23 := fun hu => cl173 hu p20
    let p24 := fun hu => cl171 hu a0
    let p25 := of_not_ne (fun hu => cl2 p23 p24 hu)
    let p26 := fun hu => cl178 p25 hu
    let p27 := of_not_ne (fun hu => cl122 hu p22 p26)
    let p28 := fun hu => cl516 hu a0 p26 a1
    let p29 := fun hu => cl333 a0 hu
    let p30 := fun hu => cl486 hu
    let p31 := of_not_ne (fun hu => cl166 hu p29 p30)
    let p32 := fun hu => cl218 hu p31
    let p33 := fun hu => cl525 hu a0 a1
    let p34 := of_not_ne (fun hu => cl14 p32 hu p33)
    let p35 := fun hu => cl216 p34 hu
    let p36 := of_not_ne (fun hu => cl58 a1 p35 hu)
    let p37 := fun hu => cl316 p36 hu
    let p38 := of_not_ne (fun hu => cl146 hu p28 p37)
    cl398 p27 p38
  have cl528 : col 28 = 1 → col 36 ≠ 1 → col 30 ≠ 2 → col 2 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl303 hu a0
    let p1 := fun hu => cl387 a0 hu
    let p2 := of_not_ne (fun hu => cl122 hu p1 a2)
    let p3 := fun hu => cl398 p2 hu
    let p4 := of_not_ne (fun hu => cl146 p3 a1 hu)
    let p5 := fun hu => cl307 hu p4
    let p6 := of_not_ne (fun hu => cl54 hu p0 p5)
    let p7 := fun hu => cl200 hu p6
    let p8 := fun hu => cl512 p2 a1 hu
    let p9 := of_not_ne (fun hu => cl62 hu a4 p8)
    let p10 := fun hu => cl332 p9 hu
    let p11 := fun hu => cl486 hu
    let p12 := of_not_ne (fun hu => cl166 p10 hu p11)
    let p13 := fun hu => cl207 hu p12
    cl10 p7 p13 a3
  have cl529 : col 15 ≠ 2 → col 28 ≠ 1 → col 36 ≠ 1 → col 40 = 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl432 hu
    let p1 := of_not_ne (fun hu => cl524 hu a4)
    let p2 := fun hu => cl253 p1 hu
    let p3 := of_not_ne (fun hu => cl126 hu p0 p2)
    let p4 := fun hu => cl256 p1 hu
    let p5 := fun hu => cl244 hu a3
    let p6 := fun hu => cl454 hu p3 p4 p5 a0
    let p7 := fun hu => cl527 hu a4
    let p8 := of_not_ne (fun hu => cl62 hu p7 a0)
    let p9 := fun hu => cl415 hu a3
    let p10 := of_not_ne (fun hu => cl491 a1 hu a2 p8 p9)
    let p11 := fun hu => cl342 p10 hu
    cl150 p6 p11 p9
  have cl531 : col 37 = 0 → col 15 = 2 → col 40 = 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl407 hu a0
    let p1 := of_not_ne (fun hu => cl515 a1 hu a3)
    let p2 := fun hu => cl256 p1 hu
    let p3 := of_not_ne (fun hu => cl134 p0 hu p2)
    let p4 := fun hu => cl288 hu p3
    let p5 := fun hu => cl283 hu a1
    let p6 := of_not_ne (fun hu => cl42 hu p4 p5)
    let p7 := fun hu => cl284 p6 hu
    let p8 := fun hu => cl250 p1 hu
    let p9 := of_not_ne (fun hu => cl106 p7 hu p8)
    let p10 := fun hu => cl369 hu p9
    let p11 := fun hu => cl322 a1 hu
    let p12 := of_not_ne (fun hu => cl90 hu p10 p11)
    let p13 := fun hu => cl365 p12 hu
    let p14 := fun hu => cl432 hu
    let p15 := fun hu => cl253 p1 hu
    let p16 := of_not_ne (fun hu => cl126 hu p14 p15)
    let p17 := fun hu => cl272 hu p16
    let p18 := fun hu => cl270 hu p9
    let p19 := of_not_ne (fun hu => cl34 p17 p18 hu)
    let p20 := fun hu => cl268 p19 hu
    let p21 := of_not_ne (fun hu => cl98 p13 hu p20)
    let p22 := fun hu => cl279 hu p21
    let p23 := fun hu => cl277 hu a1
    let p24 := of_not_ne (fun hu => cl38 hu p22 p23)
    let p25 := fun hu => cl209 hu p24
    let p26 := fun hu => cl350 hu a0
    let p27 := fun hu => cl247 p1 hu
    let p28 := of_not_ne (fun hu => cl78 p26 hu p27)
    let p29 := fun hu => cl240 hu p28
    let p30 := fun hu => cl244 hu a2
    let p31 := of_not_ne (fun hu => cl22 hu p29 p30)
    let p32 := fun hu => cl233 p31 hu
    let p33 := fun hu => cl292 hu a1
    let p34 := of_not_ne (fun hu => cl46 p32 hu p33)
    let p35 := fun hu => cl198 hu p34
    let p36 := fun hu => cl205 hu a2
    let p37 := of_not_ne (fun hu => cl10 hu p35 p36)
    let p38 := fun hu => cl206 p37 hu
    let p39 := fun hu => cl334 a1 hu
    let p40 := of_not_ne (fun hu => cl166 p38 hu p39)
    let p41 := fun hu => cl219 hu p40
    let p42 := fun hu => cl312 hu p21
    let p43 := of_not_ne (fun hu => cl58 a3 p42 hu)
    let p44 := fun hu => cl217 hu p43
    cl14 p25 p41 p44
  have cl532 : col 15 = 2 → col 40 = 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl292 hu a0
    let p1 := fun hu => cl531 hu a0 a1 a2
    let p2 := fun hu => cl415 hu a1
    let p3 := of_not_ne (fun hu => cl150 p1 hu p2)
    let p4 := fun hu => cl351 hu p3
    let p5 := of_not_ne (fun hu => cl515 a0 hu a2)
    let p6 := fun hu => cl247 p5 hu
    let p7 := of_not_ne (fun hu => cl78 hu p4 p6)
    let p8 := fun hu => cl239 hu p7
    let p9 := of_not_ne (fun hu => cl511 a1 hu p0 p8)
    let p10 := fun hu => cl207 p9 hu
    let p11 := fun hu => cl334 a0 hu
    let p12 := of_not_ne (fun hu => cl166 hu p10 p11)
    let p13 := fun hu => cl218 hu p12
    let p14 := fun hu => cl201 p9 hu
    let p15 := fun hu => cl391 hu a1
    let p16 := fun hu => cl504 hu p14 p15 a0 a2
    let p17 := of_not_ne (fun hu => cl14 p13 hu p16)
    let p18 := fun hu => cl408 hu p3
    let p19 := fun hu => cl256 p5 hu
    let p20 := of_not_ne (fun hu => cl134 hu p18 p19)
    let p21 := fun hu => cl287 hu p20
    let p22 := fun hu => cl283 hu a0
    let p23 := of_not_ne (fun hu => cl42 p21 hu p22)
    let p24 := fun hu => cl285 p23 hu
    let p25 := fun hu => cl250 p5 hu
    let p26 := of_not_ne (fun hu => cl106 hu p24 p25)
    let p27 := fun hu => cl368 hu p26
    let p28 := fun hu => cl322 a0 hu
    let p29 := of_not_ne (fun hu => cl90 p27 hu p28)
    let p30 := fun hu => cl366 p29 hu
    let p31 := fun hu => cl277 hu a0
    cl510 p17 p30 p31 a2
  have cl533 : col 40 = 2 → col 14 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl532 hu a0 a1
    let p1 := fun hu => cl527 hu a1
    let p2 := of_not_ne (fun hu => cl62 hu p1 p0)
    let p3 := fun hu => cl257 hu p2
    let p4 := fun hu => cl437 hu
    let p5 := of_not_ne (fun hu => cl30 p3 p4 hu)
    let p6 := fun hu => cl262 p5 hu
    let p7 := fun hu => cl468 hu p6 a1
    let p8 := fun hu => cl522 p2 hu a1
    let p9 := fun hu => cl205 hu a0
    let p10 := fun hu => cl528 hu p7 p8 p9 p1
    cl529 p0 p10 p7 a0 a1
  have cl534 : col 15 = 0 → col 14 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl524 hu a1)
    let p1 := fun hu => cl431 hu
    let p2 := fun hu => cl533 hu a1
    let p3 := of_not_ne (fun hu => cl162 p1 hu p2)
    let p4 := fun hu => cl243 hu p3
    let p5 := fun hu => cl475 hu a0 p4
    let p6 := fun hu => cl323 a0 hu
    let p7 := fun hu => cl439 hu
    let p8 := of_not_ne (fun hu => cl142 p6 p7 hu)
    let p9 := fun hu => cl232 hu p8
    cl482 p0 p5 p9
  have cl535 : col 24 = 1 → col 3 ≠ 1 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl312 hu a0
    let p1 := of_not_ne (fun hu => cl58 a2 p0 hu)
    let p2 := fun hu => cl217 hu p1
    let p3 := of_not_ne (fun hu => cl14 hu a1 p2)
    let p4 := fun hu => cl279 hu a0
    let p5 := fun hu => cl534 hu a2
    let p6 := fun hu => cl527 hu a2
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl277 hu p7
    let p9 := of_not_ne (fun hu => cl38 hu p4 p8)
    cl209 p3 p9
  have cl536 : col 33 = 0 → col 17 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl410 a0 hu
    let p1 := fun hu => cl534 hu a2
    let p2 := fun hu => cl527 hu a2
    let p3 := of_not_ne (fun hu => cl62 p1 p2 hu)
    let p4 := fun hu => cl331 p3 hu
    let p5 := of_not_ne (fun hu => cl158 p0 hu p4)
    let p6 := fun hu => cl345 hu p5
    let p7 := fun hu => cl431 hu
    let p8 := fun hu => cl533 hu a2
    let p9 := of_not_ne (fun hu => cl162 p7 hu p8)
    let p10 := fun hu => cl135 a0 hu
    let p11 := fun hu => cl407 a0 hu
    let p12 := of_not_ne (fun hu => cl513 p9 hu p4 p10 p11)
    let p13 := fun hu => cl340 hu p12
    cl70 a1 p6 p13
  have cl537 : col 26 = 1 → col 24 ≠ 1 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl432 hu
    let p1 := of_not_ne (fun hu => cl524 hu a2)
    let p2 := fun hu => cl253 p1 hu
    let p3 := of_not_ne (fun hu => cl126 hu p0 p2)
    let p4 := fun hu => cl272 hu p3
    let p5 := fun hu => cl270 hu a0
    let p6 := of_not_ne (fun hu => cl34 p4 p5 hu)
    let p7 := fun hu => cl369 hu a0
    let p8 := fun hu => cl534 hu a2
    let p9 := fun hu => cl527 hu a2
    let p10 := of_not_ne (fun hu => cl62 p8 p9 hu)
    let p11 := fun hu => cl322 p10 hu
    let p12 := of_not_ne (fun hu => cl90 hu p7 p11)
    let p13 := fun hu => cl365 p12 hu
    let p14 := of_not_ne (fun hu => cl98 p13 a1 hu)
    cl268 p6 p14
  have cl538 : col 33 ≠ 1 → col 30 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl524 hu a2)
    let p1 := fun hu => cl256 p0 hu
    let p2 := of_not_ne (fun hu => cl134 hu a0 p1)
    let p3 := of_not_ne (fun hu => cl536 p2 hu a2)
    let p4 := fun hu => cl173 hu p3
    let p5 := fun hu => cl534 hu a2
    let p6 := fun hu => cl527 hu a2
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl172 hu p7
    let p9 := of_not_ne (fun hu => cl2 p4 hu p8)
    let p10 := fun hu => cl431 hu
    let p11 := fun hu => cl533 hu a2
    let p12 := of_not_ne (fun hu => cl162 p10 hu p11)
    let p13 := fun hu => cl331 p7 hu
    let p14 := fun hu => cl407 p2 hu
    let p15 := of_not_ne (fun hu => cl513 p12 hu p13 a0 p14)
    let p16 := fun hu => cl388 p15 hu
    let p17 := of_not_ne (fun hu => cl122 a1 hu p16)
    cl177 p9 p17
  have cl539 : col 36 ≠ 1 → col 14 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl534 hu a1
    let p1 := fun hu => cl527 hu a1
    let p2 := of_not_ne (fun hu => cl62 p0 p1 hu)
    let p3 := fun hu => cl512 hu a0 p2
    let p4 := of_not_ne (fun hu => cl538 hu p3 a1)
    let p5 := fun hu => cl288 hu p4
    let p6 := fun hu => cl283 hu p2
    let p7 := of_not_ne (fun hu => cl42 hu p5 p6)
    let p8 := fun hu => cl284 p7 hu
    let p9 := of_not_ne (fun hu => cl524 hu a1)
    let p10 := fun hu => cl250 p9 hu
    let p11 := of_not_ne (fun hu => cl106 p8 hu p10)
    let p12 := of_not_ne (fun hu => cl537 p11 hu a1)
    let p13 := of_not_ne (fun hu => cl535 p12 hu a1)
    let p14 := fun hu => cl219 p13 hu
    let p15 := fun hu => cl486 hu
    let p16 := of_not_ne (fun hu => cl166 hu p14 p15)
    let p17 := fun hu => cl206 hu p16
    let p18 := fun hu => cl431 hu
    let p19 := fun hu => cl533 hu a1
    let p20 := of_not_ne (fun hu => cl162 p18 hu p19)
    let p21 := fun hu => cl204 hu p20
    let p22 := of_not_ne (fun hu => cl10 p17 p21 hu)
    let p23 := fun hu => cl312 hu p12
    let p24 := of_not_ne (fun hu => cl58 a1 p23 hu)
    let p25 := fun hu => cl316 p24 hu
    let p26 := of_not_ne (fun hu => cl146 hu a0 p25)
    let p27 := fun hu => cl305 hu p26
    let p28 := fun hu => cl213 p13 hu
    let p29 := of_not_ne (fun hu => cl54 p27 p28 hu)
    cl202 p22 p29
  have cl540 : col 33 = 1 → col 14 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl539 hu a1)
    let p1 := fun hu => cl399 hu p0
    let p2 := fun hu => cl306 hu p0
    let p3 := fun hu => cl288 hu a0
    let p4 := fun hu => cl534 hu a1
    let p5 := fun hu => cl527 hu a1
    let p6 := of_not_ne (fun hu => cl62 p4 p5 hu)
    let p7 := fun hu => cl283 hu p6
    let p8 := of_not_ne (fun hu => cl42 hu p3 p7)
    let p9 := fun hu => cl284 p8 hu
    let p10 := of_not_ne (fun hu => cl524 hu a1)
    let p11 := fun hu => cl250 p10 hu
    let p12 := of_not_ne (fun hu => cl106 p9 hu p11)
    let p13 := of_not_ne (fun hu => cl537 p12 hu a1)
    let p14 := of_not_ne (fun hu => cl535 p13 hu a1)
    let p15 := fun hu => cl219 p14 hu
    let p16 := fun hu => cl255 hu a0
    let p17 := fun hu => cl485 p16 hu
    let p18 := of_not_ne (fun hu => cl166 hu p15 p17)
    let p19 := fun hu => cl206 hu p18
    let p20 := fun hu => cl431 hu
    let p21 := fun hu => cl533 hu a1
    let p22 := of_not_ne (fun hu => cl162 p20 hu p21)
    let p23 := fun hu => cl204 hu p22
    let p24 := of_not_ne (fun hu => cl10 p19 p23 hu)
    let p25 := fun hu => cl202 p24 hu
    let p26 := of_not_ne (fun hu => cl54 hu p2 p25)
    let p27 := fun hu => cl302 p26 hu
    let p28 := fun hu => cl390 hu p22
    let p29 := of_not_ne (fun hu => cl114 p27 p28 hu)
    let p30 := fun hu => cl388 p29 hu
    let p31 := of_not_ne (fun hu => cl122 hu p1 p30)
    let p32 := fun hu => cl176 hu p31
    let p33 := fun hu => cl411 a0 hu
    let p34 := fun hu => cl331 p6 hu
    let p35 := of_not_ne (fun hu => cl158 hu p33 p34)
    let p36 := fun hu => cl344 hu p35
    let p37 := fun hu => cl340 hu p29
    let p38 := of_not_ne (fun hu => cl70 p36 hu p37)
    let p39 := fun hu => cl174 hu p38
    let p40 := fun hu => cl172 hu p6
    cl2 p32 p39 p40
  have cl541 : col 14 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl539 hu a0)
    let p1 := fun hu => cl306 hu p0
    let p2 := fun hu => cl431 hu
    let p3 := fun hu => cl533 hu a0
    let p4 := of_not_ne (fun hu => cl162 p2 hu p3)
    let p5 := fun hu => cl534 hu a0
    let p6 := fun hu => cl527 hu a0
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl331 p7 hu
    let p9 := fun hu => cl540 hu a0
    let p10 := of_not_ne (fun hu => cl524 hu a0)
    let p11 := fun hu => cl256 p10 hu
    let p12 := of_not_ne (fun hu => cl134 hu p9 p11)
    let p13 := fun hu => cl407 p12 hu
    let p14 := of_not_ne (fun hu => cl513 p4 hu p8 p9 p13)
    let p15 := fun hu => cl304 hu p14
    let p16 := of_not_ne (fun hu => cl54 hu p1 p15)
    let p17 := fun hu => cl212 hu p16
    let p18 := fun hu => cl315 hu p0
    let p19 := of_not_ne (fun hu => cl58 a0 p18 hu)
    let p20 := fun hu => cl217 hu p19
    let p21 := of_not_ne (fun hu => cl14 p17 hu p20)
    let p22 := fun hu => cl287 hu p12
    let p23 := fun hu => cl283 hu p7
    let p24 := of_not_ne (fun hu => cl42 p22 hu p23)
    let p25 := fun hu => cl285 p24 hu
    let p26 := fun hu => cl250 p10 hu
    let p27 := of_not_ne (fun hu => cl106 hu p25 p26)
    let p28 := fun hu => cl368 hu p27
    let p29 := fun hu => cl322 p7 hu
    let p30 := of_not_ne (fun hu => cl90 p28 hu p29)
    let p31 := fun hu => cl366 p30 hu
    let p32 := fun hu => cl277 hu p7
    cl510 p21 p31 p32 a0
  have cl544 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl215 a0 hu
    cl541 p0
  have cl545 : col 18 = 0 → False := fun a0 =>
    let p0 := fun hu => cl308 hu a0
    cl541 p0
  have cl546 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl311 hu a0
    cl541 p0
  have cl547 : col 36 = 0 → False := fun a0 =>
    let p0 := fun hu => cl147 a0 hu
    let p1 := fun hu => cl314 hu a0
    cl539 p0 p1
  have cl548 : col 18 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl545 hu
    let p1 := fun hu => cl438 hu
    cl74 p0 p1 a0
  have cl549 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl265 a0 hu
    cl548 p0
  have cl550 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl349 hu a0
    cl548 p0
  have cl551 : col 15 = 2 → col 30 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl259 hu a0
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl260 p2 hu
    let p4 := of_not_ne (fun hu => cl512 a1 hu a0)
    let p5 := fun hu => cl381 hu p4
    let p6 := fun hu => cl550 hu
    cl110 p3 p5 p6
  have cl552 : col 2 = 2 → col 15 = 0 → col 28 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl205 a0 hu
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl390 hu p2
    let p4 := fun hu => cl290 hu a1
    let p5 := fun hu => cl199 a0 hu
    let p6 := of_not_ne (fun hu => cl46 p4 hu p5)
    let p7 := fun hu => cl234 hu p6
    let p8 := fun hu => cl475 hu a1 p7
    let p9 := fun hu => cl323 a1 hu
    let p10 := fun hu => cl439 hu
    let p11 := of_not_ne (fun hu => cl142 p9 p10 hu)
    let p12 := fun hu => cl232 hu p11
    let p13 := fun hu => cl476 hu a3 p8 p12
    let p14 := fun hu => cl490 hu p3 p13
    let p15 := fun hu => cl329 a1 hu
    let p16 := fun hu => cl488 hu p15 a3 p12 p8
    let p17 := of_not_ne (fun hu => cl70 p14 p16 hu)
    let p18 := of_not_ne (fun hu => cl114 a2 p3 hu)
    cl340 p17 p18
  have cl553 : col 13 = 1 → col 15 = 0 → col 28 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl303 a0 hu
    let p1 := fun hu => cl329 a1 hu
    let p2 := fun hu => cl323 a1 hu
    let p3 := fun hu => cl439 hu
    let p4 := of_not_ne (fun hu => cl142 p2 p3 hu)
    let p5 := fun hu => cl232 hu p4
    let p6 := fun hu => cl431 hu
    let p7 := of_not_ne (fun hu => cl114 a2 p0 hu)
    let p8 := fun hu => cl391 p7 hu
    let p9 := of_not_ne (fun hu => cl162 p6 hu p8)
    let p10 := fun hu => cl243 hu p9
    let p11 := fun hu => cl475 hu a1 p10
    let p12 := fun hu => cl488 hu p1 a3 p5 p11
    let p13 := fun hu => cl306 a0 hu
    let p14 := fun hu => cl476 hu a3 p11 p5
    cl491 p0 p12 p13 a1 p14
  have cl554 : col 30 = 0 → col 15 ≠ 1 → col 33 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl551 hu a0
    let p1 := of_not_ne (fun hu => cl62 hu a1 p0)
    let p2 := fun hu => cl332 p1 hu
    let p3 := fun hu => cl486 hu
    let p4 := of_not_ne (fun hu => cl166 p2 hu p3)
    let p5 := fun hu => cl207 hu p4
    let p6 := fun hu => cl386 hu a0
    let p7 := fun hu => cl552 hu p1 p6 a2
    let p8 := of_not_ne (fun hu => cl10 hu p5 p7)
    let p9 := fun hu => cl200 p8 hu
    let p10 := fun hu => cl553 hu p1 p6 a2
    let p11 := fun hu => cl544 hu
    let p12 := fun hu => cl219 hu p4
    let p13 := of_not_ne (fun hu => cl14 p11 p12 hu)
    let p14 := fun hu => cl214 p13 hu
    cl54 p9 p10 p14
  have cl555 : col 28 ≠ 0 → col 15 = 0 → col 33 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl332 a1 hu
    let p1 := fun hu => cl483 a1 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl207 hu p2
    let p4 := fun hu => cl552 hu a1 a0 a2
    let p5 := of_not_ne (fun hu => cl10 hu p3 p4)
    let p6 := fun hu => cl200 p5 hu
    let p7 := fun hu => cl553 hu a1 a0 a2
    let p8 := fun hu => cl544 hu
    let p9 := fun hu => cl219 hu p2
    let p10 := of_not_ne (fun hu => cl14 p8 p9 hu)
    let p11 := fun hu => cl214 p10 hu
    cl54 p6 p7 p11
  have cl556 : col 15 = 0 → col 30 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl431 hu
    let p1 := of_not_ne (fun hu => cl555 hu a0 a2)
    let p2 := fun hu => cl338 hu p1
    let p3 := fun hu => cl170 hu a0
    let p4 := fun hu => cl302 hu p1
    let p5 := fun hu => cl544 hu
    let p6 := fun hu => cl332 a0 hu
    let p7 := fun hu => cl483 a0 hu
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl219 hu p8
    let p10 := of_not_ne (fun hu => cl14 p5 p9 hu)
    let p11 := fun hu => cl214 p10 hu
    let p12 := of_not_ne (fun hu => cl54 p4 hu p11)
    let p13 := fun hu => cl306 p12 hu
    let p14 := of_not_ne (fun hu => cl487 hu a1 p13 a0)
    let p15 := fun hu => cl177 hu p14
    let p16 := of_not_ne (fun hu => cl2 p3 p15 hu)
    let p17 := fun hu => cl175 p16 hu
    let p18 := of_not_ne (fun hu => cl70 p2 hu p17)
    let p19 := fun hu => cl329 a0 hu
    let p20 := fun hu => cl323 a0 hu
    let p21 := fun hu => cl439 hu
    let p22 := of_not_ne (fun hu => cl142 p20 p21 hu)
    let p23 := fun hu => cl232 hu p22
    let p24 := of_not_ne (fun hu => cl488 p18 p19 a2 p23 hu)
    let p25 := of_not_ne (fun hu => cl475 p24 a0 hu)
    let p26 := fun hu => cl243 p25 hu
    let p27 := fun hu => cl350 p24 hu
    let p28 := fun hu => cl342 p18 hu
    let p29 := of_not_ne (fun hu => cl150 p27 p28 hu)
    let p30 := fun hu => cl415 p29 hu
    cl162 p0 p26 p30
  have cl557 : col 17 = 1 → col 2 ≠ 1 → col 15 = 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl325 a2 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl230 hu p2
    let p4 := fun hu => cl319 a2 hu
    let p5 := fun hu => cl292 hu a2
    let p6 := fun hu => cl342 a0 hu
    let p7 := fun hu => cl345 a0 hu
    let p8 := fun hu => cl331 a2 hu
    let p9 := of_not_ne (fun hu => cl158 hu p7 p8)
    let p10 := fun hu => cl410 hu p9
    let p11 := of_not_ne (fun hu => cl134 p10 a3 hu)
    let p12 := fun hu => cl409 p11 hu
    let p13 := of_not_ne (fun hu => cl150 hu p6 p12)
    let p14 := fun hu => cl350 hu p13
    let p15 := fun hu => cl507 hu a1 p4 p5 p14
    let p16 := fun hu => cl256 hu p11
    let p17 := fun hu => cl508 hu p14 p16
    cl18 p3 p15 p17
  have cl558 : col 19 ≠ 0 → col 6 ≠ 2 → col 2 ≠ 1 → col 15 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl319 a3 hu
    let p1 := fun hu => cl292 hu a3
    let p2 := fun hu => cl507 hu a2 p0 p1 a0
    let p3 := fun hu => cl508 hu a0 a1
    let p4 := of_not_ne (fun hu => cl18 hu p2 p3)
    let p5 := fun hu => cl439 hu
    let p6 := fun hu => cl325 a3 hu
    let p7 := of_not_ne (fun hu => cl142 hu p5 p6)
    cl230 p4 p7
  have cl559 : col 19 = 0 → col 28 = 0 → col 15 = 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl302 hu a1
    let p1 := fun hu => cl389 a1 hu
    let p2 := fun hu => cl116 a1 hu
    let p3 := fun hu => cl331 a2 hu
    let p4 := fun hu => cl350 a0 hu
    let p5 := fun hu => cl513 hu p2 p3 a3 p4
    let p6 := of_not_ne (fun hu => cl162 p1 p5 hu)
    let p7 := fun hu => cl292 hu a2
    let p8 := fun hu => cl239 hu a0
    let p9 := of_not_ne (fun hu => cl511 p6 hu p7 p8)
    let p10 := fun hu => cl201 p9 hu
    let p11 := fun hu => cl386 a1 hu
    let p12 := of_not_ne (fun hu => cl538 a3 p11 hu)
    let p13 := fun hu => cl437 hu
    let p14 := fun hu => cl259 hu a2
    let p15 := of_not_ne (fun hu => cl30 hu p13 p14)
    let p16 := fun hu => cl260 p15 hu
    let p17 := of_not_ne (fun hu => cl460 p12 p16 p0 hu)
    let p18 := fun hu => cl214 p17 hu
    cl54 p0 p10 p18
  have cl560 : col 28 = 0 → col 15 ≠ 1 → col 33 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl386 a0 hu
    let p1 := fun hu => cl556 hu p0 a2
    let p2 := of_not_ne (fun hu => cl62 p1 a1 hu)
    let p3 := fun hu => cl559 hu a0 p2 a2
    let p4 := fun hu => cl302 hu a0
    let p5 := of_not_ne (fun hu => cl538 a2 p0 hu)
    let p6 := fun hu => cl437 hu
    let p7 := fun hu => cl259 hu p2
    let p8 := of_not_ne (fun hu => cl30 hu p6 p7)
    let p9 := fun hu => cl260 p8 hu
    let p10 := of_not_ne (fun hu => cl460 p5 p9 p4 hu)
    let p11 := fun hu => cl214 p10 hu
    let p12 := of_not_ne (fun hu => cl54 p4 hu p11)
    let p13 := fun hu => cl201 hu p12
    let p14 := of_not_ne (fun hu => cl558 p3 hu p13 p2)
    let p15 := fun hu => cl256 p14 hu
    let p16 := of_not_ne (fun hu => cl134 hu a2 p15)
    let p17 := fun hu => cl407 p16 hu
    let p18 := fun hu => cl439 hu
    let p19 := fun hu => cl325 p2 hu
    let p20 := of_not_ne (fun hu => cl142 hu p18 p19)
    let p21 := fun hu => cl230 hu p20
    let p22 := fun hu => cl319 p2 hu
    let p23 := fun hu => cl292 hu p2
    let p24 := fun hu => cl507 hu p13 p22 p23 p3
    let p25 := of_not_ne (fun hu => cl18 p21 p24 hu)
    let p26 := fun hu => cl226 p25 hu
    let p27 := of_not_ne (fun hu => cl78 p3 hu p26)
    let p28 := fun hu => cl351 p27 hu
    let p29 := fun hu => cl338 hu a0
    let p30 := fun hu => cl557 hu p13 p2 a2
    let p31 := of_not_ne (fun hu => cl70 p29 p30 hu)
    let p32 := fun hu => cl343 p31 hu
    cl150 p17 p28 p32
  have cl561 : col 15 ≠ 1 → col 33 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl554 hu a0 a1
    let p1 := fun hu => cl547 hu
    let p2 := fun hu => cl437 hu
    let p3 := fun hu => cl556 hu p0 a1
    let p4 := of_not_ne (fun hu => cl62 p3 a0 hu)
    let p5 := fun hu => cl259 hu p4
    let p6 := of_not_ne (fun hu => cl30 hu p2 p5)
    let p7 := fun hu => cl260 p6 hu
    let p8 := fun hu => cl550 hu
    let p9 := of_not_ne (fun hu => cl110 p7 hu p8)
    let p10 := fun hu => cl381 p9 hu
    let p11 := of_not_ne (fun hu => cl146 p1 p10 hu)
    let p12 := fun hu => cl400 hu p11
    let p13 := of_not_ne (fun hu => cl122 p0 hu p12)
    let p14 := fun hu => cl177 hu p13
    let p15 := fun hu => cl172 hu p4
    let p16 := of_not_ne (fun hu => cl2 hu p14 p15)
    let p17 := fun hu => cl173 p16 hu
    let p18 := fun hu => cl560 hu a0 a1
    let p19 := fun hu => cl387 hu p13
    let p20 := of_not_ne (fun hu => cl114 p18 p19 hu)
    let p21 := fun hu => cl340 hu p20
    let p22 := of_not_ne (fun hu => cl70 p17 hu p21)
    let p23 := fun hu => cl431 hu
    let p24 := fun hu => cl391 p20 hu
    let p25 := of_not_ne (fun hu => cl162 p23 hu p24)
    let p26 := fun hu => cl204 hu p25
    cl557 p22 p26 p4 a1
  have cl562 : col 17 = 2 → col 28 = 1 → col 15 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl547 hu
    let p1 := fun hu => cl387 a1 hu
    let p2 := fun hu => cl73 hu a0
    let p3 := fun hu => cl346 a0 hu
    let p4 := of_not_ne (fun hu => cl472 a2 hu p1 p2 p3)
    let p5 := fun hu => cl383 hu p4
    let p6 := fun hu => cl550 hu
    let p7 := of_not_ne (fun hu => cl110 p5 hu p6)
    let p8 := fun hu => cl381 p7 hu
    let p9 := fun hu => cl171 hu a2
    let p10 := fun hu => cl175 hu a0
    let p11 := of_not_ne (fun hu => cl2 hu p9 p10)
    let p12 := fun hu => cl176 p11 hu
    let p13 := of_not_ne (fun hu => cl122 p12 p1 hu)
    let p14 := fun hu => cl400 p13 hu
    cl146 p0 p8 p14
  have cl563 : col 33 = 0 → col 15 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl549 hu
    let p1 := fun hu => cl546 hu
    let p2 := fun hu => cl276 hu a1
    let p3 := fun hu => cl65 a1 hu
    let p4 := fun hu => cl441 hu p0 p1 p2 p3
    let p5 := fun hu => cl287 hu a0
    let p6 := fun hu => cl282 hu a1
    let p7 := of_not_ne (fun hu => cl42 p5 p6 hu)
    let p8 := fun hu => cl286 p7 hu
    let p9 := of_not_ne (fun hu => cl106 p4 hu p8)
    let p10 := fun hu => cl270 hu p9
    let p11 := of_not_ne (fun hu => cl34 hu p10 p0)
    let p12 := fun hu => cl272 p11 hu
    let p13 := fun hu => cl432 hu
    let p14 := fun hu => cl254 hu a0
    let p15 := fun hu => cl249 hu p9
    let p16 := of_not_ne (fun hu => cl26 p14 p15 hu)
    let p17 := fun hu => cl253 p16 hu
    cl126 p12 p13 p17
  have cl564 : col 17 ≠ 1 → col 2 = 1 → col 33 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl561 hu a2)
    let p1 := of_not_ne (fun hu => cl541 hu)
    let p2 := fun hu => cl330 p0 hu
    let p3 := fun hu => cl563 hu p0
    let p4 := of_not_ne (fun hu => cl134 p3 a2 hu)
    let p5 := fun hu => cl412 p4 hu
    let p6 := of_not_ne (fun hu => cl158 hu p2 p5)
    let p7 := fun hu => cl344 hu p6
    let p8 := of_not_ne (fun hu => cl70 p7 a0 hu)
    let p9 := fun hu => cl562 p8 hu p0
    let p10 := fun hu => cl431 hu
    let p11 := fun hu => cl204 a1 hu
    let p12 := of_not_ne (fun hu => cl162 p10 p11 hu)
    let p13 := fun hu => cl391 hu p12
    let p14 := of_not_ne (fun hu => cl114 hu p9 p13)
    let p15 := fun hu => cl302 hu p14
    let p16 := fun hu => cl201 a1 hu
    let p17 := of_not_ne (fun hu => cl54 p15 p16 hu)
    let p18 := fun hu => cl214 hu p17
    let p19 := of_not_ne (fun hu => cl460 p1 hu p15 p18)
    let p20 := fun hu => cl383 p19 hu
    let p21 := of_not_ne (fun hu => cl444 p1 hu p15 p18)
    let p22 := fun hu => cl399 hu p21
    cl472 p0 p20 p22 a0 p5
  have cl565 : col 2 = 1 → col 33 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl564 hu a0 a1)
    let p1 := fun hu => cl339 p0 hu
    let p2 := fun hu => cl431 hu
    let p3 := fun hu => cl204 a0 hu
    let p4 := of_not_ne (fun hu => cl162 p2 p3 hu)
    let p5 := fun hu => cl391 hu p4
    let p6 := of_not_ne (fun hu => cl114 hu p1 p5)
    let p7 := fun hu => cl386 p6 hu
    let p8 := of_not_ne (fun hu => cl541 hu)
    let p9 := fun hu => cl302 hu p6
    let p10 := fun hu => cl201 a0 hu
    let p11 := of_not_ne (fun hu => cl54 p9 p10 hu)
    let p12 := fun hu => cl214 hu p11
    let p13 := of_not_ne (fun hu => cl444 p8 hu p9 p12)
    let p14 := fun hu => cl399 hu p13
    let p15 := of_not_ne (fun hu => cl122 p7 p14 hu)
    let p16 := of_not_ne (fun hu => cl460 p8 hu p9 p12)
    let p17 := fun hu => cl383 p16 hu
    let p18 := of_not_ne (fun hu => cl561 hu a1)
    let p19 := fun hu => cl327 p18 hu
    let p20 := of_not_ne (fun hu => cl154 p17 p19 hu)
    cl403 p15 p20
  have cl566 : col 33 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl561 hu a0)
    let p1 := fun hu => cl318 p0 hu
    let p2 := fun hu => cl333 p0 hu
    let p3 := fun hu => cl486 hu
    let p4 := of_not_ne (fun hu => cl166 hu p2 p3)
    let p5 := fun hu => cl206 hu p4
    let p6 := fun hu => cl565 hu a0
    let p7 := of_not_ne (fun hu => cl10 p5 p6 hu)
    let p8 := fun hu => cl291 hu p0
    let p9 := of_not_ne (fun hu => cl494 p7 p8 hu)
    let p10 := fun hu => cl238 p9 hu
    let p11 := of_not_ne (fun hu => cl66 hu p1 p10)
    let p12 := fun hu => cl221 hu p11
    let p13 := fun hu => cl199 p7 hu
    let p14 := fun hu => cl431 hu
    let p15 := fun hu => cl205 p7 hu
    let p16 := of_not_ne (fun hu => cl162 p14 hu p15)
    let p17 := fun hu => cl414 hu p16
    let p18 := fun hu => cl563 hu p0
    let p19 := of_not_ne (fun hu => cl134 p18 a0 hu)
    let p20 := fun hu => cl409 p19 hu
    let p21 := of_not_ne (fun hu => cl150 hu p17 p20)
    let p22 := fun hu => cl350 hu p21
    let p23 := fun hu => cl507 hu p6 p10 p13 p22
    let p24 := fun hu => cl256 hu p19
    let p25 := fun hu => cl508 hu p22 p24
    cl18 p12 p23 p25
  have cl569 : col 6 = 1 → False := fun a0 =>
    let p0 := fun hu => cl255 a0 hu
    cl566 p0
  have cl570 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl282 a0 hu
    let p1 := fun hu => cl288 a0 hu
    cl561 p0 p1
  have cl571 : col 37 = 1 → False := fun a0 =>
    let p0 := fun hu => cl408 hu a0
    cl566 p0
  have cl573 : col 36 = 1 → col 30 ≠ 0 → col 0 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl399 hu a0
    let p1 := of_not_ne (fun hu => cl122 a1 p0 hu)
    let p2 := fun hu => cl178 hu p1
    let p3 := of_not_ne (fun hu => cl2 hu a2 p2)
    let p4 := fun hu => cl170 p3 hu
    let p5 := fun hu => cl381 hu a0
    let p6 := fun hu => cl550 hu
    let p7 := of_not_ne (fun hu => cl110 hu p5 p6)
    let p8 := fun hu => cl383 p7 hu
    let p9 := fun hu => cl403 p1 hu
    let p10 := of_not_ne (fun hu => cl154 p8 hu p9)
    let p11 := fun hu => cl327 hu p10
    let p12 := fun hu => cl260 hu p7
    let p13 := fun hu => cl437 hu
    let p14 := of_not_ne (fun hu => cl30 p12 p13 hu)
    let p15 := fun hu => cl259 p14 hu
    cl62 p4 p11 p15
  have cl574 : col 15 = 0 → col 15 ≠ 2 → col 9 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl546 hu
    let p2 := fun hu => cl275 hu a0
    let p3 := of_not_ne (fun hu => cl38 p2 hu a2)
    let p4 := fun hu => cl279 p3 hu
    let p5 := of_not_ne (fun hu => cl98 p1 p4 hu)
    let p6 := of_not_ne (fun hu => cl446 p5 p2 hu a1)
    let p7 := fun hu => cl369 p6 hu
    let p8 := fun hu => cl281 hu a0
    let p9 := fun hu => cl570 hu
    let p10 := of_not_ne (fun hu => cl42 p8 p9 hu)
    let p11 := fun hu => cl286 p10 hu
    let p12 := of_not_ne (fun hu => cl106 hu p7 p11)
    let p13 := fun hu => cl248 hu p12
    let p14 := fun hu => cl569 hu
    let p15 := of_not_ne (fun hu => cl26 p13 p14 hu)
    let p16 := fun hu => cl323 a0 hu
    let p17 := fun hu => cl439 hu
    let p18 := of_not_ne (fun hu => cl142 p16 p17 hu)
    let p19 := fun hu => cl232 hu p18
    let p20 := of_not_ne (fun hu => cl482 p15 hu p19)
    let p21 := of_not_ne (fun hu => cl475 p20 a0 hu)
    let p22 := fun hu => cl243 p21 hu
    let p23 := fun hu => cl350 p20 hu
    let p24 := fun hu => cl571 hu
    let p25 := of_not_ne (fun hu => cl150 p23 p24 hu)
    let p26 := fun hu => cl415 p25 hu
    cl162 p0 p22 p26
  have cl575 : col 6 = 2 → col 26 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl253 a0 hu
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl272 hu p2
    let p4 := fun hu => cl250 a0 hu
    let p5 := of_not_ne (fun hu => cl106 a1 hu p4)
    let p6 := fun hu => cl270 hu p5
    let p7 := fun hu => cl549 hu
    cl34 p3 p6 p7
  have cl576 : col 15 ≠ 2 → col 2 ≠ 1 → col 9 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl574 hu a0 a2
    let p1 := of_not_ne (fun hu => cl62 p0 hu a0)
    let p2 := fun hu => cl333 p1 hu
    let p3 := fun hu => cl486 hu
    let p4 := of_not_ne (fun hu => cl166 hu p2 p3)
    let p5 := fun hu => cl206 hu p4
    let p6 := of_not_ne (fun hu => cl10 p5 a1 hu)
    let p7 := fun hu => cl291 hu p1
    let p8 := of_not_ne (fun hu => cl494 p6 p7 hu)
    let p9 := fun hu => cl238 p8 hu
    let p10 := fun hu => cl199 p6 hu
    let p11 := fun hu => cl569 hu
    let p12 := fun hu => cl549 hu
    let p13 := fun hu => cl546 hu
    let p14 := fun hu => cl276 hu p1
    let p15 := fun hu => cl441 hu p12 p13 p14 a0
    let p16 := fun hu => cl575 hu p15
    let p17 := of_not_ne (fun hu => cl26 hu p11 p16)
    let p18 := fun hu => cl245 p17 hu
    let p19 := fun hu => cl507 hu a1 p9 p10 p18
    let p20 := fun hu => cl508 hu p18 p16
    let p21 := of_not_ne (fun hu => cl18 hu p19 p20)
    let p22 := fun hu => cl318 p1 hu
    let p23 := of_not_ne (fun hu => cl66 hu p22 p9)
    cl221 p21 p23
  have cl577 : col 6 ≠ 2 → col 15 = 2 → col 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl569 hu
    let p1 := of_not_ne (fun hu => cl26 hu p0 a0)
    let p2 := of_not_ne (fun hu => cl558 hu a0 a2 a1)
    cl245 p1 p2
  have cl578 : col 2 ≠ 1 → col 9 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl570 hu
    let p1 := of_not_ne (fun hu => cl576 hu a0 a1)
    let p2 := fun hu => cl283 hu p1
    let p3 := of_not_ne (fun hu => cl42 hu p0 p2)
    let p4 := of_not_ne (fun hu => cl577 hu p1 a0)
    let p5 := of_not_ne (fun hu => cl575 p4 hu)
    cl284 p3 p5
  have cl579 : col 28 = 0 → col 0 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl302 hu a0
    let p1 := fun hu => cl547 hu
    let p2 := fun hu => cl386 a0 hu
    let p3 := fun hu => cl573 hu p2 a1
    let p4 := of_not_ne (fun hu => cl146 p1 p3 hu)
    let p5 := fun hu => cl307 hu p4
    let p6 := of_not_ne (fun hu => cl54 p0 hu p5)
    let p7 := fun hu => cl201 hu p6
    let p8 := of_not_ne (fun hu => cl541 hu)
    let p9 := of_not_ne (fun hu => cl444 p8 p3 p0 hu)
    let p10 := fun hu => cl211 p9 hu
    cl578 p7 p10
  have cl580 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl391 a0 hu
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl204 hu p2
    let p4 := fun hu => cl544 hu
    let p5 := of_not_ne (fun hu => cl578 p3 hu)
    let p6 := fun hu => cl211 hu p5
    let p7 := of_not_ne (fun hu => cl14 p4 hu p6)
    let p8 := fun hu => cl213 p7 hu
    let p9 := fun hu => cl304 hu a0
    let p10 := of_not_ne (fun hu => cl54 hu p8 p9)
    let p11 := fun hu => cl200 hu p10
    let p12 := of_not_ne (fun hu => cl10 p11 p3 hu)
    let p13 := fun hu => cl219 p7 hu
    let p14 := fun hu => cl486 hu
    let p15 := of_not_ne (fun hu => cl166 hu p13 p14)
    let p16 := fun hu => cl332 hu p15
    let p17 := fun hu => cl277 p5 hu
    let p18 := of_not_ne (fun hu => cl62 p16 hu p17)
    let p19 := fun hu => cl291 hu p18
    let p20 := of_not_ne (fun hu => cl494 p12 p19 hu)
    let p21 := fun hu => cl238 p20 hu
    let p22 := fun hu => cl199 p12 hu
    let p23 := fun hu => cl569 hu
    let p24 := fun hu => cl549 hu
    let p25 := fun hu => cl546 hu
    let p26 := fun hu => cl41 hu p5
    let p27 := fun hu => cl441 hu p24 p25 p26 p17
    let p28 := fun hu => cl575 hu p27
    let p29 := of_not_ne (fun hu => cl26 hu p23 p28)
    let p30 := fun hu => cl245 p29 hu
    let p31 := fun hu => cl507 hu p3 p21 p22 p30
    let p32 := fun hu => cl508 hu p30 p28
    let p33 := of_not_ne (fun hu => cl18 hu p31 p32)
    let p34 := fun hu => cl318 p18 hu
    let p35 := of_not_ne (fun hu => cl66 hu p34 p21)
    cl221 p33 p35
  have cl581 : col 2 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl544 hu
    let p1 := of_not_ne (fun hu => cl578 a0 hu)
    let p2 := fun hu => cl211 hu p1
    let p3 := of_not_ne (fun hu => cl14 p0 hu p2)
    let p4 := fun hu => cl219 p3 hu
    let p5 := fun hu => cl486 hu
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl332 hu p6
    let p8 := fun hu => cl277 p1 hu
    let p9 := of_not_ne (fun hu => cl62 p7 hu p8)
    let p10 := fun hu => cl171 hu p9
    let p11 := fun hu => cl579 hu p10
    let p12 := fun hu => cl580 hu
    let p13 := of_not_ne (fun hu => cl114 p11 hu p12)
    let p14 := fun hu => cl431 hu
    let p15 := fun hu => cl206 hu p6
    let p16 := of_not_ne (fun hu => cl10 p15 a0 hu)
    let p17 := fun hu => cl205 p16 hu
    let p18 := of_not_ne (fun hu => cl162 p14 hu p17)
    cl390 p13 p18
  have cl585 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl201 hu a0
    cl581 p0
  have cl586 : col 40 = 1 → False := fun a0 =>
    let p0 := fun hu => cl204 hu a0
    cl581 p0
  have cl587 : col 41 = 1 → False := fun a0 =>
    let p0 := fun hu => cl207 hu a0
    cl581 p0
  have cl588 : col 40 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl586 hu
    cl162 p0 p1 a0
  have cl589 : col 41 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl587 hu
    let p1 := fun hu => cl486 hu
    cl166 a0 p0 p1
  have cl591 : col 37 = 2 → False := fun a0 =>
    let p0 := fun hu => cl415 a0 hu
    cl588 p0
  have cl592 : col 15 = 0 → False := fun a0 =>
    let p0 := fun hu => cl332 a0 hu
    cl589 p0
  have cl593 : col 37 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl571 hu
    let p1 := fun hu => cl591 hu
    cl150 a0 p0 p1
  have cl594 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl341 a0 hu
    cl593 p0
  have cl596 : col 15 = 1 → False := fun a0 =>
    let p0 := fun hu => cl594 hu
    let p1 := fun hu => cl171 hu a0
    let p2 := fun hu => cl579 hu p1
    let p3 := fun hu => cl580 hu
    let p4 := of_not_ne (fun hu => cl114 p2 hu p3)
    let p5 := fun hu => cl339 hu p4
    let p6 := fun hu => cl562 hu p4 a0
    cl70 p0 p5 p6
  have cl597 : col 15 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl592 hu
    let p1 := fun hu => cl596 hu
    cl62 p0 p1 a0
  have cl599 : col 7 = 2 → False := fun a0 =>
    let p0 := fun hu => cl259 a0 hu
    cl597 p0
  have cl608 : col 30 = 0 → False := fun a0 =>
    let p0 := fun hu => cl551 hu a0
    cl597 p0
  have cl609 : col 7 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl599 hu
    cl30 a0 p0 p1
  have cl614 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl260 hu a0
    cl609 p0
  have cl618 : col 27 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl614 hu
    let p1 := fun hu => cl550 hu
    cl110 p0 a0 p1
  have cl621 : col 36 = 1 → False := fun a0 =>
    let p0 := fun hu => cl381 hu a0
    cl618 p0
  have cl627 : col 36 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl547 hu
    let p1 := fun hu => cl621 hu
    cl146 p0 p1 a0
  have cl633 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl307 a0 hu
    cl627 p0
  have cl634 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl400 a0 hu
    cl627 p0
  have cl636 : col 13 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl585 hu
    let p1 := fun hu => cl633 hu
    cl54 a0 p0 p1
  have cl637 : col 28 = 1 → False := fun a0 =>
    let p0 := fun hu => cl608 hu
    let p1 := fun hu => cl387 a0 hu
    let p2 := fun hu => cl634 hu
    cl122 p0 p1 p2
  have cl639 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl302 hu a0
    cl636 p0
  have cl640 : False := 
    let p0 := fun hu => cl639 hu
    let p1 := fun hu => cl637 hu
    let p2 := fun hu => cl580 hu
    cl114 p0 p1 p2
  exact cl640
