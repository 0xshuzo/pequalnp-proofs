import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27466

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

end PEqualNP.Outside.L_lib_27466

open PEqualNP.Outside.L_lib_27466 in
theorem PEqualNP.Outside.L_lib_27466 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 5), (0, 10), (0, 33), (0, 34), (1, 6), (1, 17), (1, 23), (2, 11), (2, 25), (2, 27), (2, 32), (3, 8), (3, 9), (3, 24), (3, 37), (4, 11), (4, 15), (4, 28), (5, 8), (5, 12), (5, 21), (5, 36), (6, 16), (6, 22), (6, 29), (6, 35), (6, 37), (7, 10), (7, 23), (8, 10), (8, 14), (8, 33), (9, 18), (9, 26), (9, 33), (10, 11), (10, 21), (10, 25), (10, 31), (11, 22), (12, 17), (12, 27), (12, 32), (13, 19), (13, 21), (13, 29), (13, 36), (14, 24), (14, 25), (14, 31), (14, 36), (15, 16), (15, 19), (15, 26), (15, 33), (15, 34), (16, 17), (16, 32), (17, 24), (17, 31), (17, 35), (17, 37), (18, 20), (18, 30), (18, 35), (18, 37), (19, 20), (19, 28), (20, 21), (20, 25), (20, 26), (20, 36), (21, 23), (22, 28), (22, 32), (23, 24), (23, 25), (23, 29), (23, 31), (23, 36), (25, 30), (26, 30), (27, 30), (27, 35), (28, 29), (28, 33), (28, 34)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 23) (col0 25) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 5), (0, 10), (0, 33), (0, 34), (1, 6), (1, 17), (1, 23), (2, 11), (2, 25), (2, 27), (2, 32), (3, 8), (3, 9), (3, 24), (3, 37), (4, 11), (4, 15), (4, 28), (5, 8), (5, 12), (5, 21), (5, 36), (6, 16), (6, 22), (6, 29), (6, 35), (6, 37), (7, 10), (7, 23), (8, 10), (8, 14), (8, 33), (9, 18), (9, 26), (9, 33), (10, 11), (10, 21), (10, 25), (10, 31), (11, 22), (12, 17), (12, 27), (12, 32), (13, 19), (13, 21), (13, 29), (13, 36), (14, 24), (14, 25), (14, 31), (14, 36), (15, 16), (15, 19), (15, 26), (15, 33), (15, 34), (16, 17), (16, 32), (17, 24), (17, 31), (17, 35), (17, 37), (18, 20), (18, 30), (18, 35), (18, 37), (19, 20), (19, 28), (20, 21), (20, 25), (20, 26), (20, 36), (21, 23), (22, 28), (22, 32), (23, 24), (23, 25), (23, 29), (23, 31), (23, 36), (25, 30), (26, 30), (27, 30), (27, 35), (28, 29), (28, 33), (28, 34)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 23) (col0 25) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 23 = 0 := perm_left (col0 23) (col0 25)
  have cv0 : col 25 = 1 := perm_right (col0 23) (col0 25) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e78, h⟩ := peel h
  have ⟨e79, h⟩ := peel h
  have ⟨e80, h⟩ := peel h
  have ⟨e81, h⟩ := peel h
  have ⟨e82, h⟩ := peel h
  have ⟨e83, h⟩ := peel h
  have ⟨e84, h⟩ := peel h
  have ⟨e85, h⟩ := peel h
  have ⟨e86, h⟩ := peel h
  have e87 := (peel h).1
  have cl0 : col 23 ≠ 0 → False := fun h => h cu0
  have cl1 : col 25 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl39 : col 9 = 0 → col 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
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
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl117 : col 28 = 1 → col 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl136 : col 33 = 0 → col 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 0 = 0 → col 4 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl155 : col 0 = 1 → col 4 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl156 : col 0 = 2 → col 4 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl157 : col 0 = 0 → col 5 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl158 : col 0 = 1 → col 5 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl159 : col 0 = 2 → col 5 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl160 : col 0 = 0 → col 10 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl162 : col 0 = 2 → col 10 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl163 : col 0 = 0 → col 33 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl164 : col 0 = 1 → col 33 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl165 : col 0 = 2 → col 33 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl167 : col 0 = 1 → col 34 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl168 : col 0 = 2 → col 34 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl170 : col 1 = 1 → col 6 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl171 : col 1 = 2 → col 6 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl173 : col 1 = 1 → col 17 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl174 : col 1 = 2 → col 17 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl175 : col 1 = 0 → col 23 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl178 : col 2 = 0 → col 11 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl180 : col 2 = 2 → col 11 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl182 : col 2 = 1 → col 25 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl184 : col 2 = 0 → col 27 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl186 : col 2 = 2 → col 27 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl187 : col 2 = 0 → col 32 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl189 : col 2 = 2 → col 32 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl190 : col 3 = 0 → col 8 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl191 : col 3 = 1 → col 8 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl192 : col 3 = 2 → col 8 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl193 : col 3 = 0 → col 9 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl194 : col 3 = 1 → col 9 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl195 : col 3 = 2 → col 9 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl197 : col 3 = 1 → col 24 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl198 : col 3 = 2 → col 24 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl199 : col 3 = 0 → col 37 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl200 : col 3 = 1 → col 37 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl201 : col 3 = 2 → col 37 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl202 : col 4 = 0 → col 11 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl203 : col 4 = 1 → col 11 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl204 : col 4 = 2 → col 11 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl205 : col 4 = 0 → col 15 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl206 : col 4 = 1 → col 15 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl207 : col 4 = 2 → col 15 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl208 : col 4 = 0 → col 28 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl210 : col 4 = 2 → col 28 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl212 : col 5 = 1 → col 8 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl213 : col 5 = 2 → col 8 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl214 : col 5 = 0 → col 12 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl216 : col 5 = 2 → col 12 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl218 : col 5 = 1 → col 21 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl221 : col 5 = 1 → col 36 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl222 : col 5 = 2 → col 36 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl223 : col 6 = 0 → col 16 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl225 : col 6 = 2 → col 16 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl226 : col 6 = 0 → col 22 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl227 : col 6 = 1 → col 22 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl228 : col 6 = 2 → col 22 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl230 : col 6 = 1 → col 29 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl231 : col 6 = 2 → col 29 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl232 : col 6 = 0 → col 35 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl234 : col 6 = 2 → col 35 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl235 : col 6 = 0 → col 37 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl236 : col 6 = 1 → col 37 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl237 : col 6 = 2 → col 37 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl244 : col 8 = 0 → col 10 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl246 : col 8 = 2 → col 10 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl247 : col 8 = 0 → col 14 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl251 : col 8 = 1 → col 33 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl252 : col 8 = 2 → col 33 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl253 : col 9 = 0 → col 18 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl254 : col 9 = 1 → col 18 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl255 : col 9 = 2 → col 18 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl257 : col 9 = 1 → col 26 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl258 : col 9 = 2 → col 26 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl259 : col 9 = 0 → col 33 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl260 : col 9 = 1 → col 33 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl261 : col 9 = 2 → col 33 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl262 : col 10 = 0 → col 11 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl264 : col 10 = 2 → col 11 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl267 : col 10 = 2 → col 21 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl269 : col 10 = 1 → col 25 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl273 : col 10 = 2 → col 31 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl274 : col 11 = 0 → col 22 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl275 : col 11 = 1 → col 22 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl276 : col 11 = 2 → col 22 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl277 : col 12 = 0 → col 17 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl278 : col 12 = 1 → col 17 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl279 : col 12 = 2 → col 17 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl280 : col 12 = 0 → col 27 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl281 : col 12 = 1 → col 27 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl282 : col 12 = 2 → col 27 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl283 : col 12 = 0 → col 32 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl284 : col 12 = 1 → col 32 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl285 : col 12 = 2 → col 32 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl286 : col 13 = 0 → col 19 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl290 : col 13 = 1 → col 21 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl294 : col 13 = 2 → col 29 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl296 : col 13 = 1 → col 36 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl300 : col 14 = 2 → col 24 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl302 : col 14 = 1 → col 25 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl309 : col 14 = 2 → col 36 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl310 : col 15 = 0 → col 16 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl311 : col 15 = 1 → col 16 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl312 : col 15 = 2 → col 16 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl313 : col 15 = 0 → col 19 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl314 : col 15 = 1 → col 19 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl315 : col 15 = 2 → col 19 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl316 : col 15 = 0 → col 26 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl317 : col 15 = 1 → col 26 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl318 : col 15 = 2 → col 26 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl319 : col 15 = 0 → col 33 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl320 : col 15 = 1 → col 33 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl321 : col 15 = 2 → col 33 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl324 : col 15 = 2 → col 34 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl325 : col 16 = 0 → col 17 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl326 : col 16 = 1 → col 17 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl327 : col 16 = 2 → col 17 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl328 : col 16 = 0 → col 32 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl329 : col 16 = 1 → col 32 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl330 : col 16 = 2 → col 32 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl332 : col 17 = 1 → col 24 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl333 : col 17 = 2 → col 24 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl335 : col 17 = 1 → col 31 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl337 : col 17 = 0 → col 35 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl339 : col 17 = 2 → col 35 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl340 : col 17 = 0 → col 37 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl341 : col 17 = 1 → col 37 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl342 : col 17 = 2 → col 37 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl343 : col 18 = 0 → col 20 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl345 : col 18 = 2 → col 20 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl346 : col 18 = 0 → col 30 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl348 : col 18 = 2 → col 30 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl349 : col 18 = 0 → col 35 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl350 : col 18 = 1 → col 35 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl351 : col 18 = 2 → col 35 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl352 : col 18 = 0 → col 37 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl353 : col 18 = 1 → col 37 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl354 : col 18 = 2 → col 37 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl355 : col 19 = 0 → col 20 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl357 : col 19 = 2 → col 20 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl358 : col 19 = 0 → col 28 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl359 : col 19 = 1 → col 28 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl360 : col 19 = 2 → col 28 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl363 : col 20 = 2 → col 21 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl365 : col 20 = 1 → col 25 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl367 : col 20 = 0 → col 26 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl369 : col 20 = 2 → col 26 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl372 : col 20 = 2 → col 36 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl373 : col 21 = 0 → col 23 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl376 : col 22 = 0 → col 28 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl378 : col 22 = 2 → col 28 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl379 : col 22 = 0 → col 32 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl380 : col 22 = 1 → col 32 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl381 : col 22 = 2 → col 32 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl382 : col 23 = 0 → col 24 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl388 : col 23 = 0 → col 29 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl391 : col 23 = 0 → col 31 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl394 : col 23 = 0 → col 36 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl398 : col 25 = 1 → col 30 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl400 : col 26 = 0 → col 30 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl402 : col 26 = 2 → col 30 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl403 : col 27 = 0 → col 30 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl405 : col 27 = 2 → col 30 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl406 : col 27 = 0 → col 35 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl407 : col 27 = 1 → col 35 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl408 : col 27 = 2 → col 35 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl410 : col 28 = 1 → col 29 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl411 : col 28 = 2 → col 29 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl412 : col 28 = 0 → col 33 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl413 : col 28 = 1 → col 33 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl414 : col 28 = 2 → col 33 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl415 : col 28 = 0 → col 34 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have cl422 : col 1 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl175 a0 p0
  have cl423 : col 2 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl182 a0 p0
  have cl425 : col 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl269 a0 p0
  have cl426 : col 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl302 a0 p0
  have cl427 : col 20 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl365 a0 p0
  have cl428 : col 21 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl373 a0 p0
  have cl429 : col 24 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl382 p0 a0
  have cl430 : col 29 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl388 p0 a0
  have cl431 : col 31 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl391 p0 a0
  have cl432 : col 36 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl394 p0 a0
  have cl433 : col 30 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl398 p0 a0
  have cl434 : col 33 = 2 → col 9 ≠ 1 → col 8 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl261 hu a0
    let p1 := of_not_ne (fun hu => cl38 hu a1 p0)
    let p2 := fun hu => cl193 hu p1
    let p3 := fun hu => cl252 hu a0
    let p4 := of_not_ne (fun hu => cl34 a2 hu p3)
    let p5 := fun hu => cl191 hu p4
    cl14 p2 p5 a3
  have cl435 : col 9 = 0 → col 0 ≠ 2 → col 33 ≠ 2 → col 8 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl259 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a2)
    let p2 := fun hu => cl164 hu p1
    let p3 := of_not_ne (fun hu => cl2 hu p2 a1)
    let p4 := fun hu => cl160 p3 hu
    let p5 := fun hu => cl425 hu
    let p6 := fun hu => cl193 hu a0
    let p7 := of_not_ne (fun hu => cl14 p6 hu a4)
    let p8 := fun hu => cl191 p7 hu
    let p9 := of_not_ne (fun hu => cl34 a3 p8 hu)
    let p10 := fun hu => cl246 p9 hu
    cl42 p4 p5 p10
  have cl436 : col 34 = 2 → col 9 ≠ 1 → col 26 ≠ 0 → col 8 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl168 hu a0
    let p1 := fun hu => cl434 hu a1 a3 a4
    let p2 := fun hu => cl435 hu p0 p1 a3 a4
    let p3 := of_not_ne (fun hu => cl38 p2 a1 hu)
    let p4 := fun hu => cl258 p3 hu
    let p5 := of_not_ne (fun hu => cl106 a2 hu p4)
    let p6 := fun hu => cl317 hu p5
    let p7 := fun hu => cl324 hu a0
    let p8 := of_not_ne (fun hu => cl62 hu p6 p7)
    let p9 := fun hu => cl319 p8 hu
    let p10 := of_not_ne (fun hu => cl134 p9 hu p1)
    let p11 := fun hu => cl164 hu p10
    let p12 := of_not_ne (fun hu => cl2 hu p11 p0)
    let p13 := fun hu => cl160 p12 hu
    let p14 := fun hu => cl425 hu
    let p15 := fun hu => cl251 hu p10
    let p16 := of_not_ne (fun hu => cl34 a3 p15 hu)
    let p17 := fun hu => cl246 p16 hu
    cl42 p13 p14 p17
  have cl437 : col 32 = 2 → col 12 ≠ 1 → col 16 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl285 hu a0
    let p1 := of_not_ne (fun hu => cl50 hu a1 p0)
    let p2 := fun hu => cl277 p1 hu
    let p3 := fun hu => cl330 hu a0
    let p4 := of_not_ne (fun hu => cl66 a2 hu p3)
    let p5 := fun hu => cl326 p4 hu
    cl70 p2 p5 a3
  have cl438 : col 22 = 0 → col 28 ≠ 1 → col 6 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl226 hu a0
    let p2 := of_not_ne (fun hu => cl26 p1 hu a2)
    let p3 := fun hu => cl230 p2 hu
    let p4 := fun hu => cl376 a0 hu
    let p5 := of_not_ne (fun hu => cl114 p4 a1 hu)
    let p6 := fun hu => cl411 p5 hu
    cl118 p0 p3 p6
  have cl439 : col 22 = 1 → col 16 ≠ 0 → col 11 ≠ 0 → col 27 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl275 hu a0
    let p2 := of_not_ne (fun hu => cl46 a2 p1 hu)
    let p3 := fun hu => cl180 hu p2
    let p4 := of_not_ne (fun hu => cl10 hu p0 p3)
    let p5 := fun hu => cl187 p4 hu
    let p6 := fun hu => cl380 a0 hu
    let p7 := of_not_ne (fun hu => cl130 p5 p6 hu)
    let p8 := fun hu => cl184 p4 hu
    let p9 := of_not_ne (fun hu => cl110 p8 hu a3)
    let p10 := fun hu => cl281 hu p9
    cl437 p7 p10 a1 a4
  have cl440 : col 22 = 2 → col 4 ≠ 2 → col 28 ≠ 1 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl378 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu a2 p0)
    let p2 := fun hu => cl208 hu p1
    let p3 := fun hu => cl276 hu a0
    let p4 := of_not_ne (fun hu => cl46 a3 hu p3)
    let p5 := fun hu => cl203 hu p4
    cl18 p2 p5 a1
  have cl441 : col 22 = 1 → col 11 ≠ 0 → col 27 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl227 hu a0
    let p1 := fun hu => cl237 hu a3
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl342 hu a3
    let p4 := of_not_ne (fun hu => cl439 a0 hu a1 a2 p3)
    cl223 p2 p4
  have cl442 : col 28 = 1 → col 15 ≠ 1 → col 33 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl413 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu p0 a2)
    let p2 := fun hu => cl319 hu p1
    let p3 := fun hu => cl359 hu a0
    let p4 := of_not_ne (fun hu => cl78 a3 p3 hu)
    let p5 := fun hu => cl315 hu p4
    cl62 p2 a1 p5
  have cl443 : col 10 = 0 → col 28 ≠ 1 → col 27 ≠ 2 → col 34 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl160 hu a0
    let p1 := fun hu => cl237 hu a4
    let p2 := fun hu => cl438 hu a1 p1
    let p3 := fun hu => cl262 a0 hu
    let p4 := fun hu => cl441 hu p3 a2 a4
    let p5 := of_not_ne (fun hu => cl90 p2 p4 hu)
    let p6 := of_not_ne (fun hu => cl440 p5 hu a1 p3)
    let p7 := fun hu => cl156 hu p6
    let p8 := of_not_ne (fun hu => cl2 p0 hu p7)
    let p9 := fun hu => cl378 p5 hu
    let p10 := of_not_ne (fun hu => cl114 hu a1 p9)
    let p11 := fun hu => cl415 p10 hu
    let p12 := of_not_ne (fun hu => cl138 p11 hu a3)
    cl167 p8 p12
  have cl444 : col 15 ≠ 1 → col 27 ≠ 2 → col 36 = 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl372 hu a2
    let p2 := of_not_ne (fun hu => cl82 hu p0 p1)
    let p3 := fun hu => cl343 hu p2
    let p4 := fun hu => cl354 hu a3
    let p5 := of_not_ne (fun hu => cl74 p3 hu p4)
    let p6 := fun hu => cl254 hu p5
    let p7 := fun hu => cl426 hu
    let p8 := fun hu => cl309 hu a2
    let p9 := of_not_ne (fun hu => cl58 hu p7 p8)
    let p10 := fun hu => cl247 hu p9
    let p11 := fun hu => cl201 hu a3
    let p12 := fun hu => cl434 hu p6 p10 p11
    let p13 := fun hu => cl355 hu p2
    let p14 := fun hu => cl442 hu a0 p12 p13
    let p15 := fun hu => cl237 hu a3
    let p16 := fun hu => cl438 hu p14 p15
    let p17 := fun hu => cl367 p2 hu
    let p18 := fun hu => cl436 hu p6 p17 p10 p11
    let p19 := fun hu => cl443 hu p14 a1 p18 a3
    let p20 := fun hu => cl425 hu
    let p21 := of_not_ne (fun hu => cl42 p19 p20 hu)
    let p22 := fun hu => cl246 hu p21
    let p23 := of_not_ne (fun hu => cl34 p10 hu p22)
    let p24 := fun hu => cl251 p23 hu
    let p25 := of_not_ne (fun hu => cl134 hu p24 p12)
    let p26 := fun hu => cl412 hu p25
    let p27 := of_not_ne (fun hu => cl114 p26 p14 hu)
    let p28 := fun hu => cl378 hu p27
    let p29 := of_not_ne (fun hu => cl90 p16 hu p28)
    let p30 := fun hu => cl431 hu
    let p31 := fun hu => cl273 p21 hu
    let p32 := of_not_ne (fun hu => cl126 p30 hu p31)
    let p33 := fun hu => cl335 hu p32
    let p34 := fun hu => cl342 hu a3
    let p35 := of_not_ne (fun hu => cl70 hu p33 p34)
    let p36 := fun hu => cl325 hu p35
    let p37 := fun hu => cl212 hu p23
    let p38 := fun hu => cl222 hu a2
    let p39 := of_not_ne (fun hu => cl22 hu p37 p38)
    let p40 := fun hu => cl157 hu p39
    let p41 := fun hu => cl162 hu p21
    let p42 := of_not_ne (fun hu => cl2 p40 hu p41)
    let p43 := fun hu => cl155 p42 hu
    let p44 := fun hu => cl319 hu p25
    let p45 := of_not_ne (fun hu => cl62 p44 a0 hu)
    let p46 := fun hu => cl207 hu p45
    let p47 := of_not_ne (fun hu => cl18 hu p43 p46)
    let p48 := fun hu => cl202 p47 hu
    cl439 p29 p36 p48 a1 p34
  have cl445 : col 15 = 1 → col 33 ≠ 2 → col 9 ≠ 1 → col 26 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl320 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu p0 a1)
    let p2 := fun hu => cl259 hu p1
    let p3 := fun hu => cl317 a0 hu
    let p4 := of_not_ne (fun hu => cl106 a3 p3 hu)
    let p5 := fun hu => cl258 hu p4
    cl38 p2 a2 p5
  have cl446 : col 36 = 2 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl431 hu
    let p2 := fun hu => cl427 hu
    let p3 := fun hu => cl372 hu a0
    let p4 := of_not_ne (fun hu => cl82 hu p2 p3)
    let p5 := fun hu => cl343 hu p4
    let p6 := fun hu => cl354 hu a1
    let p7 := of_not_ne (fun hu => cl74 p5 hu p6)
    let p8 := fun hu => cl350 p7 hu
    let p9 := fun hu => cl254 hu p7
    let p10 := fun hu => cl426 hu
    let p11 := fun hu => cl309 hu a0
    let p12 := of_not_ne (fun hu => cl58 hu p10 p11)
    let p13 := fun hu => cl247 hu p12
    let p14 := fun hu => cl201 hu a1
    let p15 := fun hu => cl434 hu p9 p13 p14
    let p16 := fun hu => cl367 p4 hu
    let p17 := fun hu => cl445 hu p15 p9 p16
    let p18 := of_not_ne (fun hu => cl444 p17 hu a0 a1)
    let p19 := fun hu => cl408 p18 hu
    let p20 := of_not_ne (fun hu => cl142 hu p8 p19)
    let p21 := fun hu => cl337 hu p20
    let p22 := fun hu => cl342 hu a1
    let p23 := of_not_ne (fun hu => cl70 p21 hu p22)
    let p24 := fun hu => cl335 p23 hu
    let p25 := of_not_ne (fun hu => cl126 p1 p24 hu)
    let p26 := fun hu => cl273 hu p25
    let p27 := of_not_ne (fun hu => cl42 hu p0 p26)
    let p28 := fun hu => cl160 hu p27
    let p29 := fun hu => cl278 hu p23
    let p30 := fun hu => cl282 hu p18
    let p31 := of_not_ne (fun hu => cl50 hu p29 p30)
    let p32 := fun hu => cl214 hu p31
    let p33 := fun hu => cl222 hu a0
    let p34 := of_not_ne (fun hu => cl22 p32 hu p33)
    let p35 := fun hu => cl158 hu p34
    let p36 := fun hu => cl355 hu p4
    let p37 := fun hu => cl442 hu p17 p15 p36
    let p38 := fun hu => cl237 hu a1
    let p39 := fun hu => cl438 hu p37 p38
    let p40 := fun hu => cl232 hu p20
    let p41 := of_not_ne (fun hu => cl26 p40 hu p38)
    let p42 := fun hu => cl227 p41 hu
    let p43 := of_not_ne (fun hu => cl90 p39 p42 hu)
    let p44 := fun hu => cl423 hu
    let p45 := fun hu => cl186 hu p18
    let p46 := of_not_ne (fun hu => cl10 hu p44 p45)
    let p47 := fun hu => cl178 p46 hu
    let p48 := of_not_ne (fun hu => cl440 p43 hu p37 p47)
    let p49 := fun hu => cl156 hu p48
    cl2 p28 p35 p49
  have cl447 : col 27 = 2 → col 15 ≠ 1 → col 8 ≠ 0 → col 33 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl446 hu a4
    let p2 := of_not_ne (fun hu => cl146 p0 hu p1)
    let p3 := fun hu => cl296 hu p2
    let p4 := fun hu => cl430 hu
    let p5 := fun hu => cl433 hu
    let p6 := fun hu => cl405 a0 hu
    let p7 := of_not_ne (fun hu => cl122 hu p5 p6)
    let p8 := fun hu => cl346 hu p7
    let p9 := fun hu => cl354 hu a4
    let p10 := of_not_ne (fun hu => cl74 p8 hu p9)
    let p11 := fun hu => cl350 p10 hu
    let p12 := fun hu => cl408 a0 hu
    let p13 := of_not_ne (fun hu => cl142 hu p11 p12)
    let p14 := fun hu => cl232 hu p13
    let p15 := fun hu => cl237 hu a4
    let p16 := of_not_ne (fun hu => cl26 p14 hu p15)
    let p17 := fun hu => cl230 p16 hu
    let p18 := of_not_ne (fun hu => cl118 p4 p17 hu)
    let p19 := fun hu => cl294 hu p18
    let p20 := of_not_ne (fun hu => cl54 hu p3 p19)
    let p21 := fun hu => cl286 p20 hu
    let p22 := fun hu => cl442 hu a1 a3 p21
    let p23 := fun hu => cl411 hu p18
    let p24 := of_not_ne (fun hu => cl114 hu p22 p23)
    let p25 := fun hu => cl412 p24 hu
    let p26 := fun hu => cl425 hu
    let p27 := fun hu => cl431 hu
    let p28 := fun hu => cl337 hu p13
    let p29 := fun hu => cl342 hu a4
    let p30 := of_not_ne (fun hu => cl70 p28 hu p29)
    let p31 := fun hu => cl335 p30 hu
    let p32 := of_not_ne (fun hu => cl126 p27 p31 hu)
    let p33 := fun hu => cl273 hu p32
    let p34 := of_not_ne (fun hu => cl42 hu p26 p33)
    let p35 := fun hu => cl160 hu p34
    let p36 := fun hu => cl278 hu p30
    let p37 := fun hu => cl282 hu a0
    let p38 := of_not_ne (fun hu => cl50 hu p36 p37)
    let p39 := fun hu => cl214 hu p38
    let p40 := fun hu => cl221 hu p2
    let p41 := of_not_ne (fun hu => cl22 p39 p40 hu)
    let p42 := fun hu => cl159 hu p41
    let p43 := of_not_ne (fun hu => cl2 p35 hu p42)
    let p44 := fun hu => cl164 p43 hu
    cl134 p25 p44 a3
  have cl449 : col 34 = 2 → col 9 ≠ 1 → col 15 ≠ 1 → col 8 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl324 hu a0
    let p1 := of_not_ne (fun hu => cl62 hu a2 p0)
    let p2 := of_not_ne (fun hu => cl436 a0 a1 hu a3 a4)
    cl316 p1 p2
  have cl450 : col 28 ≠ 1 → col 34 ≠ 2 → col 15 ≠ 1 → col 8 ≠ 0 → col 33 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl237 hu a5
    let p1 := fun hu => cl438 hu a0 p0
    let p2 := fun hu => cl447 hu a2 a3 a4 a5
    let p3 := fun hu => cl443 hu a0 p2 a1 a5
    let p4 := fun hu => cl425 hu
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl246 hu p5
    let p7 := of_not_ne (fun hu => cl34 a3 hu p6)
    let p8 := fun hu => cl251 p7 hu
    let p9 := of_not_ne (fun hu => cl134 hu p8 a4)
    let p10 := fun hu => cl412 hu p9
    let p11 := of_not_ne (fun hu => cl114 p10 a0 hu)
    let p12 := fun hu => cl378 hu p11
    let p13 := of_not_ne (fun hu => cl90 p1 hu p12)
    let p14 := fun hu => cl431 hu
    let p15 := fun hu => cl273 p5 hu
    let p16 := of_not_ne (fun hu => cl126 p14 hu p15)
    let p17 := fun hu => cl335 hu p16
    let p18 := fun hu => cl342 hu a5
    let p19 := of_not_ne (fun hu => cl70 hu p17 p18)
    let p20 := fun hu => cl325 hu p19
    let p21 := fun hu => cl163 hu p9
    let p22 := fun hu => cl162 hu p5
    let p23 := of_not_ne (fun hu => cl2 p21 hu p22)
    let p24 := fun hu => cl155 p23 hu
    let p25 := fun hu => cl319 hu p9
    let p26 := of_not_ne (fun hu => cl62 p25 a2 hu)
    let p27 := fun hu => cl207 hu p26
    let p28 := of_not_ne (fun hu => cl18 hu p24 p27)
    let p29 := fun hu => cl202 p28 hu
    cl439 p13 p20 p29 p2 p18
  have cl451 : col 28 = 1 → col 15 ≠ 1 → col 33 ≠ 2 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl442 a0 a1 a2 hu)
    let p1 := fun hu => cl286 hu p0
    let p2 := fun hu => cl430 hu
    let p3 := fun hu => cl410 a0 hu
    let p4 := of_not_ne (fun hu => cl118 p2 p3 hu)
    let p5 := fun hu => cl294 hu p4
    cl54 p1 a3 p5
  have cl452 : col 15 ≠ 1 → col 8 ≠ 0 → col 33 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl446 hu a3
    let p2 := of_not_ne (fun hu => cl146 p0 hu p1)
    let p3 := fun hu => cl296 hu p2
    let p4 := fun hu => cl451 hu a0 a2 p3
    let p5 := of_not_ne (fun hu => cl450 p4 hu a0 a1 a2 a3)
    let p6 := fun hu => cl324 hu p5
    let p7 := of_not_ne (fun hu => cl62 hu a0 p6)
    let p8 := fun hu => cl319 p7 hu
    let p9 := fun hu => cl201 hu a3
    let p10 := of_not_ne (fun hu => cl449 p5 hu a0 a1 p9)
    let p11 := fun hu => cl260 p10 hu
    cl134 p8 p11 a2
  have cl453 : col 28 ≠ 1 → col 28 ≠ 0 → col 26 ≠ 1 → col 19 ≠ 1 → col 4 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl114 a1 a0 hu)
    let p1 := fun hu => cl360 hu p0
    let p2 := of_not_ne (fun hu => cl78 hu a3 p1)
    let p3 := fun hu => cl355 p2 hu
    let p4 := fun hu => cl427 hu
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    let p6 := fun hu => cl369 p5 hu
    let p7 := of_not_ne (fun hu => cl106 hu a2 p6)
    let p8 := fun hu => cl433 hu
    let p9 := fun hu => cl237 hu a5
    let p10 := fun hu => cl438 hu a0 p9
    let p11 := fun hu => cl378 hu p0
    let p12 := of_not_ne (fun hu => cl90 p10 hu p11)
    let p13 := fun hu => cl210 hu p0
    let p14 := of_not_ne (fun hu => cl18 hu a4 p13)
    let p15 := fun hu => cl202 p14 hu
    let p16 := of_not_ne (fun hu => cl441 p12 p15 hu a5)
    let p17 := fun hu => cl405 p16 hu
    let p18 := of_not_ne (fun hu => cl122 hu p8 p17)
    cl400 p7 p18
  have cl454 : col 15 = 1 → col 33 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl432 hu
    let p2 := fun hu => cl446 hu a2
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl296 hu p3
    let p5 := fun hu => cl430 hu
    let p6 := fun hu => cl320 a0 hu
    let p7 := of_not_ne (fun hu => cl134 hu p6 a1)
    let p8 := fun hu => cl412 hu p7
    let p9 := fun hu => cl317 a0 hu
    let p10 := fun hu => cl314 a0 hu
    let p11 := fun hu => cl206 hu a0
    let p12 := of_not_ne (fun hu => cl453 hu p8 p9 p10 p11 a2)
    let p13 := fun hu => cl410 p12 hu
    let p14 := of_not_ne (fun hu => cl118 p5 p13 hu)
    let p15 := fun hu => cl294 hu p14
    let p16 := of_not_ne (fun hu => cl54 hu p4 p15)
    let p17 := fun hu => cl286 p16 hu
    let p18 := of_not_ne (fun hu => cl78 p17 p10 hu)
    let p19 := fun hu => cl357 p18 hu
    let p20 := of_not_ne (fun hu => cl82 hu p0 p19)
    let p21 := fun hu => cl367 p20 hu
    let p22 := of_not_ne (fun hu => cl445 a0 a1 hu p21)
    let p23 := fun hu => cl343 hu p20
    let p24 := fun hu => cl354 hu a2
    let p25 := of_not_ne (fun hu => cl74 p23 hu p24)
    cl254 p22 p25
  have cl455 : col 8 = 0 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl429 hu
    let p1 := fun hu => cl190 hu a0
    let p2 := of_not_ne (fun hu => cl14 p1 hu a1)
    let p3 := fun hu => cl197 p2 hu
    let p4 := fun hu => cl247 a0 hu
    let p5 := fun hu => cl426 hu
    let p6 := of_not_ne (fun hu => cl58 p4 p5 hu)
    let p7 := fun hu => cl300 p6 hu
    cl98 p0 p3 p7
  have cl456 : col 15 ≠ 1 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl201 hu a1
    let p1 := fun hu => cl455 hu p0
    let p2 := of_not_ne (fun hu => cl452 a0 p1 hu a1)
    let p3 := of_not_ne (fun hu => cl434 p2 hu p1 p0)
    let p4 := fun hu => cl254 p3 hu
    let p5 := fun hu => cl354 hu a1
    let p6 := of_not_ne (fun hu => cl74 hu p4 p5)
    let p7 := fun hu => cl343 p6 hu
    let p8 := fun hu => cl427 hu
    let p9 := fun hu => cl321 hu p2
    let p10 := of_not_ne (fun hu => cl62 hu a0 p9)
    let p11 := fun hu => cl316 p10 hu
    let p12 := fun hu => cl257 p3 hu
    let p13 := of_not_ne (fun hu => cl106 p11 p12 hu)
    let p14 := fun hu => cl369 hu p13
    cl82 p7 p8 p14
  have cl457 : col 37 = 2 → False := fun a0 =>
    let p0 := fun hu => cl430 hu
    let p1 := of_not_ne (fun hu => cl456 hu a0)
    let p2 := fun hu => cl314 p1 hu
    let p3 := of_not_ne (fun hu => cl454 p1 hu a0)
    let p4 := fun hu => cl201 hu a0
    let p5 := fun hu => cl455 hu p4
    let p6 := of_not_ne (fun hu => cl434 p3 hu p5 p4)
    let p7 := fun hu => cl254 p6 hu
    let p8 := fun hu => cl354 hu a0
    let p9 := of_not_ne (fun hu => cl74 hu p7 p8)
    let p10 := fun hu => cl343 p9 hu
    let p11 := fun hu => cl427 hu
    let p12 := of_not_ne (fun hu => cl82 p10 p11 hu)
    let p13 := fun hu => cl357 hu p12
    let p14 := of_not_ne (fun hu => cl78 hu p2 p13)
    let p15 := fun hu => cl358 p14 hu
    let p16 := fun hu => cl317 p1 hu
    let p17 := fun hu => cl206 hu p1
    let p18 := of_not_ne (fun hu => cl453 hu p15 p16 p2 p17 a0)
    let p19 := fun hu => cl410 p18 hu
    let p20 := fun hu => cl286 hu p14
    let p21 := fun hu => cl432 hu
    let p22 := fun hu => cl446 hu a0
    let p23 := of_not_ne (fun hu => cl146 p21 hu p22)
    let p24 := fun hu => cl296 hu p23
    let p25 := of_not_ne (fun hu => cl54 p20 p24 hu)
    let p26 := fun hu => cl294 p25 hu
    cl118 p0 p19 p26
  have cl458 : col 20 = 2 → col 28 ≠ 2 → col 19 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl357 hu a0
    let p2 := of_not_ne (fun hu => cl78 hu a2 p1)
    let p3 := fun hu => cl358 p2 hu
    let p4 := of_not_ne (fun hu => cl114 p3 hu a1)
    let p5 := fun hu => cl410 p4 hu
    let p6 := fun hu => cl286 hu p2
    let p7 := fun hu => cl428 hu
    let p8 := fun hu => cl363 a0 hu
    let p9 := of_not_ne (fun hu => cl86 p7 hu p8)
    let p10 := fun hu => cl290 hu p9
    let p11 := of_not_ne (fun hu => cl54 p6 p10 hu)
    let p12 := fun hu => cl294 p11 hu
    cl118 p0 p5 p12
  have cl459 : col 6 = 0 → col 27 ≠ 0 → col 35 ≠ 2 → col 17 ≠ 1 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl232 a0 hu
    let p2 := of_not_ne (fun hu => cl142 p1 hu a2)
    let p3 := fun hu => cl407 hu p2
    let p4 := of_not_ne (fun hu => cl110 a1 p3 hu)
    let p5 := fun hu => cl186 hu p4
    let p6 := of_not_ne (fun hu => cl10 hu p0 p5)
    let p7 := fun hu => cl187 p6 hu
    let p8 := fun hu => cl223 a0 hu
    let p9 := of_not_ne (fun hu => cl66 p8 a4 hu)
    let p10 := fun hu => cl327 p9 hu
    let p11 := of_not_ne (fun hu => cl70 hu a3 p10)
    let p12 := fun hu => cl277 hu p11
    let p13 := fun hu => cl282 hu p4
    let p14 := of_not_ne (fun hu => cl50 p12 hu p13)
    let p15 := fun hu => cl284 p14 hu
    let p16 := fun hu => cl330 p9 hu
    cl130 p7 p15 p16
  have cl460 : col 6 = 2 → col 28 ≠ 2 → col 15 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl231 a0 hu
    let p2 := of_not_ne (fun hu => cl118 p0 hu p1)
    let p3 := fun hu => cl410 hu p2
    let p4 := of_not_ne (fun hu => cl114 hu p3 a1)
    let p5 := fun hu => cl376 hu p4
    let p6 := fun hu => cl228 a0 hu
    let p7 := of_not_ne (fun hu => cl90 p5 hu p6)
    let p8 := fun hu => cl275 hu p7
    let p9 := fun hu => cl208 hu p4
    let p10 := fun hu => cl206 hu a2
    let p11 := of_not_ne (fun hu => cl18 p9 p10 hu)
    let p12 := fun hu => cl204 p11 hu
    let p13 := of_not_ne (fun hu => cl46 hu p8 p12)
    let p14 := fun hu => cl178 hu p13
    let p15 := fun hu => cl423 hu
    let p16 := fun hu => cl311 a2 hu
    let p17 := fun hu => cl225 a0 hu
    let p18 := of_not_ne (fun hu => cl66 hu p16 p17)
    let p19 := fun hu => cl328 p18 hu
    let p20 := fun hu => cl380 p7 hu
    let p21 := of_not_ne (fun hu => cl130 p19 p20 hu)
    let p22 := fun hu => cl189 hu p21
    cl10 p14 p15 p22
  have cl461 : col 16 = 0 → col 6 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl429 hu
    let p1 := fun hu => cl325 a0 hu
    let p2 := fun hu => cl422 hu
    let p3 := fun hu => cl223 hu a0
    let p4 := of_not_ne (fun hu => cl26 p3 hu a1)
    let p5 := fun hu => cl170 hu p4
    let p6 := of_not_ne (fun hu => cl6 p2 p5 hu)
    let p7 := fun hu => cl174 p6 hu
    let p8 := of_not_ne (fun hu => cl70 p1 hu p7)
    let p9 := fun hu => cl332 p8 hu
    let p10 := fun hu => cl236 p4 hu
    let p11 := fun hu => cl457 hu
    let p12 := of_not_ne (fun hu => cl150 hu p10 p11)
    let p13 := fun hu => cl199 hu p12
    let p14 := of_not_ne (fun hu => cl14 p13 a2 hu)
    let p15 := fun hu => cl198 p14 hu
    cl98 p0 p9 p15
  have cl462 : col 37 = 0 → col 17 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl429 hu
    let p1 := fun hu => cl340 hu a0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a1)
    let p3 := fun hu => cl332 p2 hu
    let p4 := fun hu => cl199 hu a0
    let p5 := of_not_ne (fun hu => cl14 p4 a2 hu)
    let p6 := fun hu => cl198 p5 hu
    cl98 p0 p3 p6
  have cl463 : col 33 = 2 → col 8 ≠ 0 → col 15 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl414 hu a0
    let p1 := fun hu => cl460 hu p0 a2
    let p2 := fun hu => cl252 hu a0
    let p3 := of_not_ne (fun hu => cl34 a1 hu p2)
    let p4 := fun hu => cl191 hu p3
    let p5 := fun hu => cl461 hu p1 p4
    let p6 := fun hu => cl311 a2 hu
    let p7 := of_not_ne (fun hu => cl66 p5 p6 hu)
    let p8 := fun hu => cl327 p7 hu
    let p9 := fun hu => cl462 hu p8 p4
    let p10 := fun hu => cl457 hu
    let p11 := of_not_ne (fun hu => cl150 p9 hu p10)
    let p12 := fun hu => cl236 hu p11
    let p13 := of_not_ne (fun hu => cl26 hu p12 p1)
    let p14 := fun hu => cl433 hu
    let p15 := fun hu => cl427 hu
    let p16 := fun hu => cl314 a2 hu
    let p17 := fun hu => cl458 hu p0 p16
    let p18 := of_not_ne (fun hu => cl82 hu p15 p17)
    let p19 := fun hu => cl367 p18 hu
    let p20 := fun hu => cl317 a2 hu
    let p21 := of_not_ne (fun hu => cl106 p19 p20 hu)
    let p22 := fun hu => cl402 p21 hu
    let p23 := of_not_ne (fun hu => cl122 hu p14 p22)
    let p24 := fun hu => cl403 hu p23
    let p25 := fun hu => cl343 hu p18
    let p26 := fun hu => cl353 hu p11
    let p27 := of_not_ne (fun hu => cl74 p25 p26 hu)
    let p28 := fun hu => cl351 p27 hu
    let p29 := fun hu => cl341 hu p11
    cl459 p13 p24 p28 p29 p6
  have cl464 : col 18 = 2 → col 6 = 0 → col 17 ≠ 1 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl351 a0 hu
    let p1 := of_not_ne (fun hu => cl459 a1 hu p0 a2 a3)
    let p2 := fun hu => cl433 hu
    let p3 := fun hu => cl348 a0 hu
    let p4 := of_not_ne (fun hu => cl122 hu p2 p3)
    cl403 p1 p4
  have cl465 : col 17 ≠ 1 → col 17 ≠ 2 → col 15 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl70 hu a0 a1)
    let p1 := fun hu => cl340 p0 hu
    let p2 := fun hu => cl457 hu
    let p3 := of_not_ne (fun hu => cl150 p1 hu p2)
    let p4 := fun hu => cl236 hu p3
    let p5 := fun hu => cl325 hu p0
    let p6 := fun hu => cl311 a2 hu
    let p7 := of_not_ne (fun hu => cl66 p5 p6 hu)
    let p8 := fun hu => cl225 hu p7
    let p9 := of_not_ne (fun hu => cl26 hu p4 p8)
    let p10 := fun hu => cl226 p9 hu
    let p11 := fun hu => cl353 hu p3
    let p12 := fun hu => cl464 hu p9 a0 p6
    let p13 := of_not_ne (fun hu => cl74 hu p11 p12)
    let p14 := fun hu => cl343 p13 hu
    let p15 := fun hu => cl427 hu
    let p16 := of_not_ne (fun hu => cl82 p14 p15 hu)
    let p17 := fun hu => cl314 a2 hu
    let p18 := of_not_ne (fun hu => cl458 p16 hu p17)
    let p19 := fun hu => cl378 hu p18
    let p20 := of_not_ne (fun hu => cl90 p10 hu p19)
    let p21 := fun hu => cl206 hu a2
    let p22 := fun hu => cl210 hu p18
    let p23 := of_not_ne (fun hu => cl18 hu p21 p22)
    let p24 := fun hu => cl202 p23 hu
    let p25 := fun hu => cl346 p13 hu
    let p26 := fun hu => cl433 hu
    let p27 := of_not_ne (fun hu => cl122 p25 p26 hu)
    let p28 := fun hu => cl405 hu p27
    cl439 p20 p5 p24 p28 a1
  have cl466 : col 17 ≠ 2 → col 33 ≠ 2 → col 15 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl465 hu a0 a2)
    let p1 := fun hu => cl341 p0 hu
    let p2 := fun hu => cl454 a2 a1 hu
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl462 p3 a0 hu)
    let p5 := fun hu => cl194 p4 hu
    let p6 := of_not_ne (fun hu => cl445 a2 a1 p5 hu)
    let p7 := fun hu => cl367 hu p6
    let p8 := fun hu => cl427 hu
    let p9 := fun hu => cl430 hu
    let p10 := fun hu => cl235 hu p3
    let p11 := fun hu => cl422 hu
    let p12 := fun hu => cl173 hu p0
    let p13 := of_not_ne (fun hu => cl6 p11 p12 hu)
    let p14 := fun hu => cl171 p13 hu
    let p15 := of_not_ne (fun hu => cl26 p10 hu p14)
    let p16 := fun hu => cl230 p15 hu
    let p17 := of_not_ne (fun hu => cl118 p9 p16 hu)
    let p18 := fun hu => cl411 hu p17
    let p19 := fun hu => cl314 a2 hu
    let p20 := fun hu => cl458 hu p18 p19
    cl82 p7 p8 p20
  have cl467 : col 37 = 0 → col 18 ≠ 2 → col 3 ≠ 1 → col 9 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl352 hu a0
    let p1 := of_not_ne (fun hu => cl74 p0 hu a1)
    let p2 := fun hu => cl254 hu p1
    let p3 := fun hu => cl199 hu a0
    let p4 := of_not_ne (fun hu => cl14 p3 a2 hu)
    let p5 := fun hu => cl195 p4 hu
    cl38 a3 p2 p5
  have cl468 : col 33 ≠ 2 → col 15 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl311 a1 hu
    let p1 := of_not_ne (fun hu => cl466 hu a0 a1)
    let p2 := fun hu => cl327 hu p1
    let p3 := of_not_ne (fun hu => cl66 hu p0 p2)
    let p4 := fun hu => cl328 p3 hu
    let p5 := fun hu => cl314 a1 hu
    let p6 := fun hu => cl429 hu
    let p7 := fun hu => cl333 p1 hu
    let p8 := of_not_ne (fun hu => cl98 p6 hu p7)
    let p9 := fun hu => cl197 hu p8
    let p10 := of_not_ne (fun hu => cl461 p3 hu p9)
    let p11 := of_not_ne (fun hu => cl460 p10 hu a1)
    let p12 := fun hu => cl360 hu p11
    let p13 := of_not_ne (fun hu => cl78 hu p5 p12)
    let p14 := fun hu => cl355 p13 hu
    let p15 := fun hu => cl427 hu
    let p16 := of_not_ne (fun hu => cl82 p14 p15 hu)
    let p17 := fun hu => cl345 hu p16
    let p18 := fun hu => cl320 a1 hu
    let p19 := of_not_ne (fun hu => cl134 hu p18 a0)
    let p20 := fun hu => cl259 hu p19
    let p21 := fun hu => cl467 hu p17 p9 p20
    let p22 := fun hu => cl454 a1 a0 hu
    let p23 := of_not_ne (fun hu => cl150 p21 hu p22)
    let p24 := fun hu => cl353 hu p23
    let p25 := of_not_ne (fun hu => cl74 hu p24 p17)
    let p26 := fun hu => cl349 p25 hu
    let p27 := fun hu => cl339 p1 hu
    let p28 := of_not_ne (fun hu => cl142 p26 hu p27)
    let p29 := fun hu => cl407 hu p28
    let p30 := fun hu => cl317 a1 hu
    let p31 := fun hu => cl369 p16 hu
    let p32 := of_not_ne (fun hu => cl106 hu p30 p31)
    let p33 := fun hu => cl400 p32 hu
    let p34 := fun hu => cl433 hu
    let p35 := of_not_ne (fun hu => cl122 p33 p34 hu)
    let p36 := fun hu => cl405 hu p35
    let p37 := of_not_ne (fun hu => cl110 hu p29 p36)
    let p38 := fun hu => cl280 hu p37
    let p39 := fun hu => cl279 hu p1
    let p40 := of_not_ne (fun hu => cl50 p38 hu p39)
    let p41 := fun hu => cl284 p40 hu
    let p42 := fun hu => cl184 hu p37
    let p43 := fun hu => cl423 hu
    let p44 := of_not_ne (fun hu => cl10 p42 p43 hu)
    let p45 := fun hu => cl189 p44 hu
    cl130 p4 p41 p45
  have cl469 : col 15 = 1 → False := fun a0 =>
    let p0 := fun hu => cl429 hu
    let p1 := of_not_ne (fun hu => cl468 hu a0)
    let p2 := of_not_ne (fun hu => cl463 p1 hu a0)
    let p3 := of_not_ne (fun hu => cl455 p2 hu)
    let p4 := fun hu => cl198 p3 hu
    let p5 := of_not_ne (fun hu => cl98 p0 hu p4)
    let p6 := fun hu => cl332 hu p5
    let p7 := fun hu => cl414 hu p1
    let p8 := fun hu => cl460 hu p7 a0
    let p9 := fun hu => cl17 hu p3
    let p10 := fun hu => cl461 hu p8 p9
    let p11 := fun hu => cl311 a0 hu
    let p12 := of_not_ne (fun hu => cl66 p10 p11 hu)
    let p13 := fun hu => cl327 p12 hu
    cl465 p6 p13 a0
  have cl470 : col 11 = 2 → col 4 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl264 hu a0
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl160 hu p2
    let p4 := fun hu => cl204 hu a0
    let p5 := of_not_ne (fun hu => cl18 a1 hu p4)
    let p6 := fun hu => cl155 hu p5
    cl2 p3 p6 a2
  have cl471 : col 4 = 1 → col 11 ≠ 2 → col 0 ≠ 2 → col 18 = 2 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl203 a0 hu
    let p1 := of_not_ne (fun hu => cl46 hu p0 a1)
    let p2 := fun hu => cl274 p1 hu
    let p3 := fun hu => cl433 hu
    let p4 := fun hu => cl348 a3 hu
    let p5 := of_not_ne (fun hu => cl122 hu p3 p4)
    let p6 := fun hu => cl403 hu p5
    let p7 := fun hu => cl178 hu p1
    let p8 := fun hu => cl423 hu
    let p9 := of_not_ne (fun hu => cl10 p7 p8 hu)
    let p10 := fun hu => cl186 p9 hu
    let p11 := of_not_ne (fun hu => cl110 p6 hu p10)
    let p12 := fun hu => cl407 p11 hu
    let p13 := fun hu => cl351 a3 hu
    let p14 := of_not_ne (fun hu => cl142 hu p12 p13)
    let p15 := fun hu => cl232 hu p14
    let p16 := of_not_ne (fun hu => cl26 p15 a4 hu)
    let p17 := fun hu => cl228 p16 hu
    let p18 := of_not_ne (fun hu => cl90 p2 hu p17)
    let p19 := fun hu => cl281 hu p11
    let p20 := fun hu => cl155 hu a0
    let p21 := of_not_ne (fun hu => cl2 hu p20 a2)
    let p22 := fun hu => cl157 p21 hu
    let p23 := fun hu => cl428 hu
    let p24 := fun hu => cl160 p21 hu
    let p25 := fun hu => cl425 hu
    let p26 := of_not_ne (fun hu => cl42 p24 p25 hu)
    let p27 := fun hu => cl267 p26 hu
    let p28 := of_not_ne (fun hu => cl86 p23 hu p27)
    let p29 := fun hu => cl218 hu p28
    let p30 := of_not_ne (fun hu => cl22 p22 p29 hu)
    let p31 := fun hu => cl216 p30 hu
    let p32 := of_not_ne (fun hu => cl50 hu p19 p31)
    let p33 := fun hu => cl283 p32 hu
    let p34 := fun hu => cl189 p9 hu
    let p35 := of_not_ne (fun hu => cl130 p33 hu p34)
    cl380 p18 p35
  have cl472 : col 2 = 2 → col 16 ≠ 0 → col 18 = 2 → col 37 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl433 hu
    let p1 := fun hu => cl348 a2 hu
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl403 hu p2
    let p4 := fun hu => cl186 a0 hu
    let p5 := of_not_ne (fun hu => cl110 p3 hu p4)
    let p6 := fun hu => cl281 hu p5
    let p7 := fun hu => cl407 p5 hu
    let p8 := fun hu => cl351 a2 hu
    let p9 := of_not_ne (fun hu => cl142 hu p7 p8)
    let p10 := fun hu => cl337 hu p9
    let p11 := fun hu => cl341 hu a3
    let p12 := of_not_ne (fun hu => cl70 p10 p11 hu)
    let p13 := fun hu => cl279 hu p12
    let p14 := of_not_ne (fun hu => cl50 hu p6 p13)
    let p15 := fun hu => cl283 p14 hu
    let p16 := fun hu => cl232 hu p9
    let p17 := fun hu => cl236 hu a3
    let p18 := of_not_ne (fun hu => cl26 p16 p17 hu)
    let p19 := fun hu => cl225 p18 hu
    let p20 := of_not_ne (fun hu => cl66 a1 hu p19)
    let p21 := fun hu => cl329 p20 hu
    let p22 := fun hu => cl189 a0 hu
    cl130 p15 p21 p22
  have cl473 : col 6 = 2 → col 22 ≠ 1 → col 28 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl228 a0 hu
    let p1 := of_not_ne (fun hu => cl90 hu a1 p0)
    let p2 := fun hu => cl376 p1 hu
    let p3 := fun hu => cl430 hu
    let p4 := fun hu => cl231 a0 hu
    let p5 := of_not_ne (fun hu => cl118 p3 hu p4)
    let p6 := fun hu => cl410 hu p5
    cl114 p2 p6 a2
  have cl474 : col 9 = 1 → col 33 ≠ 0 → col 20 = 0 → col 37 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl469 hu
    let p2 := fun hu => cl367 a2 hu
    let p3 := fun hu => cl257 a0 hu
    let p4 := of_not_ne (fun hu => cl106 p2 p3 hu)
    let p5 := fun hu => cl318 hu p4
    let p6 := of_not_ne (fun hu => cl62 hu p1 p5)
    let p7 := fun hu => cl310 p6 hu
    let p8 := fun hu => cl343 hu a2
    let p9 := fun hu => cl254 a0 hu
    let p10 := of_not_ne (fun hu => cl74 p8 p9 hu)
    let p11 := fun hu => cl472 hu p7 p10 a3
    let p12 := of_not_ne (fun hu => cl10 hu p0 p11)
    let p13 := fun hu => cl187 p12 hu
    let p14 := fun hu => cl236 hu a3
    let p15 := fun hu => cl178 p12 hu
    let p16 := fun hu => cl205 hu p6
    let p17 := fun hu => cl260 a0 hu
    let p18 := of_not_ne (fun hu => cl134 a1 p17 hu)
    let p19 := fun hu => cl165 hu p18
    let p20 := fun hu => cl470 hu p16 p19
    let p21 := of_not_ne (fun hu => cl46 p15 hu p20)
    let p22 := fun hu => cl275 p21 hu
    let p23 := fun hu => cl414 hu p18
    let p24 := fun hu => cl473 hu p22 p23
    let p25 := of_not_ne (fun hu => cl26 hu p14 p24)
    let p26 := fun hu => cl433 hu
    let p27 := fun hu => cl348 p10 hu
    let p28 := of_not_ne (fun hu => cl122 hu p26 p27)
    let p29 := fun hu => cl403 hu p28
    let p30 := fun hu => cl351 p10 hu
    let p31 := fun hu => cl341 hu a3
    let p32 := of_not_ne (fun hu => cl459 p25 p29 p30 p31 hu)
    let p33 := fun hu => cl329 p32 hu
    let p34 := fun hu => cl226 p25 hu
    let p35 := of_not_ne (fun hu => cl90 p34 p22 hu)
    let p36 := fun hu => cl381 p35 hu
    cl130 p13 p33 p36
  have cl475 : col 6 ≠ 2 → col 8 ≠ 2 → col 33 ≠ 0 → col 18 = 2 → col 37 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl200 hu a4
    let p2 := fun hu => cl461 hu a0 p1
    let p3 := fun hu => cl472 hu p2 a3 a4
    let p4 := of_not_ne (fun hu => cl10 hu p0 p3)
    let p5 := fun hu => cl178 p4 hu
    let p6 := fun hu => cl236 hu a4
    let p7 := of_not_ne (fun hu => cl26 hu p6 a0)
    let p8 := fun hu => cl226 p7 hu
    let p9 := fun hu => cl187 p4 hu
    let p10 := fun hu => cl184 p4 hu
    let p11 := fun hu => cl351 a3 hu
    let p12 := fun hu => cl341 hu a4
    let p13 := of_not_ne (fun hu => cl459 p7 p10 p11 p12 hu)
    let p14 := fun hu => cl329 p13 hu
    let p15 := of_not_ne (fun hu => cl130 p9 p14 hu)
    let p16 := fun hu => cl381 hu p15
    let p17 := of_not_ne (fun hu => cl90 p8 hu p16)
    let p18 := fun hu => cl275 hu p17
    let p19 := of_not_ne (fun hu => cl46 p5 p18 hu)
    let p20 := fun hu => cl425 hu
    let p21 := fun hu => cl264 hu p19
    let p22 := of_not_ne (fun hu => cl42 hu p20 p21)
    let p23 := fun hu => cl244 hu p22
    let p24 := of_not_ne (fun hu => cl34 p23 hu a1)
    let p25 := fun hu => cl251 p24 hu
    let p26 := of_not_ne (fun hu => cl134 a2 p25 hu)
    let p27 := fun hu => cl165 hu p26
    let p28 := of_not_ne (fun hu => cl470 p19 hu p27)
    let p29 := fun hu => cl469 hu
    let p30 := fun hu => cl321 hu p26
    let p31 := of_not_ne (fun hu => cl62 hu p29 p30)
    cl205 p28 p31
  have cl476 : col 33 = 2 → col 6 = 2 → col 18 = 2 → col 37 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl414 hu a0
    let p2 := fun hu => cl460 a1 p1 hu
    let p3 := fun hu => cl321 hu a0
    let p4 := of_not_ne (fun hu => cl62 hu p2 p3)
    let p5 := fun hu => cl310 p4 hu
    let p6 := fun hu => cl472 hu p5 a2 a3
    let p7 := of_not_ne (fun hu => cl10 hu p0 p6)
    let p8 := of_not_ne (fun hu => cl473 a1 hu p1)
    let p9 := fun hu => cl275 hu p8
    let p10 := fun hu => cl205 hu p4
    let p11 := fun hu => cl165 hu a0
    let p12 := fun hu => cl470 hu p10 p11
    let p13 := of_not_ne (fun hu => cl46 hu p9 p12)
    cl178 p7 p13
  have cl477 : col 33 ≠ 0 → col 20 = 0 → col 37 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl469 hu
    let p2 := fun hu => cl474 hu a0 a1 a2
    let p3 := fun hu => cl343 hu a1
    let p4 := fun hu => cl353 hu a2
    let p5 := of_not_ne (fun hu => cl74 p3 p4 hu)
    let p6 := fun hu => cl255 hu p5
    let p7 := of_not_ne (fun hu => cl38 hu p2 p6)
    let p8 := fun hu => cl193 hu p7
    let p9 := fun hu => cl200 hu a2
    let p10 := of_not_ne (fun hu => cl14 p8 p9 hu)
    let p11 := fun hu => cl192 p10 hu
    let p12 := of_not_ne (fun hu => cl475 hu p11 a0 p5 a2)
    let p13 := fun hu => cl476 hu p12 p5 a2
    let p14 := of_not_ne (fun hu => cl134 a0 hu p13)
    let p15 := fun hu => cl164 hu p14
    let p16 := fun hu => cl251 hu p14
    let p17 := of_not_ne (fun hu => cl34 hu p16 p11)
    let p18 := fun hu => cl244 p17 hu
    let p19 := fun hu => cl425 hu
    let p20 := of_not_ne (fun hu => cl42 p18 p19 hu)
    let p21 := fun hu => cl162 hu p20
    let p22 := of_not_ne (fun hu => cl2 hu p15 p21)
    let p23 := fun hu => cl154 p22 hu
    let p24 := fun hu => cl264 p20 hu
    let p25 := fun hu => cl236 hu a2
    let p26 := fun hu => cl471 hu p24 p21 p5 p25
    let p27 := of_not_ne (fun hu => cl18 p23 p26 hu)
    let p28 := fun hu => cl207 p27 hu
    let p29 := of_not_ne (fun hu => cl62 hu p1 p28)
    let p30 := fun hu => cl310 p29 hu
    let p31 := fun hu => cl472 hu p30 p5 a2
    let p32 := of_not_ne (fun hu => cl10 hu p0 p31)
    let p33 := fun hu => cl210 p27 hu
    let p34 := of_not_ne (fun hu => cl473 p12 hu p33)
    let p35 := fun hu => cl275 hu p34
    let p36 := of_not_ne (fun hu => cl46 hu p35 p24)
    cl178 p32 p36
  have cl478 : col 20 = 0 → col 37 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl367 a0 hu
    let p1 := of_not_ne (fun hu => cl477 hu a0 a1)
    let p2 := fun hu => cl259 hu p1
    let p3 := fun hu => cl343 hu a0
    let p4 := fun hu => cl353 hu a1
    let p5 := of_not_ne (fun hu => cl74 p3 p4 hu)
    let p6 := fun hu => cl255 hu p5
    let p7 := of_not_ne (fun hu => cl38 p2 hu p6)
    let p8 := fun hu => cl257 p7 hu
    let p9 := fun hu => cl319 hu p1
    let p10 := fun hu => cl469 hu
    let p11 := of_not_ne (fun hu => cl62 p9 p10 hu)
    let p12 := fun hu => cl318 p11 hu
    cl106 p0 p8 p12
  have cl479 : col 11 = 0 → col 33 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl163 hu a1
    let p1 := fun hu => cl262 hu a0
    let p2 := fun hu => cl425 hu
    let p3 := of_not_ne (fun hu => cl42 p1 p2 hu)
    let p4 := fun hu => cl162 hu p3
    let p5 := of_not_ne (fun hu => cl2 p0 hu p4)
    let p6 := fun hu => cl202 hu a0
    let p7 := fun hu => cl319 hu a1
    let p8 := fun hu => cl136 a1 hu
    let p9 := fun hu => cl468 p8 hu
    let p10 := of_not_ne (fun hu => cl62 p7 p9 hu)
    let p11 := fun hu => cl207 hu p10
    let p12 := of_not_ne (fun hu => cl18 p6 hu p11)
    cl155 p5 p12
  have cl480 : col 27 = 0 → col 11 ≠ 0 → col 22 ≠ 2 → col 16 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl184 hu a0
    let p1 := fun hu => cl423 hu
    let p2 := of_not_ne (fun hu => cl10 p0 p1 hu)
    let p3 := fun hu => cl180 p2 hu
    let p4 := of_not_ne (fun hu => cl46 a1 hu p3)
    let p5 := fun hu => cl275 p4 hu
    let p6 := of_not_ne (fun hu => cl90 hu p5 a2)
    let p7 := fun hu => cl379 p6 hu
    let p8 := fun hu => cl189 p2 hu
    let p9 := of_not_ne (fun hu => cl130 p7 hu p8)
    let p10 := fun hu => cl329 hu p9
    let p11 := of_not_ne (fun hu => cl66 hu p10 a3)
    let p12 := fun hu => cl325 p11 hu
    let p13 := fun hu => cl280 hu a0
    let p14 := fun hu => cl284 hu p9
    let p15 := of_not_ne (fun hu => cl50 p13 p14 hu)
    let p16 := fun hu => cl279 p15 hu
    cl70 p12 a4 p16
  have cl481 : col 33 = 0 → col 37 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl136 a0 hu
    let p1 := fun hu => cl468 p0 hu
    let p2 := fun hu => cl428 hu
    let p3 := fun hu => cl478 hu a1
    let p4 := fun hu => cl427 hu
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    let p6 := fun hu => cl363 p5 hu
    let p7 := of_not_ne (fun hu => cl86 p2 hu p6)
    let p8 := fun hu => cl290 hu p7
    let p9 := fun hu => cl451 hu p1 p0 p8
    let p10 := fun hu => cl353 hu a1
    let p11 := fun hu => cl345 hu p5
    let p12 := of_not_ne (fun hu => cl74 hu p10 p11)
    let p13 := fun hu => cl349 p12 hu
    let p14 := fun hu => cl479 hu a0
    let p15 := fun hu => cl412 hu a0
    let p16 := of_not_ne (fun hu => cl114 p15 p9 hu)
    let p17 := fun hu => cl378 hu p16
    let p18 := fun hu => cl319 hu a0
    let p19 := of_not_ne (fun hu => cl62 p18 p1 hu)
    let p20 := fun hu => cl312 p19 hu
    let p21 := fun hu => cl341 hu a1
    let p22 := fun hu => cl480 hu p14 p17 p20 p21
    let p23 := fun hu => cl346 p12 hu
    let p24 := fun hu => cl433 hu
    let p25 := of_not_ne (fun hu => cl122 p23 p24 hu)
    let p26 := fun hu => cl405 hu p25
    let p27 := of_not_ne (fun hu => cl110 p22 hu p26)
    let p28 := fun hu => cl407 p27 hu
    let p29 := of_not_ne (fun hu => cl142 p13 p28 hu)
    let p30 := fun hu => cl234 hu p29
    let p31 := fun hu => cl438 hu p9 p30
    let p32 := of_not_ne (fun hu => cl90 p31 hu p17)
    let p33 := fun hu => cl200 hu a1
    let p34 := fun hu => cl461 hu p30 p33
    let p35 := fun hu => cl339 hu p29
    cl439 p32 p34 p14 p26 p35
  have cl482 : col 15 = 2 → col 11 ≠ 0 → col 37 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl481 hu a2
    let p1 := fun hu => cl321 a0 hu
    let p2 := of_not_ne (fun hu => cl134 p0 hu p1)
    let p3 := fun hu => cl413 hu p2
    let p4 := fun hu => cl353 hu a2
    let p5 := fun hu => cl478 hu a2
    let p6 := fun hu => cl427 hu
    let p7 := of_not_ne (fun hu => cl82 p5 p6 hu)
    let p8 := fun hu => cl345 hu p7
    let p9 := of_not_ne (fun hu => cl74 hu p4 p8)
    let p10 := fun hu => cl349 p9 hu
    let p11 := fun hu => cl207 hu a0
    let p12 := fun hu => cl440 hu p11 p3 a1
    let p13 := fun hu => cl312 a0 hu
    let p14 := fun hu => cl341 hu a2
    let p15 := fun hu => cl480 hu a1 p12 p13 p14
    let p16 := fun hu => cl346 p9 hu
    let p17 := fun hu => cl433 hu
    let p18 := of_not_ne (fun hu => cl122 p16 p17 hu)
    let p19 := fun hu => cl405 hu p18
    let p20 := of_not_ne (fun hu => cl110 p15 hu p19)
    let p21 := fun hu => cl407 p20 hu
    let p22 := of_not_ne (fun hu => cl142 p10 p21 hu)
    let p23 := fun hu => cl234 hu p22
    let p24 := fun hu => cl438 hu p3 p23
    let p25 := of_not_ne (fun hu => cl90 p24 hu p12)
    let p26 := fun hu => cl200 hu a2
    let p27 := fun hu => cl461 hu p23 p26
    let p28 := fun hu => cl339 hu p22
    cl439 p25 p27 a1 p19 p28
  have cl483 : col 11 ≠ 0 → col 37 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl469 hu
    let p1 := fun hu => cl482 hu a0 a1
    let p2 := of_not_ne (fun hu => cl62 hu p0 p1)
    let p3 := fun hu => cl313 p2 hu
    let p4 := fun hu => cl478 hu a1
    let p5 := fun hu => cl427 hu
    let p6 := of_not_ne (fun hu => cl82 p4 p5 hu)
    let p7 := fun hu => cl357 hu p6
    let p8 := of_not_ne (fun hu => cl78 p3 hu p7)
    let p9 := fun hu => cl359 p8 hu
    let p10 := fun hu => cl353 hu a1
    let p11 := fun hu => cl345 hu p6
    let p12 := of_not_ne (fun hu => cl74 hu p10 p11)
    let p13 := fun hu => cl349 p12 hu
    let p14 := fun hu => cl423 hu
    let p15 := fun hu => cl205 hu p2
    let p16 := fun hu => cl428 hu
    let p17 := fun hu => cl363 p6 hu
    let p18 := of_not_ne (fun hu => cl86 p16 hu p17)
    let p19 := fun hu => cl218 hu p18
    let p20 := fun hu => cl253 hu p12
    let p21 := fun hu => cl316 p2 hu
    let p22 := fun hu => cl369 p6 hu
    let p23 := of_not_ne (fun hu => cl106 p21 hu p22)
    let p24 := fun hu => cl257 hu p23
    let p25 := of_not_ne (fun hu => cl38 p20 p24 hu)
    let p26 := fun hu => cl195 hu p25
    let p27 := fun hu => cl455 hu p26
    let p28 := fun hu => cl481 hu a1
    let p29 := fun hu => cl261 p25 hu
    let p30 := of_not_ne (fun hu => cl134 p28 hu p29)
    let p31 := fun hu => cl251 hu p30
    let p32 := of_not_ne (fun hu => cl34 p27 p31 hu)
    let p33 := fun hu => cl213 hu p32
    let p34 := of_not_ne (fun hu => cl22 hu p19 p33)
    let p35 := fun hu => cl157 hu p34
    let p36 := fun hu => cl164 hu p30
    let p37 := of_not_ne (fun hu => cl2 p35 p36 hu)
    let p38 := fun hu => cl156 p37 hu
    let p39 := of_not_ne (fun hu => cl18 p15 hu p38)
    let p40 := fun hu => cl203 p39 hu
    let p41 := of_not_ne (fun hu => cl46 a0 p40 hu)
    let p42 := fun hu => cl180 hu p41
    let p43 := of_not_ne (fun hu => cl10 hu p14 p42)
    let p44 := fun hu => cl184 p43 hu
    let p45 := fun hu => cl346 p12 hu
    let p46 := fun hu => cl433 hu
    let p47 := of_not_ne (fun hu => cl122 p45 p46 hu)
    let p48 := fun hu => cl405 hu p47
    let p49 := of_not_ne (fun hu => cl110 p44 hu p48)
    let p50 := fun hu => cl407 p49 hu
    let p51 := of_not_ne (fun hu => cl142 p13 p50 hu)
    let p52 := fun hu => cl234 hu p51
    let p53 := fun hu => cl438 hu p9 p52
    let p54 := fun hu => cl310 p2 hu
    let p55 := fun hu => cl214 p34 hu
    let p56 := fun hu => cl281 hu p49
    let p57 := of_not_ne (fun hu => cl50 p55 p56 hu)
    let p58 := fun hu => cl279 p57 hu
    let p59 := fun hu => cl439 hu p54 a0 p48 p58
    let p60 := fun hu => cl440 hu p38 p9 a0
    cl90 p53 p59 p60
  have cl484 : col 9 = 2 → col 37 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl195 hu a0
    let p1 := fun hu => cl455 hu p0
    let p2 := fun hu => cl481 hu a1
    let p3 := fun hu => cl261 a0 hu
    let p4 := of_not_ne (fun hu => cl134 p2 hu p3)
    let p5 := fun hu => cl251 hu p4
    let p6 := of_not_ne (fun hu => cl34 p1 p5 hu)
    let p7 := of_not_ne (fun hu => cl483 hu a1)
    let p8 := fun hu => cl262 hu p7
    let p9 := fun hu => cl425 hu
    let p10 := of_not_ne (fun hu => cl42 p8 p9 hu)
    cl246 p6 p10
  have cl485 : col 37 = 1 → False := fun a0 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := fun hu => cl478 hu a0
    let p2 := fun hu => cl427 hu
    let p3 := of_not_ne (fun hu => cl82 p1 p2 hu)
    let p4 := fun hu => cl345 hu p3
    let p5 := of_not_ne (fun hu => cl74 hu p0 p4)
    let p6 := fun hu => cl253 hu p5
    let p7 := fun hu => cl484 hu a0
    let p8 := of_not_ne (fun hu => cl38 p6 hu p7)
    let p9 := fun hu => cl257 p8 hu
    let p10 := fun hu => cl369 p3 hu
    let p11 := of_not_ne (fun hu => cl106 hu p9 p10)
    let p12 := fun hu => cl316 hu p11
    let p13 := fun hu => cl469 hu
    let p14 := fun hu => cl481 hu a0
    let p15 := fun hu => cl260 p8 hu
    let p16 := of_not_ne (fun hu => cl134 p14 p15 hu)
    let p17 := fun hu => cl321 hu p16
    cl62 p12 p13 p17
  have cl486 : col 37 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl485 hu
    let p1 := fun hu => cl457 hu
    cl150 a0 p0 p1
  have cl487 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl199 a0 hu
    cl486 p0
  have cl488 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl235 a0 hu
    cl486 p0
  have cl489 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl340 a0 hu
    cl486 p0
  have cl490 : col 18 = 0 → False := fun a0 =>
    let p0 := fun hu => cl352 a0 hu
    cl486 p0
  have cl491 : col 9 ≠ 0 → col 33 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl469 hu
    let p1 := fun hu => cl321 hu a1
    let p2 := of_not_ne (fun hu => cl62 hu p0 p1)
    let p3 := fun hu => cl310 p2 hu
    let p4 := of_not_ne (fun hu => cl486 hu)
    let p5 := fun hu => cl261 hu a1
    let p6 := of_not_ne (fun hu => cl38 a0 hu p5)
    let p7 := fun hu => cl194 hu p6
    let p8 := of_not_ne (fun hu => cl462 p4 hu p7)
    let p9 := fun hu => cl327 hu p8
    let p10 := of_not_ne (fun hu => cl66 p3 hu p9)
    let p11 := fun hu => cl329 p10 hu
    let p12 := fun hu => cl488 hu
    let p13 := fun hu => cl422 hu
    let p14 := fun hu => cl174 hu p8
    let p15 := of_not_ne (fun hu => cl6 p13 hu p14)
    let p16 := fun hu => cl170 p15 hu
    let p17 := of_not_ne (fun hu => cl26 p12 p16 hu)
    let p18 := fun hu => cl414 hu a1
    let p19 := of_not_ne (fun hu => cl473 p17 hu p18)
    let p20 := fun hu => cl275 hu p19
    let p21 := fun hu => cl205 hu p2
    let p22 := fun hu => cl165 hu a1
    let p23 := fun hu => cl470 hu p21 p22
    let p24 := of_not_ne (fun hu => cl46 hu p20 p23)
    let p25 := fun hu => cl178 hu p24
    let p26 := fun hu => cl423 hu
    let p27 := of_not_ne (fun hu => cl10 p25 p26 hu)
    let p28 := fun hu => cl189 p27 hu
    let p29 := of_not_ne (fun hu => cl130 hu p11 p28)
    let p30 := fun hu => cl283 hu p29
    let p31 := fun hu => cl433 hu
    let p32 := of_not_ne (fun hu => cl467 p4 hu p7 a0)
    let p33 := fun hu => cl348 p32 hu
    let p34 := of_not_ne (fun hu => cl122 hu p31 p33)
    let p35 := fun hu => cl403 hu p34
    let p36 := fun hu => cl186 p27 hu
    let p37 := of_not_ne (fun hu => cl110 p35 hu p36)
    let p38 := fun hu => cl281 hu p37
    let p39 := fun hu => cl279 hu p8
    cl50 p30 p38 p39
  have cl492 : col 11 = 0 → col 16 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl490 hu
    let p1 := fun hu => cl489 hu
    let p2 := fun hu => cl431 hu
    let p3 := fun hu => cl262 hu a0
    let p4 := fun hu => cl425 hu
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl273 p5 hu
    let p7 := of_not_ne (fun hu => cl126 p2 hu p6)
    let p8 := fun hu => cl335 hu p7
    let p9 := of_not_ne (fun hu => cl70 p1 p8 hu)
    let p10 := fun hu => cl327 hu p9
    let p11 := of_not_ne (fun hu => cl66 a1 hu p10)
    let p12 := fun hu => cl329 p11 hu
    let p13 := fun hu => cl178 hu a0
    let p14 := fun hu => cl423 hu
    let p15 := of_not_ne (fun hu => cl10 p13 p14 hu)
    let p16 := fun hu => cl189 p15 hu
    let p17 := of_not_ne (fun hu => cl130 hu p12 p16)
    let p18 := fun hu => cl283 hu p17
    let p19 := fun hu => cl279 hu p9
    let p20 := of_not_ne (fun hu => cl50 p18 hu p19)
    let p21 := fun hu => cl281 p20 hu
    let p22 := fun hu => cl186 p15 hu
    let p23 := of_not_ne (fun hu => cl110 hu p21 p22)
    let p24 := fun hu => cl406 p23 hu
    let p25 := fun hu => cl339 p9 hu
    let p26 := of_not_ne (fun hu => cl142 p24 hu p25)
    let p27 := fun hu => cl350 hu p26
    let p28 := fun hu => cl403 p23 hu
    let p29 := fun hu => cl433 hu
    let p30 := of_not_ne (fun hu => cl122 p28 p29 hu)
    let p31 := fun hu => cl348 hu p30
    cl74 p0 p27 p31
  have cl493 : col 33 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl491 hu a0)
    let p1 := fun hu => cl39 p0 hu
    let p2 := of_not_ne (fun hu => cl486 hu)
    let p3 := fun hu => cl422 hu
    let p4 := fun hu => cl488 hu
    let p5 := fun hu => cl469 hu
    let p6 := fun hu => cl321 hu a0
    let p7 := of_not_ne (fun hu => cl62 hu p5 p6)
    let p8 := fun hu => cl310 p7 hu
    let p9 := fun hu => cl492 hu p8
    let p10 := fun hu => cl205 hu p7
    let p11 := fun hu => cl165 hu a0
    let p12 := fun hu => cl470 hu p10 p11
    let p13 := of_not_ne (fun hu => cl46 p9 hu p12)
    let p14 := fun hu => cl275 p13 hu
    let p15 := fun hu => cl414 hu a0
    let p16 := fun hu => cl473 hu p14 p15
    let p17 := of_not_ne (fun hu => cl26 p4 hu p16)
    let p18 := fun hu => cl170 hu p17
    let p19 := of_not_ne (fun hu => cl6 p3 p18 hu)
    let p20 := fun hu => cl174 p19 hu
    let p21 := of_not_ne (fun hu => cl462 p2 p20 hu)
    let p22 := fun hu => cl17 p21 hu
    let p23 := of_not_ne (fun hu => cl434 a0 p1 hu p22)
    cl455 p23 p22
  have cl495 : col 17 ≠ 2 → col 27 ≠ 2 → col 16 ≠ 0 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl469 hu
    let p1 := fun hu => cl493 hu
    let p2 := fun hu => cl489 hu
    let p3 := of_not_ne (fun hu => cl70 p2 hu a0)
    let p4 := fun hu => cl326 hu p3
    let p5 := of_not_ne (fun hu => cl66 a2 p4 hu)
    let p6 := fun hu => cl312 hu p5
    let p7 := of_not_ne (fun hu => cl62 hu p0 p6)
    let p8 := fun hu => cl313 p7 hu
    let p9 := fun hu => cl442 hu p0 p1 p8
    let p10 := fun hu => cl422 hu
    let p11 := fun hu => cl173 hu p3
    let p12 := of_not_ne (fun hu => cl6 p10 p11 hu)
    let p13 := fun hu => cl171 p12 hu
    let p14 := fun hu => cl438 hu p9 p13
    let p15 := fun hu => cl439 hu a2 a3 a1 a0
    let p16 := of_not_ne (fun hu => cl90 p14 p15 hu)
    let p17 := fun hu => cl425 hu
    let p18 := fun hu => cl431 hu
    let p19 := fun hu => cl335 p3 hu
    let p20 := of_not_ne (fun hu => cl126 p18 p19 hu)
    let p21 := fun hu => cl273 hu p20
    let p22 := of_not_ne (fun hu => cl42 hu p17 p21)
    let p23 := fun hu => cl160 hu p22
    let p24 := fun hu => cl319 p7 hu
    let p25 := of_not_ne (fun hu => cl134 p24 hu p1)
    let p26 := fun hu => cl164 hu p25
    let p27 := of_not_ne (fun hu => cl2 p23 p26 hu)
    let p28 := fun hu => cl156 p27 hu
    cl440 p16 p28 p9 a3
  have cl496 : col 15 = 0 → col 17 = 2 → col 11 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl205 hu a0
    let p1 := fun hu => cl319 a0 hu
    let p2 := fun hu => cl493 hu
    let p3 := of_not_ne (fun hu => cl134 p1 hu p2)
    let p4 := fun hu => cl251 hu p3
    let p5 := fun hu => cl487 hu
    let p6 := fun hu => cl429 hu
    let p7 := fun hu => cl333 a1 hu
    let p8 := of_not_ne (fun hu => cl98 p6 hu p7)
    let p9 := fun hu => cl197 hu p8
    let p10 := of_not_ne (fun hu => cl14 p5 p9 hu)
    let p11 := fun hu => cl192 p10 hu
    let p12 := of_not_ne (fun hu => cl34 hu p4 p11)
    let p13 := fun hu => cl244 p12 hu
    let p14 := fun hu => cl425 hu
    let p15 := of_not_ne (fun hu => cl42 p13 p14 hu)
    let p16 := fun hu => cl264 p15 hu
    let p17 := of_not_ne (fun hu => cl46 a2 hu p16)
    let p18 := fun hu => cl203 hu p17
    let p19 := of_not_ne (fun hu => cl18 p0 p18 hu)
    let p20 := fun hu => cl488 hu
    let p21 := fun hu => cl422 hu
    let p22 := fun hu => cl174 hu a1
    let p23 := of_not_ne (fun hu => cl6 p21 hu p22)
    let p24 := fun hu => cl170 p23 hu
    let p25 := of_not_ne (fun hu => cl26 p20 p24 hu)
    let p26 := fun hu => cl275 p17 hu
    let p27 := of_not_ne (fun hu => cl473 p25 p26 hu)
    cl210 p19 p27
  have cl497 : col 9 ≠ 0 → col 26 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl427 hu
    let p1 := of_not_ne (fun hu => cl486 hu)
    let p2 := of_not_ne (fun hu => cl467 p1 hu a2 a0)
    let p3 := fun hu => cl345 p2 hu
    let p4 := of_not_ne (fun hu => cl82 hu p0 p3)
    let p5 := fun hu => cl487 hu
    let p6 := of_not_ne (fun hu => cl14 p5 a2 hu)
    let p7 := fun hu => cl195 p6 hu
    let p8 := of_not_ne (fun hu => cl38 a0 hu p7)
    let p9 := fun hu => cl257 p8 hu
    let p10 := of_not_ne (fun hu => cl106 hu p9 a1)
    cl367 p4 p10
  have cl498 : col 17 = 2 → col 11 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl496 hu a0 a1
    let p1 := fun hu => cl469 hu
    let p2 := of_not_ne (fun hu => cl62 p0 p1 hu)
    let p3 := fun hu => cl318 p2 hu
    let p4 := fun hu => cl429 hu
    let p5 := fun hu => cl333 a0 hu
    let p6 := of_not_ne (fun hu => cl98 p4 hu p5)
    let p7 := fun hu => cl197 hu p6
    let p8 := of_not_ne (fun hu => cl497 hu p3 p7)
    let p9 := fun hu => cl259 p8 hu
    let p10 := fun hu => cl493 hu
    let p11 := of_not_ne (fun hu => cl134 p9 hu p10)
    let p12 := fun hu => cl164 hu p11
    let p13 := fun hu => cl251 hu p11
    let p14 := fun hu => cl487 hu
    let p15 := of_not_ne (fun hu => cl14 p14 p7 hu)
    let p16 := fun hu => cl192 p15 hu
    let p17 := of_not_ne (fun hu => cl34 hu p13 p16)
    let p18 := fun hu => cl244 p17 hu
    let p19 := fun hu => cl425 hu
    let p20 := of_not_ne (fun hu => cl42 p18 p19 hu)
    let p21 := fun hu => cl162 hu p20
    let p22 := of_not_ne (fun hu => cl2 hu p12 p21)
    let p23 := fun hu => cl154 p22 hu
    let p24 := fun hu => cl264 p20 hu
    let p25 := of_not_ne (fun hu => cl46 a1 hu p24)
    let p26 := fun hu => cl203 hu p25
    let p27 := fun hu => cl207 hu p2
    cl18 p23 p26 p27
  have cl499 : col 16 ≠ 0 → col 11 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl469 hu
    let p1 := fun hu => cl493 hu
    let p2 := fun hu => cl489 hu
    let p3 := fun hu => cl498 hu a1
    let p4 := of_not_ne (fun hu => cl70 p2 hu p3)
    let p5 := fun hu => cl326 hu p4
    let p6 := of_not_ne (fun hu => cl66 a0 p5 hu)
    let p7 := fun hu => cl312 hu p6
    let p8 := of_not_ne (fun hu => cl62 hu p0 p7)
    let p9 := fun hu => cl313 p8 hu
    let p10 := fun hu => cl442 hu p0 p1 p9
    let p11 := fun hu => cl422 hu
    let p12 := fun hu => cl173 hu p4
    let p13 := of_not_ne (fun hu => cl6 p11 p12 hu)
    let p14 := fun hu => cl171 p13 hu
    let p15 := fun hu => cl438 hu p10 p14
    let p16 := fun hu => cl488 hu
    let p17 := of_not_ne (fun hu => cl26 p16 hu p14)
    let p18 := fun hu => cl227 p17 hu
    let p19 := of_not_ne (fun hu => cl90 p15 p18 hu)
    let p20 := fun hu => cl425 hu
    let p21 := fun hu => cl431 hu
    let p22 := fun hu => cl335 p4 hu
    let p23 := of_not_ne (fun hu => cl126 p21 p22 hu)
    let p24 := fun hu => cl273 hu p23
    let p25 := of_not_ne (fun hu => cl42 hu p20 p24)
    let p26 := fun hu => cl160 hu p25
    let p27 := fun hu => cl278 hu p4
    let p28 := of_not_ne (fun hu => cl495 p3 hu a0 a1)
    let p29 := fun hu => cl282 hu p28
    let p30 := of_not_ne (fun hu => cl50 hu p27 p29)
    let p31 := fun hu => cl214 hu p30
    let p32 := of_not_ne (fun hu => cl486 hu)
    let p33 := of_not_ne (fun hu => cl462 p32 p3 hu)
    let p34 := fun hu => cl17 p33 hu
    let p35 := fun hu => cl455 hu p34
    let p36 := fun hu => cl191 p33 hu
    let p37 := of_not_ne (fun hu => cl34 p35 p36 hu)
    let p38 := fun hu => cl213 hu p37
    let p39 := of_not_ne (fun hu => cl22 p31 hu p38)
    let p40 := fun hu => cl158 hu p39
    let p41 := of_not_ne (fun hu => cl2 p26 p40 hu)
    let p42 := fun hu => cl156 p41 hu
    cl440 p19 p42 p10 a1
  have cl500 : col 28 ≠ 1 → col 11 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl488 hu
    let p1 := fun hu => cl422 hu
    let p2 := fun hu => cl489 hu
    let p3 := fun hu => cl498 hu a1
    let p4 := of_not_ne (fun hu => cl70 p2 hu p3)
    let p5 := fun hu => cl173 hu p4
    let p6 := of_not_ne (fun hu => cl6 p1 p5 hu)
    let p7 := fun hu => cl171 p6 hu
    let p8 := of_not_ne (fun hu => cl26 p0 hu p7)
    let p9 := fun hu => cl438 hu a0 p7
    let p10 := of_not_ne (fun hu => cl499 hu a1)
    let p11 := fun hu => cl310 hu p10
    let p12 := fun hu => cl469 hu
    let p13 := of_not_ne (fun hu => cl62 p11 p12 hu)
    let p14 := fun hu => cl207 hu p13
    let p15 := fun hu => cl440 hu p14 a0 a1
    let p16 := of_not_ne (fun hu => cl90 p9 hu p15)
    cl227 p8 p16
  have cl501 : col 11 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl500 hu a0)
    let p1 := fun hu => cl469 hu
    let p2 := fun hu => cl493 hu
    let p3 := of_not_ne (fun hu => cl442 p0 p1 p2 hu)
    let p4 := fun hu => cl427 hu
    let p5 := fun hu => cl117 p0 hu
    let p6 := fun hu => cl359 hu p0
    let p7 := fun hu => cl458 hu p5 p6
    let p8 := of_not_ne (fun hu => cl82 hu p4 p7)
    cl355 p3 p8
  have cl504 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl178 a0 hu
    cl501 p0
  have cl506 : col 10 = 0 → False := fun a0 =>
    let p0 := fun hu => cl262 a0 hu
    cl501 p0
  have cl507 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl274 hu a0
    cl501 p0
  have cl508 : col 33 = 0 → False := fun a0 =>
    let p0 := fun hu => cl479 hu a0
    cl501 p0
  have cl509 : col 16 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl492 hu a0
    cl499 a0 p0
  have cl510 : col 2 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl504 hu
    let p1 := fun hu => cl423 hu
    cl10 p0 p1 a0
  have cl511 : col 10 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl506 hu
    let p1 := fun hu => cl425 hu
    cl42 p0 p1 a0
  have cl512 : col 33 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl508 hu
    let p1 := fun hu => cl493 hu
    cl134 p0 a0 p1
  have cl516 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl328 hu a0
    let p1 := fun hu => cl492 hu p0
    cl499 p0 p1
  have cl518 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl189 hu a0
    cl510 p0
  have cl521 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl246 a0 hu
    cl511 p0
  have cl525 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl251 a0 hu
    cl512 p0
  have cl529 : col 32 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl516 hu
    let p1 := fun hu => cl518 hu
    cl130 p0 a0 p1
  have cl531 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl525 hu
    let p1 := fun hu => cl521 hu
    cl34 a0 p0 p1
  have cl540 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl380 a0 hu
    cl529 p0
  have cl549 : col 22 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl507 hu
    let p1 := fun hu => cl540 hu
    cl90 p0 p1 a0
  have cl551 : col 3 = 1 → False := fun a0 =>
    let p0 := fun hu => cl17 a0 hu
    let p1 := fun hu => cl455 hu p0
    cl531 p1
  have cl557 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl228 a0 hu
    cl549 p0
  have cl560 : False := 
    let p0 := of_not_ne (fun hu => cl509 hu)
    let p1 := fun hu => cl557 hu
    let p2 := fun hu => cl551 hu
    cl461 p0 p1 p2
  exact cl560
