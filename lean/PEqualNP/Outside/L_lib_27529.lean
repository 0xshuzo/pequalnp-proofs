import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27529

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

end PEqualNP.Outside.L_lib_27529

open PEqualNP.Outside.L_lib_27529 in
theorem PEqualNP.Outside.L_lib_27529 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 19), (0, 25), (0, 26), (1, 19), (1, 23), (1, 26), (1, 36), (2, 15), (2, 24), (2, 32), (2, 36), (3, 10), (3, 22), (4, 22), (4, 26), (4, 42), (5, 6), (5, 21), (5, 22), (5, 35), (5, 43), (6, 10), (6, 20), (6, 25), (7, 11), (7, 13), (7, 16), (7, 38), (8, 10), (8, 26), (8, 40), (9, 13), (9, 17), (9, 41), (10, 15), (10, 17), (11, 30), (11, 33), (11, 39), (12, 21), (12, 26), (12, 32), (12, 35), (13, 34), (13, 39), (14, 26), (14, 32), (14, 36), (15, 20), (15, 40), (16, 17), (16, 34), (17, 23), (17, 26), (17, 33), (17, 38), (17, 39), (18, 21), (18, 22), (18, 26), (19, 29), (19, 43), (20, 21), (20, 32), (22, 37), (23, 30), (23, 41), (24, 29), (24, 40), (24, 42), (25, 31), (25, 43), (26, 27), (27, 40), (27, 42), (28, 30), (28, 31), (28, 33), (28, 41), (29, 36), (29, 37), (30, 38), (31, 34), (34, 41), (37, 42), (37, 43)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 17) (col0 26) (col0 n)
  have h : ∀ e ∈ [(0, 19), (0, 25), (0, 26), (1, 19), (1, 23), (1, 26), (1, 36), (2, 15), (2, 24), (2, 32), (2, 36), (3, 10), (3, 22), (4, 22), (4, 26), (4, 42), (5, 6), (5, 21), (5, 22), (5, 35), (5, 43), (6, 10), (6, 20), (6, 25), (7, 11), (7, 13), (7, 16), (7, 38), (8, 10), (8, 26), (8, 40), (9, 13), (9, 17), (9, 41), (10, 15), (10, 17), (11, 30), (11, 33), (11, 39), (12, 21), (12, 26), (12, 32), (12, 35), (13, 34), (13, 39), (14, 26), (14, 32), (14, 36), (15, 20), (15, 40), (16, 17), (16, 34), (17, 23), (17, 26), (17, 33), (17, 38), (17, 39), (18, 21), (18, 22), (18, 26), (19, 29), (19, 43), (20, 21), (20, 32), (22, 37), (23, 30), (23, 41), (24, 29), (24, 40), (24, 42), (25, 31), (25, 43), (26, 27), (27, 40), (27, 42), (28, 30), (28, 31), (28, 33), (28, 41), (29, 36), (29, 37), (30, 38), (31, 34), (34, 41), (37, 42), (37, 43)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 17) (col0 26) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 17 = 0 := perm_left (col0 17) (col0 26)
  have cv0 : col 26 = 1 := perm_right (col0 17) (col0 26) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e13, h⟩ := peel h
  have ⟨e14, h⟩ := peel h
  have ⟨e15, h⟩ := peel h
  have ⟨e16, h⟩ := peel h
  have ⟨e17, h⟩ := peel h
  have ⟨e18, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have e85 := (peel h).1
  have cl0 : col 17 ≠ 0 → False := fun h => h cu0
  have cl1 : col 26 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl25 : col 5 = 1 → col 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl88 : col 21 = 0 → col 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl92 : col 22 = 0 → col 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl151 : col 37 = 0 → col 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl152 : col 37 = 0 → col 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl174 : col 43 ≠ 0 → col 43 ≠ 1 → col 43 ≠ 2 → False := fun h0 h1 h2 => fc (col 43) h0 h1 h2
  have cl178 : col 0 = 0 → col 19 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl183 : col 0 = 2 → col 25 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl185 : col 0 = 1 → col 26 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl187 : col 1 = 0 → col 19 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl189 : col 1 = 2 → col 19 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl194 : col 1 = 1 → col 26 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl196 : col 1 = 0 → col 36 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl198 : col 1 = 2 → col 36 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl199 : col 2 = 0 → col 15 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl200 : col 2 = 1 → col 15 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl201 : col 2 = 2 → col 15 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl202 : col 2 = 0 → col 24 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl203 : col 2 = 1 → col 24 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl204 : col 2 = 2 → col 24 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl205 : col 2 = 0 → col 32 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl206 : col 2 = 1 → col 32 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl207 : col 2 = 2 → col 32 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl208 : col 2 = 0 → col 36 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl209 : col 2 = 1 → col 36 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl210 : col 2 = 2 → col 36 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl217 : col 4 = 0 → col 22 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl219 : col 4 = 2 → col 22 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl221 : col 4 = 1 → col 26 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl223 : col 4 = 0 → col 42 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl225 : col 4 = 2 → col 42 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl226 : col 5 = 0 → col 6 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl227 : col 5 = 1 → col 6 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl228 : col 5 = 2 → col 6 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl229 : col 5 = 0 → col 21 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl230 : col 5 = 1 → col 21 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl231 : col 5 = 2 → col 21 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl232 : col 5 = 0 → col 22 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl233 : col 5 = 1 → col 22 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl234 : col 5 = 2 → col 22 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl238 : col 5 = 0 → col 43 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl239 : col 5 = 1 → col 43 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl240 : col 5 = 2 → col 43 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl242 : col 6 = 1 → col 10 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl243 : col 6 = 2 → col 10 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl244 : col 6 = 0 → col 20 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl245 : col 6 = 1 → col 20 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl246 : col 6 = 2 → col 20 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl248 : col 6 = 1 → col 25 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl249 : col 6 = 2 → col 25 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl250 : col 7 = 0 → col 11 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl251 : col 7 = 1 → col 11 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl252 : col 7 = 2 → col 11 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl253 : col 7 = 0 → col 13 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl254 : col 7 = 1 → col 13 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl255 : col 7 = 2 → col 13 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl257 : col 7 = 1 → col 16 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl258 : col 7 = 2 → col 16 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl260 : col 7 = 1 → col 38 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl261 : col 7 = 2 → col 38 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl264 : col 8 = 2 → col 10 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl266 : col 8 = 1 → col 26 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl268 : col 8 = 0 → col 40 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl272 : col 9 = 1 → col 13 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl273 : col 9 = 2 → col 13 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl274 : col 9 = 0 → col 17 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl278 : col 9 = 1 → col 41 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl279 : col 9 = 2 → col 41 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl281 : col 10 = 1 → col 15 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl282 : col 10 = 2 → col 15 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl283 : col 10 = 0 → col 17 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl286 : col 11 = 0 → col 30 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl287 : col 11 = 1 → col 30 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl288 : col 11 = 2 → col 30 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl290 : col 11 = 1 → col 33 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl291 : col 11 = 2 → col 33 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl293 : col 11 = 1 → col 39 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl294 : col 11 = 2 → col 39 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl295 : col 12 = 0 → col 21 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl297 : col 12 = 2 → col 21 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl299 : col 12 = 1 → col 26 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl301 : col 12 = 0 → col 32 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl303 : col 12 = 2 → col 32 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl307 : col 13 = 0 → col 34 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl308 : col 13 = 1 → col 34 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl309 : col 13 = 2 → col 34 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl311 : col 13 = 1 → col 39 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl312 : col 13 = 2 → col 39 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl314 : col 14 = 1 → col 26 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl316 : col 14 = 0 → col 32 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl318 : col 14 = 2 → col 32 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl319 : col 14 = 0 → col 36 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl321 : col 14 = 2 → col 36 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl322 : col 15 = 0 → col 20 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl323 : col 15 = 1 → col 20 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl324 : col 15 = 2 → col 20 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl325 : col 15 = 0 → col 40 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl326 : col 15 = 1 → col 40 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl327 : col 15 = 2 → col 40 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl328 : col 16 = 0 → col 17 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl332 : col 16 = 1 → col 34 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl333 : col 16 = 2 → col 34 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl334 : col 17 = 0 → col 23 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl340 : col 17 = 0 → col 33 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl343 : col 17 = 0 → col 38 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl346 : col 17 = 0 → col 39 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl349 : col 18 = 0 → col 21 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl351 : col 18 = 2 → col 21 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl352 : col 18 = 0 → col 22 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl354 : col 18 = 2 → col 22 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl356 : col 18 = 1 → col 26 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl359 : col 19 = 1 → col 29 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl360 : col 19 = 2 → col 29 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl361 : col 19 = 0 → col 43 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl362 : col 19 = 1 → col 43 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl363 : col 19 = 2 → col 43 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl364 : col 20 = 0 → col 21 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl365 : col 20 = 1 → col 21 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl366 : col 20 = 2 → col 21 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl367 : col 20 = 0 → col 32 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl368 : col 20 = 1 → col 32 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl369 : col 20 = 2 → col 32 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl370 : col 22 = 0 → col 37 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl371 : col 22 = 1 → col 37 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl372 : col 22 = 2 → col 37 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl374 : col 23 = 1 → col 30 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl375 : col 23 = 2 → col 30 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl377 : col 23 = 1 → col 41 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl378 : col 23 = 2 → col 41 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl379 : col 24 = 0 → col 29 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl380 : col 24 = 1 → col 29 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl381 : col 24 = 2 → col 29 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl383 : col 24 = 1 → col 40 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl384 : col 24 = 2 → col 40 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl385 : col 24 = 0 → col 42 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl386 : col 24 = 1 → col 42 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl387 : col 24 = 2 → col 42 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl388 : col 25 = 0 → col 31 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl392 : col 25 = 1 → col 43 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl393 : col 25 = 2 → col 43 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl395 : col 26 = 1 → col 27 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl397 : col 27 = 0 → col 40 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl399 : col 27 = 2 → col 40 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl400 : col 27 = 0 → col 42 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl402 : col 27 = 2 → col 42 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl403 : col 28 = 0 → col 30 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl404 : col 28 = 1 → col 30 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl405 : col 28 = 2 → col 30 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl407 : col 28 = 1 → col 31 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl408 : col 28 = 2 → col 31 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl410 : col 28 = 1 → col 33 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl411 : col 28 = 2 → col 33 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl412 : col 28 = 0 → col 41 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl413 : col 28 = 1 → col 41 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl414 : col 28 = 2 → col 41 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl415 : col 29 = 0 → col 36 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl416 : col 29 = 1 → col 36 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl417 : col 29 = 2 → col 36 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl418 : col 29 = 0 → col 37 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl419 : col 29 = 1 → col 37 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl420 : col 29 = 2 → col 37 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl422 : col 30 = 1 → col 38 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl423 : col 30 = 2 → col 38 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl425 : col 31 = 1 → col 34 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl426 : col 31 = 2 → col 34 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl427 : col 34 = 0 → col 41 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl428 : col 34 = 1 → col 41 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl429 : col 34 = 2 → col 41 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl430 : col 37 = 0 → col 42 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl431 : col 37 = 1 → col 42 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl432 : col 37 = 2 → col 42 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl433 : col 37 = 0 → col 43 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl434 : col 37 = 1 → col 43 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl435 : col 37 = 2 → col 43 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl440 : col 0 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl185 a0 p0
  have cl441 : col 1 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl194 a0 p0
  have cl442 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl221 a0 p0
  have cl443 : col 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl266 a0 p0
  have cl444 : col 9 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl274 a0 p0
  have cl445 : col 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl283 a0 p0
  have cl446 : col 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl299 a0 p0
  have cl447 : col 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl314 a0 p0
  have cl448 : col 16 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl328 a0 p0
  have cl449 : col 23 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl334 p0 a0
  have cl450 : col 33 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl340 p0 a0
  have cl451 : col 38 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl343 p0 a0
  have cl452 : col 39 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl346 p0 a0
  have cl453 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl356 a0 p0
  have cl454 : col 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl395 p0 a0
  have cl455 : col 39 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl279 hu a1
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl272 p2 hu
    let p4 := fun hu => cl312 hu a0
    let p5 := of_not_ne (fun hu => cl54 hu p3 p4)
    let p6 := fun hu => cl253 hu p5
    let p7 := fun hu => cl448 hu
    let p8 := fun hu => cl307 p5 hu
    let p9 := fun hu => cl429 hu a1
    let p10 := of_not_ne (fun hu => cl138 p8 hu p9)
    let p11 := fun hu => cl332 hu p10
    let p12 := of_not_ne (fun hu => cl66 p7 p11 hu)
    let p13 := fun hu => cl258 hu p12
    let p14 := of_not_ne (fun hu => cl30 p6 hu p13)
    let p15 := fun hu => cl251 p14 hu
    let p16 := fun hu => cl294 hu a0
    let p17 := of_not_ne (fun hu => cl46 hu p15 p16)
    let p18 := fun hu => cl286 p17 hu
    let p19 := fun hu => cl449 hu
    let p20 := fun hu => cl378 hu a1
    let p21 := of_not_ne (fun hu => cl94 p19 hu p20)
    let p22 := fun hu => cl374 p21 hu
    let p23 := fun hu => cl451 hu
    let p24 := fun hu => cl260 p14 hu
    let p25 := of_not_ne (fun hu => cl154 p23 p24 hu)
    let p26 := fun hu => cl423 hu p25
    cl122 p18 p22 p26
  have cl456 : col 30 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl286 hu a0
    let p1 := fun hu => cl452 hu
    let p2 := fun hu => cl455 hu a1
    let p3 := of_not_ne (fun hu => cl158 p1 hu p2)
    let p4 := fun hu => cl293 hu p3
    let p5 := of_not_ne (fun hu => cl46 p0 p4 hu)
    let p6 := fun hu => cl450 hu
    let p7 := fun hu => cl403 hu a0
    let p8 := fun hu => cl414 hu a1
    let p9 := of_not_ne (fun hu => cl114 p7 hu p8)
    let p10 := fun hu => cl410 p9 hu
    let p11 := of_not_ne (fun hu => cl134 p6 p10 hu)
    cl291 p5 p11
  have cl457 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl279 hu a0
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl272 p2 hu
    let p4 := fun hu => cl452 hu
    let p5 := fun hu => cl455 hu a0
    let p6 := of_not_ne (fun hu => cl158 p4 hu p5)
    let p7 := fun hu => cl293 hu p6
    let p8 := fun hu => cl456 hu a0
    let p9 := fun hu => cl449 hu
    let p10 := fun hu => cl378 hu a0
    let p11 := of_not_ne (fun hu => cl94 p9 hu p10)
    let p12 := fun hu => cl374 p11 hu
    let p13 := of_not_ne (fun hu => cl122 p8 p12 hu)
    let p14 := fun hu => cl288 hu p13
    let p15 := of_not_ne (fun hu => cl46 hu p7 p14)
    let p16 := fun hu => cl250 hu p15
    let p17 := fun hu => cl451 hu
    let p18 := fun hu => cl423 p13 hu
    let p19 := of_not_ne (fun hu => cl154 p17 hu p18)
    let p20 := fun hu => cl260 hu p19
    let p21 := of_not_ne (fun hu => cl30 p16 p20 hu)
    let p22 := fun hu => cl255 p21 hu
    let p23 := of_not_ne (fun hu => cl54 hu p3 p22)
    let p24 := fun hu => cl307 p23 hu
    let p25 := fun hu => cl448 hu
    let p26 := fun hu => cl258 p21 hu
    let p27 := of_not_ne (fun hu => cl66 p25 hu p26)
    let p28 := fun hu => cl332 p27 hu
    let p29 := fun hu => cl429 hu a0
    cl138 p24 p28 p29
  have cl458 : col 15 = 1 → col 21 ≠ 0 → col 6 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl281 hu a0
    let p2 := of_not_ne (fun hu => cl42 p0 p1 hu)
    let p3 := fun hu => cl243 hu p2
    let p4 := of_not_ne (fun hu => cl26 hu a2 p3)
    let p5 := fun hu => cl226 hu p4
    let p6 := of_not_ne (fun hu => cl22 p5 hu a3)
    let p7 := fun hu => cl230 p6 hu
    let p8 := fun hu => cl244 p4 hu
    let p9 := fun hu => cl323 a0 hu
    let p10 := of_not_ne (fun hu => cl82 p8 p9 hu)
    let p11 := fun hu => cl366 p10 hu
    cl86 a1 p7 p11
  have cl459 : col 21 = 1 → col 20 ≠ 0 → col 6 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl230 hu a0
    let p1 := of_not_ne (fun hu => cl22 hu p0 a3)
    let p2 := fun hu => cl226 p1 hu
    let p3 := fun hu => cl365 hu a0
    let p4 := of_not_ne (fun hu => cl82 a1 p3 hu)
    let p5 := fun hu => cl246 hu p4
    cl26 p2 a2 p5
  have cl460 : col 37 = 1 → col 15 ≠ 2 → col 6 ≠ 1 → col 42 = 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl453 hu
    let p1 := fun hu => cl442 hu
    let p2 := fun hu => cl225 hu a3
    let p3 := of_not_ne (fun hu => cl18 hu p1 p2)
    let p4 := fun hu => cl217 p3 hu
    let p5 := fun hu => cl371 hu a0
    let p6 := of_not_ne (fun hu => cl90 p4 p5 hu)
    let p7 := fun hu => cl354 hu p6
    let p8 := of_not_ne (fun hu => cl74 hu p0 p7)
    let p9 := fun hu => cl349 p8 hu
    let p10 := fun hu => cl458 hu p9 a2 a4
    let p11 := of_not_ne (fun hu => cl62 hu p10 a1)
    let p12 := fun hu => cl199 hu p11
    let p13 := fun hu => cl446 hu
    let p14 := fun hu => cl322 p11 hu
    let p15 := fun hu => cl459 hu p14 a2 a4
    let p16 := of_not_ne (fun hu => cl86 p9 p15 hu)
    let p17 := fun hu => cl297 hu p16
    let p18 := of_not_ne (fun hu => cl50 hu p13 p17)
    let p19 := fun hu => cl301 p18 hu
    let p20 := fun hu => cl366 hu p16
    let p21 := of_not_ne (fun hu => cl82 p14 hu p20)
    let p22 := fun hu => cl368 p21 hu
    let p23 := of_not_ne (fun hu => cl130 p19 p22 hu)
    let p24 := fun hu => cl207 hu p23
    let p25 := of_not_ne (fun hu => cl10 p12 hu p24)
    let p26 := fun hu => cl203 p25 hu
    let p27 := fun hu => cl387 hu a3
    let p28 := of_not_ne (fun hu => cl98 hu p26 p27)
    let p29 := fun hu => cl379 p28 hu
    let p30 := fun hu => cl419 hu a0
    let p31 := fun hu => cl447 hu
    let p32 := fun hu => cl318 hu p23
    let p33 := of_not_ne (fun hu => cl58 hu p31 p32)
    let p34 := fun hu => cl319 p33 hu
    let p35 := fun hu => cl209 p25 hu
    let p36 := of_not_ne (fun hu => cl146 p34 p35 hu)
    let p37 := fun hu => cl417 hu p36
    cl118 p29 p30 p37
  have cl461 : col 36 = 2 → col 29 ≠ 0 → col 19 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl198 hu a0
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl187 p2 hu
    let p4 := fun hu => cl417 hu a0
    let p5 := of_not_ne (fun hu => cl118 a1 hu p4)
    let p6 := fun hu => cl359 hu p5
    cl78 p3 p6 a2
  have cl462 : col 21 = 2 → col 32 ≠ 2 → col 15 ≠ 2 → col 6 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl88 hu a0
    let p1 := fun hu => cl458 hu p0 a3 a4
    let p2 := of_not_ne (fun hu => cl62 hu p1 a2)
    let p3 := fun hu => cl322 p2 hu
    let p4 := fun hu => cl366 hu a0
    let p5 := of_not_ne (fun hu => cl82 p3 hu p4)
    let p6 := fun hu => cl446 hu
    let p7 := fun hu => cl297 hu a0
    let p8 := of_not_ne (fun hu => cl50 hu p6 p7)
    let p9 := fun hu => cl301 p8 hu
    let p10 := of_not_ne (fun hu => cl130 p9 hu a1)
    cl368 p5 p10
  have cl463 : col 21 ≠ 0 → col 21 ≠ 2 → col 15 ≠ 2 → col 6 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl458 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl62 hu p0 a2)
    let p2 := of_not_ne (fun hu => cl86 a0 hu a1)
    let p3 := of_not_ne (fun hu => cl459 p2 hu a3 a4)
    cl322 p1 p3
  have cl464 : col 21 = 0 → col 22 ≠ 0 → col 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl229 hu a0
    let p1 := of_not_ne (fun hu => cl22 p0 hu a2)
    let p2 := fun hu => cl233 p1 hu
    let p3 := fun hu => cl349 hu a0
    let p4 := fun hu => cl453 hu
    let p5 := of_not_ne (fun hu => cl74 p3 p4 hu)
    let p6 := fun hu => cl354 p5 hu
    cl90 a1 p2 p6
  have cl465 : col 15 ≠ 2 → col 6 ≠ 1 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl447 hu
    let p1 := fun hu => cl442 hu
    let p2 := fun hu => cl225 hu a2
    let p3 := of_not_ne (fun hu => cl18 hu p1 p2)
    let p4 := fun hu => cl217 p3 hu
    let p5 := fun hu => cl240 hu a3
    let p6 := fun hu => cl464 hu p4 p5
    let p7 := of_not_ne (fun hu => cl463 p6 hu a0 a1 p5)
    let p8 := of_not_ne (fun hu => cl462 p7 hu a0 a1 p5)
    let p9 := fun hu => cl318 hu p8
    let p10 := of_not_ne (fun hu => cl58 hu p0 p9)
    let p11 := fun hu => cl319 p10 hu
    let p12 := fun hu => cl458 hu p6 a1 p5
    let p13 := of_not_ne (fun hu => cl62 hu p12 a0)
    let p14 := fun hu => cl199 hu p13
    let p15 := fun hu => cl207 hu p8
    let p16 := of_not_ne (fun hu => cl10 p14 hu p15)
    let p17 := fun hu => cl209 p16 hu
    let p18 := fun hu => cl460 hu a0 a1 a2 p5
    let p19 := fun hu => cl432 hu a2
    let p20 := of_not_ne (fun hu => cl150 hu p18 p19)
    let p21 := fun hu => cl418 hu p20
    let p22 := fun hu => cl363 hu a3
    let p23 := fun hu => cl461 hu p21 p22
    cl146 p11 p17 p23
  have cl466 : col 6 ≠ 1 → col 42 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl454 hu
    let p1 := fun hu => cl402 hu a1
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl397 p2 hu
    let p4 := of_not_ne (fun hu => cl465 hu a0 a1 a2)
    let p5 := fun hu => cl327 p4 hu
    let p6 := of_not_ne (fun hu => cl162 p3 hu p5)
    let p7 := fun hu => cl383 hu p6
    let p8 := fun hu => cl387 hu a1
    let p9 := of_not_ne (fun hu => cl98 hu p7 p8)
    let p10 := fun hu => cl202 hu p9
    let p11 := fun hu => cl201 hu p4
    let p12 := of_not_ne (fun hu => cl10 p10 hu p11)
    let p13 := fun hu => cl206 p12 hu
    let p14 := fun hu => cl209 p12 hu
    let p15 := fun hu => cl379 p9 hu
    let p16 := fun hu => cl363 hu a2
    let p17 := fun hu => cl461 hu p15 p16
    let p18 := of_not_ne (fun hu => cl146 hu p14 p17)
    let p19 := fun hu => cl319 hu p18
    let p20 := fun hu => cl447 hu
    let p21 := of_not_ne (fun hu => cl58 p19 p20 hu)
    let p22 := fun hu => cl318 p21 hu
    let p23 := of_not_ne (fun hu => cl130 hu p13 p22)
    let p24 := fun hu => cl301 hu p23
    let p25 := fun hu => cl446 hu
    let p26 := of_not_ne (fun hu => cl50 p24 p25 hu)
    let p27 := fun hu => cl442 hu
    let p28 := fun hu => cl225 hu a1
    let p29 := of_not_ne (fun hu => cl18 hu p27 p28)
    let p30 := fun hu => cl217 p29 hu
    let p31 := fun hu => cl240 hu a2
    let p32 := fun hu => cl464 hu p30 p31
    let p33 := fun hu => cl367 hu p23
    let p34 := fun hu => cl459 hu p33 a0 p31
    let p35 := of_not_ne (fun hu => cl86 p32 p34 hu)
    cl297 p26 p35
  have cl467 : col 30 = 2 → col 31 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl452 hu
    let p1 := fun hu => cl451 hu
    let p2 := fun hu => cl423 a0 hu
    let p3 := of_not_ne (fun hu => cl154 p1 hu p2)
    let p4 := fun hu => cl260 hu p3
    let p5 := fun hu => cl448 hu
    let p6 := fun hu => cl449 hu
    let p7 := fun hu => cl375 hu a0
    let p8 := of_not_ne (fun hu => cl94 p6 hu p7)
    let p9 := fun hu => cl377 p8 hu
    let p10 := fun hu => cl457 hu
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl427 hu p11
    let p13 := fun hu => cl412 hu p11
    let p14 := fun hu => cl405 hu a0
    let p15 := of_not_ne (fun hu => cl114 p13 hu p14)
    let p16 := fun hu => cl407 p15 hu
    let p17 := of_not_ne (fun hu => cl126 a1 p16 hu)
    let p18 := fun hu => cl426 p17 hu
    let p19 := of_not_ne (fun hu => cl138 p12 hu p18)
    let p20 := fun hu => cl332 hu p19
    let p21 := of_not_ne (fun hu => cl66 p5 p20 hu)
    let p22 := fun hu => cl258 hu p21
    let p23 := of_not_ne (fun hu => cl30 hu p4 p22)
    let p24 := fun hu => cl250 p23 hu
    let p25 := fun hu => cl288 hu a0
    let p26 := of_not_ne (fun hu => cl46 p24 hu p25)
    let p27 := fun hu => cl293 p26 hu
    let p28 := fun hu => cl253 p23 hu
    let p29 := fun hu => cl308 hu p19
    let p30 := of_not_ne (fun hu => cl54 p28 p29 hu)
    let p31 := fun hu => cl312 p30 hu
    cl158 p0 p27 p31
  have cl468 : col 11 = 1 → col 31 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl287 a0 hu
    let p1 := fun hu => cl467 hu a1
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl403 hu p2
    let p4 := fun hu => cl450 hu
    let p5 := fun hu => cl290 a0 hu
    let p6 := of_not_ne (fun hu => cl134 p4 p5 hu)
    let p7 := fun hu => cl411 hu p6
    let p8 := of_not_ne (fun hu => cl114 p3 hu p7)
    let p9 := fun hu => cl413 p8 hu
    let p10 := fun hu => cl457 hu
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl427 hu p11
    let p13 := fun hu => cl407 p8 hu
    let p14 := of_not_ne (fun hu => cl126 a1 p13 hu)
    let p15 := fun hu => cl426 p14 hu
    let p16 := of_not_ne (fun hu => cl138 p12 hu p15)
    let p17 := fun hu => cl308 hu p16
    let p18 := fun hu => cl452 hu
    let p19 := fun hu => cl293 a0 hu
    let p20 := of_not_ne (fun hu => cl158 p18 p19 hu)
    let p21 := fun hu => cl312 hu p20
    let p22 := of_not_ne (fun hu => cl54 hu p17 p21)
    let p23 := fun hu => cl253 hu p22
    let p24 := fun hu => cl251 hu a0
    let p25 := fun hu => cl448 hu
    let p26 := fun hu => cl332 hu p16
    let p27 := of_not_ne (fun hu => cl66 p25 p26 hu)
    let p28 := fun hu => cl258 hu p27
    cl30 p23 p24 p28
  have cl469 : col 41 = 1 → col 7 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl254 a1 hu
    let p1 := fun hu => cl444 hu
    let p2 := fun hu => cl278 hu a0
    let p3 := of_not_ne (fun hu => cl38 p1 p2 hu)
    let p4 := fun hu => cl273 p3 hu
    let p5 := of_not_ne (fun hu => cl54 hu p0 p4)
    let p6 := fun hu => cl428 hu a0
    let p7 := fun hu => cl448 hu
    let p8 := fun hu => cl257 a1 hu
    let p9 := of_not_ne (fun hu => cl66 p7 p8 hu)
    let p10 := fun hu => cl333 p9 hu
    let p11 := of_not_ne (fun hu => cl138 hu p6 p10)
    cl307 p5 p11
  have cl470 : col 11 = 0 → col 31 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl250 hu a0
    let p1 := fun hu => cl451 hu
    let p2 := fun hu => cl286 a0 hu
    let p3 := fun hu => cl467 hu a1
    let p4 := of_not_ne (fun hu => cl122 p2 hu p3)
    let p5 := fun hu => cl422 p4 hu
    let p6 := of_not_ne (fun hu => cl154 p1 p5 hu)
    let p7 := fun hu => cl261 hu p6
    let p8 := of_not_ne (fun hu => cl30 p0 hu p7)
    let p9 := fun hu => cl469 hu p8
    let p10 := fun hu => cl457 hu
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl427 hu p11
    let p13 := fun hu => cl448 hu
    let p14 := fun hu => cl257 p8 hu
    let p15 := of_not_ne (fun hu => cl66 p13 p14 hu)
    let p16 := fun hu => cl333 p15 hu
    let p17 := of_not_ne (fun hu => cl138 p12 hu p16)
    let p18 := fun hu => cl425 hu p17
    let p19 := fun hu => cl412 hu p11
    let p20 := fun hu => cl404 hu p4
    let p21 := of_not_ne (fun hu => cl114 p19 p20 hu)
    let p22 := fun hu => cl408 p21 hu
    cl126 a1 p18 p22
  have cl471 : col 34 = 1 → col 31 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl428 a0 hu
    let p1 := fun hu => cl457 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl412 hu p2
    let p4 := fun hu => cl425 hu a0
    let p5 := of_not_ne (fun hu => cl126 a1 p4 hu)
    let p6 := fun hu => cl408 hu p5
    let p7 := of_not_ne (fun hu => cl114 p3 hu p6)
    let p8 := fun hu => cl450 hu
    let p9 := fun hu => cl470 hu a1
    let p10 := fun hu => cl468 hu a1
    let p11 := of_not_ne (fun hu => cl46 p9 p10 hu)
    let p12 := fun hu => cl291 p11 hu
    let p13 := of_not_ne (fun hu => cl134 p8 hu p12)
    cl410 p7 p13
  have cl472 : col 34 = 0 → col 13 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl427 a0 hu
    let p2 := fun hu => cl457 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl278 hu p3
    let p5 := fun hu => cl307 hu a0
    let p6 := of_not_ne (fun hu => cl54 p5 a1 hu)
    let p7 := fun hu => cl273 hu p6
    cl38 p0 p4 p7
  have cl473 : col 31 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl452 hu
    let p1 := fun hu => cl470 hu a0
    let p2 := fun hu => cl468 hu a0
    let p3 := of_not_ne (fun hu => cl46 p1 p2 hu)
    let p4 := fun hu => cl294 p3 hu
    let p5 := of_not_ne (fun hu => cl158 p0 hu p4)
    let p6 := fun hu => cl311 hu p5
    let p7 := fun hu => cl472 hu p6
    let p8 := fun hu => cl471 hu a0
    let p9 := of_not_ne (fun hu => cl138 p7 p8 hu)
    let p10 := fun hu => cl309 hu p9
    let p11 := of_not_ne (fun hu => cl54 hu p6 p10)
    let p12 := fun hu => cl253 hu p11
    let p13 := fun hu => cl448 hu
    let p14 := fun hu => cl333 hu p9
    let p15 := of_not_ne (fun hu => cl66 p13 hu p14)
    let p16 := fun hu => cl257 hu p15
    let p17 := fun hu => cl252 hu p3
    cl30 p12 p16 p17
  have cl476 : col 25 = 0 → False := fun a0 =>
    let p0 := fun hu => cl388 a0 hu
    cl473 p0
  have cl481 : col 42 = 0 → col 22 ≠ 0 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl430 hu a0
    let p1 := of_not_ne (fun hu => cl150 p0 hu a2)
    let p2 := fun hu => cl371 hu p1
    let p3 := fun hu => cl223 hu a0
    let p4 := fun hu => cl442 hu
    let p5 := of_not_ne (fun hu => cl18 p3 p4 hu)
    let p6 := fun hu => cl219 p5 hu
    cl90 a1 p2 p6
  have cl482 : col 21 ≠ 0 → col 21 ≠ 2 → col 1 = 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl196 a2 hu
    let p1 := of_not_ne (fun hu => cl86 a0 hu a1)
    let p2 := fun hu => cl230 hu p1
    let p3 := fun hu => cl240 hu a3
    let p4 := of_not_ne (fun hu => cl22 hu p2 p3)
    let p5 := fun hu => cl232 p4 hu
    let p6 := fun hu => cl435 hu a3
    let p7 := fun hu => cl481 hu p5 p6
    let p8 := fun hu => cl476 hu
    let p9 := fun hu => cl393 hu a3
    let p10 := of_not_ne (fun hu => cl102 p8 hu p9)
    let p11 := fun hu => cl248 hu p10
    let p12 := fun hu => cl466 p11 hu a3
    let p13 := of_not_ne (fun hu => cl170 p7 hu p12)
    let p14 := fun hu => cl431 hu p13
    let p15 := of_not_ne (fun hu => cl150 hu p14 p6)
    let p16 := fun hu => cl418 hu p15
    let p17 := fun hu => cl363 hu a3
    let p18 := fun hu => cl461 hu p16 p17
    let p19 := of_not_ne (fun hu => cl146 p0 hu p18)
    let p20 := fun hu => cl209 hu p19
    let p21 := of_not_ne (fun hu => cl463 a0 a1 hu p11 p3)
    let p22 := fun hu => cl201 hu p21
    let p23 := of_not_ne (fun hu => cl10 hu p20 p22)
    let p24 := fun hu => cl386 hu p13
    let p25 := fun hu => cl187 a2 hu
    let p26 := of_not_ne (fun hu => cl78 p25 hu p17)
    let p27 := fun hu => cl359 p26 hu
    let p28 := of_not_ne (fun hu => cl118 p16 p27 hu)
    let p29 := fun hu => cl381 hu p28
    let p30 := of_not_ne (fun hu => cl98 hu p24 p29)
    cl202 p23 p30
  have cl483 : col 15 = 2 → col 21 = 0 → col 36 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl364 hu a1
    let p1 := fun hu => cl324 a0 hu
    let p2 := of_not_ne (fun hu => cl82 p0 hu p1)
    let p3 := fun hu => cl368 p2 hu
    let p4 := fun hu => cl295 hu a1
    let p5 := fun hu => cl446 hu
    let p6 := of_not_ne (fun hu => cl50 p4 p5 hu)
    let p7 := fun hu => cl303 p6 hu
    let p8 := of_not_ne (fun hu => cl130 hu p3 p7)
    let p9 := fun hu => cl205 hu p8
    let p10 := fun hu => cl201 hu a0
    let p11 := of_not_ne (fun hu => cl10 p9 hu p10)
    let p12 := fun hu => cl209 p11 hu
    let p13 := fun hu => cl316 hu p8
    let p14 := fun hu => cl447 hu
    let p15 := of_not_ne (fun hu => cl58 p13 p14 hu)
    let p16 := fun hu => cl321 p15 hu
    cl146 a2 p12 p16
  have cl484 : col 15 = 1 → col 40 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl326 a0 hu
    let p1 := of_not_ne (fun hu => cl162 hu p0 a1)
    let p2 := fun hu => cl268 hu p1
    let p3 := fun hu => cl443 hu
    let p4 := fun hu => cl445 hu
    let p5 := fun hu => cl281 hu a0
    let p6 := of_not_ne (fun hu => cl42 p4 p5 hu)
    let p7 := fun hu => cl264 hu p6
    cl34 p2 p3 p7
  have cl485 : col 21 = 0 → col 36 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl240 hu a2
    let p1 := of_not_ne (fun hu => cl464 a0 hu p0)
    let p2 := fun hu => cl370 p1 hu
    let p3 := fun hu => cl435 hu a2
    let p4 := of_not_ne (fun hu => cl150 p2 hu p3)
    let p5 := fun hu => cl431 p4 hu
    let p6 := fun hu => cl229 hu a0
    let p7 := of_not_ne (fun hu => cl22 p6 hu p0)
    let p8 := fun hu => cl227 p7 hu
    let p9 := fun hu => cl466 p8 hu a2
    let p10 := of_not_ne (fun hu => cl170 hu p5 p9)
    let p11 := fun hu => cl400 hu p10
    let p12 := fun hu => cl454 hu
    let p13 := of_not_ne (fun hu => cl110 p11 p12 hu)
    let p14 := fun hu => cl399 p13 hu
    let p15 := fun hu => cl484 hu p14
    let p16 := fun hu => cl483 hu a0 a1
    let p17 := of_not_ne (fun hu => cl62 hu p15 p16)
    let p18 := fun hu => cl199 hu p17
    let p19 := fun hu => cl385 hu p10
    let p20 := fun hu => cl325 p17 hu
    let p21 := of_not_ne (fun hu => cl162 p20 hu p14)
    let p22 := fun hu => cl383 hu p21
    let p23 := of_not_ne (fun hu => cl98 p19 p22 hu)
    let p24 := fun hu => cl204 hu p23
    let p25 := of_not_ne (fun hu => cl10 p18 hu p24)
    let p26 := fun hu => cl206 p25 hu
    let p27 := fun hu => cl295 hu a0
    let p28 := fun hu => cl446 hu
    let p29 := of_not_ne (fun hu => cl50 p27 p28 hu)
    let p30 := fun hu => cl303 p29 hu
    let p31 := of_not_ne (fun hu => cl130 hu p26 p30)
    let p32 := fun hu => cl316 hu p31
    let p33 := fun hu => cl447 hu
    let p34 := fun hu => cl209 p25 hu
    let p35 := of_not_ne (fun hu => cl146 a1 p34 hu)
    let p36 := fun hu => cl321 hu p35
    cl58 p32 p33 p36
  have cl486 : col 1 = 0 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl196 a0 hu
    let p1 := fun hu => cl485 hu p0 a1
    let p2 := of_not_ne (fun hu => cl482 p1 hu a0 a1)
    let p3 := fun hu => cl453 hu
    let p4 := fun hu => cl351 hu p2
    let p5 := of_not_ne (fun hu => cl74 hu p3 p4)
    let p6 := fun hu => cl352 p5 hu
    let p7 := fun hu => cl435 hu a1
    let p8 := fun hu => cl481 hu p6 p7
    let p9 := fun hu => cl476 hu
    let p10 := fun hu => cl393 hu a1
    let p11 := of_not_ne (fun hu => cl102 p9 hu p10)
    let p12 := fun hu => cl248 hu p11
    let p13 := fun hu => cl466 p12 hu a1
    let p14 := of_not_ne (fun hu => cl170 p8 hu p13)
    let p15 := fun hu => cl386 hu p14
    let p16 := fun hu => cl431 hu p14
    let p17 := of_not_ne (fun hu => cl150 hu p16 p7)
    let p18 := fun hu => cl418 hu p17
    let p19 := fun hu => cl187 a0 hu
    let p20 := fun hu => cl363 hu a1
    let p21 := of_not_ne (fun hu => cl78 p19 hu p20)
    let p22 := fun hu => cl359 p21 hu
    let p23 := of_not_ne (fun hu => cl118 p18 p22 hu)
    let p24 := fun hu => cl381 hu p23
    let p25 := of_not_ne (fun hu => cl98 hu p15 p24)
    let p26 := fun hu => cl202 hu p25
    let p27 := fun hu => cl461 hu p18 p20
    let p28 := of_not_ne (fun hu => cl146 p0 hu p27)
    let p29 := fun hu => cl209 hu p28
    let p30 := of_not_ne (fun hu => cl10 p26 p29 hu)
    let p31 := fun hu => cl207 p30 hu
    let p32 := fun hu => cl201 p30 hu
    let p33 := fun hu => cl240 hu a1
    cl462 p2 p31 p32 p12 p33
  have cl487 : col 21 = 2 → col 15 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl447 hu
    let p1 := fun hu => cl476 hu
    let p2 := fun hu => cl393 hu a2
    let p3 := of_not_ne (fun hu => cl102 p1 hu p2)
    let p4 := fun hu => cl248 hu p3
    let p5 := fun hu => cl231 hu a0
    let p6 := of_not_ne (fun hu => cl462 a0 hu a1 p4 p5)
    let p7 := fun hu => cl318 hu p6
    let p8 := of_not_ne (fun hu => cl58 hu p0 p7)
    let p9 := fun hu => cl319 p8 hu
    let p10 := fun hu => cl88 hu a0
    let p11 := fun hu => cl458 hu p10 p4 p5
    let p12 := of_not_ne (fun hu => cl62 hu p11 a1)
    let p13 := fun hu => cl199 hu p12
    let p14 := fun hu => cl207 hu p6
    let p15 := of_not_ne (fun hu => cl10 p13 hu p14)
    let p16 := fun hu => cl209 p15 hu
    let p17 := fun hu => cl486 hu a2
    let p18 := fun hu => cl441 hu
    let p19 := of_not_ne (fun hu => cl6 p17 p18 hu)
    let p20 := fun hu => cl198 p19 hu
    cl146 p9 p16 p20
  have cl488 : col 15 ≠ 2 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl487 hu a0 a1
    let p1 := fun hu => cl476 hu
    let p2 := fun hu => cl393 hu a1
    let p3 := of_not_ne (fun hu => cl102 p1 hu p2)
    let p4 := fun hu => cl248 hu p3
    let p5 := fun hu => cl240 hu a1
    let p6 := of_not_ne (fun hu => cl463 hu p0 a0 p4 p5)
    let p7 := of_not_ne (fun hu => cl464 p6 hu p5)
    let p8 := fun hu => cl370 p7 hu
    let p9 := fun hu => cl435 hu a1
    let p10 := of_not_ne (fun hu => cl150 p8 hu p9)
    let p11 := fun hu => cl431 p10 hu
    let p12 := fun hu => cl466 p4 hu a1
    let p13 := of_not_ne (fun hu => cl170 hu p11 p12)
    let p14 := fun hu => cl400 hu p13
    let p15 := fun hu => cl454 hu
    let p16 := of_not_ne (fun hu => cl110 p14 p15 hu)
    let p17 := fun hu => cl399 p16 hu
    let p18 := fun hu => cl484 hu p17
    let p19 := of_not_ne (fun hu => cl62 hu p18 a0)
    let p20 := fun hu => cl385 hu p13
    let p21 := of_not_ne (fun hu => cl485 p6 hu a1)
    let p22 := fun hu => cl415 hu p21
    let p23 := fun hu => cl419 hu p10
    let p24 := of_not_ne (fun hu => cl118 p22 p23 hu)
    let p25 := fun hu => cl381 hu p24
    let p26 := of_not_ne (fun hu => cl98 p20 hu p25)
    let p27 := fun hu => cl383 p26 hu
    let p28 := of_not_ne (fun hu => cl162 hu p27 p17)
    cl325 p19 p28
  have cl489 : col 21 = 0 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl240 hu a1
    let p1 := of_not_ne (fun hu => cl464 a0 hu p0)
    let p2 := fun hu => cl370 p1 hu
    let p3 := fun hu => cl435 hu a1
    let p4 := of_not_ne (fun hu => cl150 p2 hu p3)
    let p5 := fun hu => cl431 p4 hu
    let p6 := fun hu => cl229 hu a0
    let p7 := of_not_ne (fun hu => cl22 p6 hu p0)
    let p8 := fun hu => cl227 p7 hu
    let p9 := fun hu => cl466 p8 hu a1
    let p10 := of_not_ne (fun hu => cl170 hu p5 p9)
    let p11 := fun hu => cl385 hu p10
    let p12 := of_not_ne (fun hu => cl485 a0 hu a1)
    let p13 := fun hu => cl208 hu p12
    let p14 := of_not_ne (fun hu => cl488 hu a1)
    let p15 := fun hu => cl201 hu p14
    let p16 := of_not_ne (fun hu => cl10 p13 hu p15)
    let p17 := fun hu => cl203 p16 hu
    let p18 := fun hu => cl415 hu p12
    let p19 := fun hu => cl419 hu p4
    let p20 := of_not_ne (fun hu => cl118 p18 p19 hu)
    let p21 := fun hu => cl381 hu p20
    cl98 p11 p17 p21
  have cl490 : col 32 = 0 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl489 hu a1
    let p1 := fun hu => cl367 hu a0
    let p2 := fun hu => cl476 hu
    let p3 := fun hu => cl393 hu a1
    let p4 := of_not_ne (fun hu => cl102 p2 hu p3)
    let p5 := fun hu => cl248 hu p4
    let p6 := fun hu => cl240 hu a1
    let p7 := fun hu => cl459 hu p1 p5 p6
    let p8 := fun hu => cl301 hu a0
    let p9 := fun hu => cl446 hu
    let p10 := of_not_ne (fun hu => cl50 p8 p9 hu)
    let p11 := fun hu => cl297 p10 hu
    cl86 p0 p7 p11
  have cl491 : col 2 = 0 → col 29 ≠ 0 → col 24 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl208 a0 hu
    let p1 := of_not_ne (fun hu => cl146 p0 hu a3)
    let p2 := fun hu => cl416 hu p1
    let p3 := fun hu => cl202 a0 hu
    let p4 := of_not_ne (fun hu => cl98 p3 a2 hu)
    let p5 := fun hu => cl381 p4 hu
    cl118 a1 p2 p5
  have cl492 : col 2 = 1 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl447 hu
    let p1 := fun hu => cl490 hu a1
    let p2 := fun hu => cl206 a0 hu
    let p3 := of_not_ne (fun hu => cl130 p1 p2 hu)
    let p4 := fun hu => cl318 hu p3
    let p5 := of_not_ne (fun hu => cl58 hu p0 p4)
    let p6 := fun hu => cl209 a0 hu
    let p7 := fun hu => cl486 hu a1
    let p8 := fun hu => cl441 hu
    let p9 := of_not_ne (fun hu => cl6 p7 p8 hu)
    let p10 := fun hu => cl198 p9 hu
    let p11 := of_not_ne (fun hu => cl146 hu p6 p10)
    cl319 p5 p11
  have cl493 : col 37 = 0 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl492 hu a1
    let p1 := of_not_ne (fun hu => cl488 hu a1)
    let p2 := fun hu => cl201 hu p1
    let p3 := of_not_ne (fun hu => cl10 hu p0 p2)
    let p4 := fun hu => cl418 hu a0
    let p5 := fun hu => cl430 a0 hu
    let p6 := fun hu => cl476 hu
    let p7 := fun hu => cl393 hu a1
    let p8 := of_not_ne (fun hu => cl102 p6 hu p7)
    let p9 := fun hu => cl248 hu p8
    let p10 := fun hu => cl466 p9 hu a1
    let p11 := of_not_ne (fun hu => cl170 p5 hu p10)
    let p12 := fun hu => cl386 hu p11
    let p13 := fun hu => cl363 hu a1
    let p14 := fun hu => cl461 hu p4 p13
    cl491 p3 p4 p12 p14
  have cl494 : col 43 = 2 → False := fun a0 =>
    let p0 := fun hu => cl489 hu a0
    let p1 := fun hu => cl493 hu a0
    let p2 := fun hu => cl435 hu a0
    let p3 := of_not_ne (fun hu => cl150 p1 hu p2)
    let p4 := fun hu => cl431 p3 hu
    let p5 := fun hu => cl476 hu
    let p6 := fun hu => cl393 hu a0
    let p7 := of_not_ne (fun hu => cl102 p5 hu p6)
    let p8 := fun hu => cl248 hu p7
    let p9 := fun hu => cl466 p8 hu a0
    let p10 := of_not_ne (fun hu => cl170 hu p4 p9)
    let p11 := of_not_ne (fun hu => cl481 p10 hu p2)
    let p12 := fun hu => cl232 hu p11
    let p13 := fun hu => cl240 hu a0
    let p14 := of_not_ne (fun hu => cl22 p12 hu p13)
    let p15 := fun hu => cl230 p14 hu
    let p16 := fun hu => cl352 hu p11
    let p17 := fun hu => cl453 hu
    let p18 := of_not_ne (fun hu => cl74 p16 p17 hu)
    let p19 := fun hu => cl351 p18 hu
    cl86 p0 p15 p19
  have cl495 : col 42 = 0 → col 5 ≠ 0 → col 37 ≠ 2 → col 2 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl199 a3 hu
    let p1 := fun hu => cl400 hu a0
    let p2 := fun hu => cl454 hu
    let p3 := of_not_ne (fun hu => cl110 p1 p2 hu)
    let p4 := fun hu => cl399 p3 hu
    let p5 := fun hu => cl484 hu p4
    let p6 := of_not_ne (fun hu => cl62 p0 p5 hu)
    let p7 := fun hu => cl208 a3 hu
    let p8 := fun hu => cl483 p6 hu p7
    let p9 := of_not_ne (fun hu => cl481 a0 hu a2)
    let p10 := fun hu => cl352 hu p9
    let p11 := fun hu => cl453 hu
    let p12 := of_not_ne (fun hu => cl74 p10 p11 hu)
    let p13 := fun hu => cl351 p12 hu
    let p14 := of_not_ne (fun hu => cl86 p8 hu p13)
    let p15 := fun hu => cl365 hu p14
    let p16 := fun hu => cl324 p6 hu
    let p17 := of_not_ne (fun hu => cl82 hu p15 p16)
    let p18 := fun hu => cl244 hu p17
    let p19 := fun hu => cl445 hu
    let p20 := fun hu => cl282 hu p6
    let p21 := of_not_ne (fun hu => cl42 p19 hu p20)
    let p22 := fun hu => cl242 hu p21
    let p23 := fun hu => cl230 hu p14
    let p24 := of_not_ne (fun hu => cl22 a1 p23 hu)
    let p25 := fun hu => cl228 p24 hu
    cl26 p18 p22 p25
  have cl496 : col 37 ≠ 2 → col 40 ≠ 1 → col 42 ≠ 1 → col 37 ≠ 0 → col 2 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl150 a3 hu a0)
    let p1 := fun hu => cl434 p0 hu
    let p2 := fun hu => cl494 hu
    let p3 := of_not_ne (fun hu => cl174 hu p1 p2)
    let p4 := fun hu => cl238 hu p3
    let p5 := fun hu => cl442 hu
    let p6 := fun hu => cl495 hu p4 a0 a4
    let p7 := of_not_ne (fun hu => cl170 p6 a2 hu)
    let p8 := fun hu => cl225 hu p7
    let p9 := of_not_ne (fun hu => cl18 hu p5 p8)
    let p10 := fun hu => cl217 p9 hu
    let p11 := fun hu => cl371 hu p0
    let p12 := of_not_ne (fun hu => cl90 p10 p11 hu)
    let p13 := fun hu => cl234 hu p12
    let p14 := of_not_ne (fun hu => cl22 p4 hu p13)
    let p15 := fun hu => cl454 hu
    let p16 := fun hu => cl402 hu p7
    let p17 := of_not_ne (fun hu => cl110 hu p15 p16)
    let p18 := fun hu => cl397 p17 hu
    let p19 := of_not_ne (fun hu => cl162 p18 a1 hu)
    let p20 := fun hu => cl327 hu p19
    let p21 := of_not_ne (fun hu => cl460 p0 p20 hu p7 p13)
    cl227 p14 p21
  have cl497 : col 5 = 0 → col 6 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl476 hu
    let p1 := fun hu => cl238 a0 hu
    let p2 := fun hu => cl494 hu
    let p3 := of_not_ne (fun hu => cl174 p1 hu p2)
    let p4 := fun hu => cl392 hu p3
    let p5 := fun hu => cl226 a0 hu
    let p6 := of_not_ne (fun hu => cl26 p5 a1 hu)
    let p7 := fun hu => cl249 p6 hu
    cl102 p0 p4 p7
  have cl498 : col 5 = 1 → col 21 ≠ 0 → col 22 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl233 a0 hu
    let p1 := of_not_ne (fun hu => cl90 hu p0 a2)
    let p2 := fun hu => cl352 hu p1
    let p3 := fun hu => cl453 hu
    let p4 := fun hu => cl230 a0 hu
    let p5 := of_not_ne (fun hu => cl86 a1 p4 hu)
    let p6 := fun hu => cl351 hu p5
    cl74 p2 p3 p6
  have cl499 : col 37 = 2 → col 42 ≠ 1 → col 2 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl199 a2 hu
    let p2 := fun hu => cl432 a0 hu
    let p3 := of_not_ne (fun hu => cl170 hu a1 p2)
    let p4 := fun hu => cl400 hu p3
    let p5 := fun hu => cl454 hu
    let p6 := of_not_ne (fun hu => cl110 p4 p5 hu)
    let p7 := fun hu => cl399 p6 hu
    let p8 := fun hu => cl484 hu p7
    let p9 := of_not_ne (fun hu => cl62 p1 p8 hu)
    let p10 := fun hu => cl282 hu p9
    let p11 := of_not_ne (fun hu => cl42 p0 hu p10)
    let p12 := fun hu => cl242 hu p11
    let p13 := fun hu => cl497 hu p12
    let p14 := fun hu => cl208 a2 hu
    let p15 := fun hu => cl483 p9 hu p14
    let p16 := fun hu => cl372 hu a0
    let p17 := fun hu => cl498 hu p15 p16
    let p18 := of_not_ne (fun hu => cl22 p13 p17 hu)
    let p19 := fun hu => cl228 p18 hu
    let p20 := of_not_ne (fun hu => cl26 hu p12 p19)
    let p21 := fun hu => cl244 p20 hu
    let p22 := fun hu => cl231 p18 hu
    let p23 := of_not_ne (fun hu => cl86 p15 hu p22)
    let p24 := fun hu => cl365 hu p23
    let p25 := fun hu => cl324 p9 hu
    cl82 p21 p24 p25
  have cl500 : col 42 ≠ 1 → col 37 ≠ 0 → col 2 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl202 a2 hu
    let p1 := fun hu => cl499 hu a0 a2
    let p2 := of_not_ne (fun hu => cl496 p1 hu a0 a1 a2)
    let p3 := fun hu => cl383 hu p2
    let p4 := of_not_ne (fun hu => cl98 p0 p3 hu)
    let p5 := of_not_ne (fun hu => cl150 a1 hu p1)
    let p6 := fun hu => cl434 p5 hu
    let p7 := fun hu => cl494 hu
    let p8 := of_not_ne (fun hu => cl174 hu p6 p7)
    let p9 := fun hu => cl238 hu p8
    let p10 := fun hu => cl495 hu p9 p1 a2
    let p11 := of_not_ne (fun hu => cl170 p10 a0 hu)
    cl387 p4 p11
  have cl501 : col 37 ≠ 0 → col 2 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl199 a1 hu
    let p2 := fun hu => cl202 a1 hu
    let p3 := of_not_ne (fun hu => cl500 hu a0 a1)
    let p4 := fun hu => cl386 hu p3
    let p5 := of_not_ne (fun hu => cl98 p2 p4 hu)
    let p6 := fun hu => cl384 p5 hu
    let p7 := fun hu => cl484 hu p6
    let p8 := of_not_ne (fun hu => cl62 p1 p7 hu)
    let p9 := fun hu => cl282 hu p8
    let p10 := of_not_ne (fun hu => cl42 p0 hu p9)
    let p11 := fun hu => cl242 hu p10
    let p12 := fun hu => cl497 hu p11
    let p13 := fun hu => cl208 a1 hu
    let p14 := fun hu => cl483 p8 hu p13
    let p15 := fun hu => cl431 hu p3
    let p16 := of_not_ne (fun hu => cl150 a0 p15 hu)
    let p17 := fun hu => cl372 hu p16
    let p18 := fun hu => cl498 hu p14 p17
    let p19 := of_not_ne (fun hu => cl22 p12 p18 hu)
    let p20 := fun hu => cl228 p19 hu
    let p21 := of_not_ne (fun hu => cl26 hu p11 p20)
    let p22 := fun hu => cl244 p21 hu
    let p23 := fun hu => cl231 p19 hu
    let p24 := of_not_ne (fun hu => cl86 p14 hu p23)
    let p25 := fun hu => cl365 hu p24
    let p26 := fun hu => cl324 p8 hu
    cl82 p22 p25 p26
  have cl502 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl199 a0 hu
    let p2 := fun hu => cl202 a0 hu
    let p3 := of_not_ne (fun hu => cl501 hu a0)
    let p4 := fun hu => cl418 hu p3
    let p5 := fun hu => cl440 hu
    let p6 := fun hu => cl476 hu
    let p7 := fun hu => cl433 p3 hu
    let p8 := fun hu => cl494 hu
    let p9 := of_not_ne (fun hu => cl174 p7 hu p8)
    let p10 := fun hu => cl392 hu p9
    let p11 := of_not_ne (fun hu => cl102 p6 p10 hu)
    let p12 := fun hu => cl183 hu p11
    let p13 := of_not_ne (fun hu => cl2 hu p5 p12)
    let p14 := fun hu => cl178 p13 hu
    let p15 := fun hu => cl362 hu p9
    let p16 := of_not_ne (fun hu => cl78 p14 p15 hu)
    let p17 := fun hu => cl360 p16 hu
    let p18 := of_not_ne (fun hu => cl118 p4 hu p17)
    let p19 := fun hu => cl380 hu p18
    let p20 := of_not_ne (fun hu => cl98 p2 p19 hu)
    let p21 := fun hu => cl384 p20 hu
    let p22 := fun hu => cl484 hu p21
    let p23 := of_not_ne (fun hu => cl62 p1 p22 hu)
    let p24 := fun hu => cl282 hu p23
    let p25 := of_not_ne (fun hu => cl42 p0 hu p24)
    let p26 := fun hu => cl242 hu p25
    let p27 := fun hu => cl249 hu p11
    let p28 := of_not_ne (fun hu => cl26 hu p26 p27)
    let p29 := fun hu => cl244 p28 hu
    let p30 := fun hu => cl324 p23 hu
    let p31 := of_not_ne (fun hu => cl82 p29 hu p30)
    let p32 := fun hu => cl208 a0 hu
    let p33 := fun hu => cl483 p23 hu p32
    let p34 := fun hu => cl497 hu p26
    let p35 := fun hu => cl239 hu p9
    let p36 := of_not_ne (fun hu => cl22 p34 p35 hu)
    let p37 := fun hu => cl231 p36 hu
    let p38 := of_not_ne (fun hu => cl86 p33 hu p37)
    cl365 p31 p38
  have cl503 : col 37 = 0 → col 5 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl446 hu
    let p2 := fun hu => cl447 hu
    let p3 := fun hu => cl441 hu
    let p4 := fun hu => cl440 hu
    let p5 := fun hu => cl476 hu
    let p6 := fun hu => cl433 a0 hu
    let p7 := fun hu => cl493 a0 hu
    let p8 := of_not_ne (fun hu => cl174 p6 hu p7)
    let p9 := fun hu => cl392 hu p8
    let p10 := of_not_ne (fun hu => cl102 p5 p9 hu)
    let p11 := fun hu => cl183 hu p10
    let p12 := of_not_ne (fun hu => cl2 hu p4 p11)
    let p13 := fun hu => cl178 p12 hu
    let p14 := fun hu => cl362 hu p8
    let p15 := of_not_ne (fun hu => cl78 p13 p14 hu)
    let p16 := fun hu => cl189 hu p15
    let p17 := of_not_ne (fun hu => cl6 hu p3 p16)
    let p18 := fun hu => cl196 p17 hu
    let p19 := fun hu => cl418 hu a0
    let p20 := fun hu => cl360 p15 hu
    let p21 := of_not_ne (fun hu => cl118 p19 hu p20)
    let p22 := fun hu => cl416 p21 hu
    let p23 := of_not_ne (fun hu => cl146 p18 p22 hu)
    let p24 := fun hu => cl321 hu p23
    let p25 := of_not_ne (fun hu => cl58 hu p2 p24)
    let p26 := fun hu => cl316 p25 hu
    let p27 := fun hu => cl502 hu
    let p28 := fun hu => cl210 hu p23
    let p29 := of_not_ne (fun hu => cl10 p27 hu p28)
    let p30 := fun hu => cl206 p29 hu
    let p31 := of_not_ne (fun hu => cl130 p26 p30 hu)
    let p32 := fun hu => cl303 hu p31
    let p33 := of_not_ne (fun hu => cl50 hu p1 p32)
    let p34 := fun hu => cl295 p33 hu
    let p35 := fun hu => cl239 hu p8
    let p36 := of_not_ne (fun hu => cl22 a1 p35 hu)
    let p37 := fun hu => cl231 p36 hu
    let p38 := of_not_ne (fun hu => cl86 p34 hu p37)
    let p39 := fun hu => cl365 hu p38
    let p40 := fun hu => cl369 hu p31
    let p41 := of_not_ne (fun hu => cl82 hu p39 p40)
    let p42 := fun hu => cl244 hu p41
    let p43 := fun hu => cl228 p36 hu
    let p44 := of_not_ne (fun hu => cl26 p42 hu p43)
    let p45 := fun hu => cl242 p44 hu
    let p46 := fun hu => cl322 hu p41
    let p47 := fun hu => cl200 p29 hu
    let p48 := of_not_ne (fun hu => cl62 p46 p47 hu)
    let p49 := fun hu => cl282 hu p48
    cl42 p0 p45 p49
  have cl504 : col 15 = 2 → col 24 ≠ 0 → col 21 ≠ 2 → col 6 ≠ 2 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl502 hu
    let p1 := fun hu => cl201 hu a0
    let p2 := of_not_ne (fun hu => cl10 p0 hu p1)
    let p3 := fun hu => cl203 p2 hu
    let p4 := of_not_ne (fun hu => cl98 a1 p3 hu)
    let p5 := fun hu => cl381 p4 hu
    let p6 := of_not_ne (fun hu => cl118 hu a4 p5)
    let p7 := fun hu => cl415 p6 hu
    let p8 := fun hu => cl483 a0 hu p7
    let p9 := fun hu => cl445 hu
    let p10 := fun hu => cl282 hu a0
    let p11 := of_not_ne (fun hu => cl42 p9 hu p10)
    let p12 := fun hu => cl242 hu p11
    let p13 := of_not_ne (fun hu => cl26 hu p12 a3)
    let p14 := fun hu => cl244 p13 hu
    let p15 := fun hu => cl324 a0 hu
    let p16 := of_not_ne (fun hu => cl82 p14 hu p15)
    let p17 := fun hu => cl365 p16 hu
    cl86 p8 p17 a2
  have cl505 : col 5 = 2 → col 37 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl446 hu
    let p1 := fun hu => cl447 hu
    let p2 := fun hu => cl419 hu a1
    let p3 := fun hu => cl431 a1 hu
    let p4 := fun hu => cl371 hu a1
    let p5 := fun hu => cl234 a0 hu
    let p6 := of_not_ne (fun hu => cl90 hu p4 p5)
    let p7 := fun hu => cl217 hu p6
    let p8 := fun hu => cl442 hu
    let p9 := of_not_ne (fun hu => cl18 p7 p8 hu)
    let p10 := fun hu => cl225 p9 hu
    let p11 := of_not_ne (fun hu => cl170 hu p3 p10)
    let p12 := fun hu => cl385 hu p11
    let p13 := fun hu => cl400 hu p11
    let p14 := fun hu => cl454 hu
    let p15 := of_not_ne (fun hu => cl110 p13 p14 hu)
    let p16 := fun hu => cl399 p15 hu
    let p17 := fun hu => cl484 hu p16
    let p18 := fun hu => cl231 a0 hu
    let p19 := fun hu => cl228 a0 hu
    let p20 := fun hu => cl504 hu p12 p18 p19 p2
    let p21 := of_not_ne (fun hu => cl62 hu p17 p20)
    let p22 := fun hu => cl325 p21 hu
    let p23 := of_not_ne (fun hu => cl162 p22 hu p16)
    let p24 := fun hu => cl383 hu p23
    let p25 := of_not_ne (fun hu => cl98 p12 p24 hu)
    let p26 := fun hu => cl381 p25 hu
    let p27 := of_not_ne (fun hu => cl118 hu p2 p26)
    let p28 := fun hu => cl415 p27 hu
    let p29 := fun hu => cl151 hu a1
    let p30 := fun hu => cl501 p29 hu
    let p31 := fun hu => cl204 hu p25
    let p32 := of_not_ne (fun hu => cl10 p30 hu p31)
    let p33 := fun hu => cl209 p32 hu
    let p34 := of_not_ne (fun hu => cl146 p28 p33 hu)
    let p35 := fun hu => cl321 hu p34
    let p36 := of_not_ne (fun hu => cl58 hu p1 p35)
    let p37 := fun hu => cl316 p36 hu
    let p38 := fun hu => cl206 p32 hu
    let p39 := of_not_ne (fun hu => cl130 p37 p38 hu)
    let p40 := fun hu => cl303 hu p39
    let p41 := of_not_ne (fun hu => cl50 hu p0 p40)
    let p42 := fun hu => cl295 p41 hu
    let p43 := fun hu => cl322 p21 hu
    let p44 := fun hu => cl369 hu p39
    let p45 := of_not_ne (fun hu => cl82 p43 hu p44)
    let p46 := fun hu => cl365 p45 hu
    cl86 p42 p46 p18
  have cl506 : col 15 ≠ 2 → col 5 = 1 → col 37 = 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl151 hu a2
    let p1 := fun hu => cl501 p0 hu
    let p2 := fun hu => cl431 a2 hu
    let p3 := fun hu => cl227 a1 hu
    let p4 := fun hu => cl25 a1 hu
    let p5 := fun hu => cl460 a2 a0 p3 hu p4
    let p6 := of_not_ne (fun hu => cl170 hu p2 p5)
    let p7 := fun hu => cl385 hu p6
    let p8 := fun hu => cl400 hu p6
    let p9 := fun hu => cl454 hu
    let p10 := of_not_ne (fun hu => cl110 p8 p9 hu)
    let p11 := fun hu => cl399 p10 hu
    let p12 := fun hu => cl484 hu p11
    let p13 := of_not_ne (fun hu => cl62 hu p12 a0)
    let p14 := fun hu => cl325 p13 hu
    let p15 := of_not_ne (fun hu => cl162 p14 hu p11)
    let p16 := fun hu => cl383 hu p15
    let p17 := of_not_ne (fun hu => cl98 p7 p16 hu)
    let p18 := fun hu => cl204 hu p17
    let p19 := of_not_ne (fun hu => cl10 p1 hu p18)
    let p20 := fun hu => cl206 p19 hu
    let p21 := of_not_ne (fun hu => cl481 p6 hu a3)
    let p22 := fun hu => cl92 p21 hu
    let p23 := of_not_ne (fun hu => cl498 a1 hu p22)
    let p24 := fun hu => cl295 hu p23
    let p25 := fun hu => cl446 hu
    let p26 := of_not_ne (fun hu => cl50 p24 p25 hu)
    let p27 := fun hu => cl303 p26 hu
    let p28 := of_not_ne (fun hu => cl130 hu p20 p27)
    let p29 := fun hu => cl316 hu p28
    let p30 := fun hu => cl447 hu
    let p31 := fun hu => cl419 hu a2
    let p32 := fun hu => cl381 p17 hu
    let p33 := of_not_ne (fun hu => cl118 hu p31 p32)
    let p34 := fun hu => cl415 p33 hu
    let p35 := fun hu => cl209 p19 hu
    let p36 := of_not_ne (fun hu => cl146 p34 p35 hu)
    let p37 := fun hu => cl321 hu p36
    cl58 p29 p30 p37
  have cl507 : col 36 ≠ 0 → col 15 = 2 → col 5 = 1 → col 42 ≠ 1 → col 29 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl502 hu
    let p1 := fun hu => cl201 hu a1
    let p2 := of_not_ne (fun hu => cl10 p0 hu p1)
    let p3 := fun hu => cl203 p2 hu
    let p4 := fun hu => cl483 a1 hu a0
    let p5 := of_not_ne (fun hu => cl498 a2 p4 hu)
    let p6 := fun hu => cl92 hu p5
    let p7 := fun hu => cl481 hu p6 a5
    let p8 := of_not_ne (fun hu => cl170 p7 a3 hu)
    let p9 := fun hu => cl387 hu p8
    let p10 := of_not_ne (fun hu => cl98 hu p3 p9)
    let p11 := fun hu => cl209 p2 hu
    let p12 := of_not_ne (fun hu => cl146 a0 p11 hu)
    let p13 := fun hu => cl417 hu p12
    let p14 := of_not_ne (fun hu => cl118 hu a4 p13)
    cl379 p10 p14
  have cl508 : col 37 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl503 hu a1
    let p1 := of_not_ne (fun hu => cl150 p0 hu a0)
    let p2 := fun hu => cl505 hu p1
    let p3 := of_not_ne (fun hu => cl22 a1 hu p2)
    let p4 := fun hu => cl230 p3 hu
    let p5 := fun hu => cl502 hu
    let p6 := of_not_ne (fun hu => cl506 hu p3 p1 a0)
    let p7 := fun hu => cl201 hu p6
    let p8 := of_not_ne (fun hu => cl10 p5 hu p7)
    let p9 := fun hu => cl206 p8 hu
    let p10 := fun hu => cl431 p1 hu
    let p11 := fun hu => cl419 hu p1
    let p12 := of_not_ne (fun hu => cl507 hu p6 p3 p10 p11 a0)
    let p13 := fun hu => cl319 hu p12
    let p14 := fun hu => cl447 hu
    let p15 := of_not_ne (fun hu => cl58 p13 p14 hu)
    let p16 := fun hu => cl318 p15 hu
    let p17 := of_not_ne (fun hu => cl130 hu p9 p16)
    let p18 := fun hu => cl301 hu p17
    let p19 := fun hu => cl446 hu
    let p20 := of_not_ne (fun hu => cl50 p18 p19 hu)
    let p21 := fun hu => cl297 p20 hu
    let p22 := of_not_ne (fun hu => cl86 hu p4 p21)
    let p23 := fun hu => cl442 hu
    let p24 := fun hu => cl203 p8 hu
    let p25 := fun hu => cl415 hu p12
    let p26 := of_not_ne (fun hu => cl118 p25 p11 hu)
    let p27 := fun hu => cl381 hu p26
    let p28 := of_not_ne (fun hu => cl98 hu p24 p27)
    let p29 := fun hu => cl385 p28 hu
    let p30 := of_not_ne (fun hu => cl170 p29 p10 hu)
    let p31 := fun hu => cl225 hu p30
    let p32 := of_not_ne (fun hu => cl18 hu p23 p31)
    let p33 := fun hu => cl217 p32 hu
    cl464 p22 p33 p2
  have cl509 : col 36 = 0 → col 19 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl415 hu a0
    let p1 := of_not_ne (fun hu => cl118 p0 hu a2)
    let p2 := fun hu => cl359 hu p1
    let p3 := fun hu => cl196 hu a0
    let p4 := fun hu => cl441 hu
    let p5 := of_not_ne (fun hu => cl6 p3 p4 hu)
    let p6 := fun hu => cl189 p5 hu
    cl78 a1 p2 p6
  have cl510 : col 36 = 2 → col 32 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl447 hu
    let p1 := fun hu => cl321 hu a0
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl316 p2 hu
    let p4 := fun hu => cl502 hu
    let p5 := fun hu => cl210 hu a0
    let p6 := of_not_ne (fun hu => cl10 p4 hu p5)
    let p7 := fun hu => cl206 p6 hu
    cl130 p3 p7 a1
  have cl511 : col 5 = 1 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl239 a0 hu
    let p1 := fun hu => cl435 a1 hu
    let p2 := of_not_ne (fun hu => cl174 hu p0 p1)
    let p3 := fun hu => cl361 hu p2
    let p4 := fun hu => cl420 hu a1
    let p5 := fun hu => cl509 hu p3 p4
    let p6 := fun hu => cl372 hu a1
    let p7 := of_not_ne (fun hu => cl498 a0 hu p6)
    let p8 := fun hu => cl295 hu p7
    let p9 := fun hu => cl446 hu
    let p10 := of_not_ne (fun hu => cl50 p8 p9 hu)
    let p11 := fun hu => cl303 p10 hu
    let p12 := fun hu => cl510 hu p11
    let p13 := of_not_ne (fun hu => cl146 p5 hu p12)
    let p14 := fun hu => cl416 hu p13
    let p15 := of_not_ne (fun hu => cl118 hu p14 p4)
    let p16 := fun hu => cl379 hu p15
    let p17 := fun hu => cl152 hu a1
    let p18 := fun hu => cl501 p17 hu
    let p19 := fun hu => cl209 hu p13
    let p20 := of_not_ne (fun hu => cl10 p18 p19 hu)
    let p21 := fun hu => cl204 p20 hu
    let p22 := of_not_ne (fun hu => cl98 p16 hu p21)
    let p23 := fun hu => cl386 p22 hu
    let p24 := fun hu => cl432 a1 hu
    let p25 := of_not_ne (fun hu => cl170 hu p23 p24)
    let p26 := fun hu => cl400 hu p25
    let p27 := fun hu => cl454 hu
    let p28 := of_not_ne (fun hu => cl110 p26 p27 hu)
    let p29 := fun hu => cl399 p28 hu
    let p30 := fun hu => cl484 hu p29
    let p31 := fun hu => cl483 hu p7 p5
    let p32 := of_not_ne (fun hu => cl62 hu p30 p31)
    let p33 := fun hu => cl383 p22 hu
    let p34 := of_not_ne (fun hu => cl162 hu p33 p29)
    cl325 p32 p34
  have cl512 : col 2 = 2 → col 36 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl210 a0 hu
    let p1 := of_not_ne (fun hu => cl146 a1 hu p0)
    let p2 := fun hu => cl416 hu p1
    let p3 := fun hu => cl420 hu a2
    let p4 := of_not_ne (fun hu => cl118 hu p2 p3)
    let p5 := fun hu => cl379 hu p4
    let p6 := fun hu => cl204 a0 hu
    let p7 := of_not_ne (fun hu => cl98 p5 hu p6)
    let p8 := fun hu => cl386 p7 hu
    let p9 := fun hu => cl432 a2 hu
    let p10 := of_not_ne (fun hu => cl170 hu p8 p9)
    let p11 := fun hu => cl400 hu p10
    let p12 := fun hu => cl454 hu
    let p13 := of_not_ne (fun hu => cl110 p11 p12 hu)
    let p14 := fun hu => cl399 p13 hu
    let p15 := fun hu => cl484 hu p14
    let p16 := fun hu => cl201 a0 hu
    let p17 := of_not_ne (fun hu => cl62 hu p15 p16)
    let p18 := fun hu => cl383 p7 hu
    let p19 := of_not_ne (fun hu => cl162 hu p18 p14)
    cl325 p17 p19
  have cl513 : col 36 ≠ 0 → col 5 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl446 hu
    let p2 := fun hu => cl502 hu
    let p3 := of_not_ne (fun hu => cl508 hu a1)
    let p4 := fun hu => cl512 hu a0 p3
    let p5 := of_not_ne (fun hu => cl10 p2 hu p4)
    let p6 := fun hu => cl209 p5 hu
    let p7 := of_not_ne (fun hu => cl146 a0 p6 hu)
    let p8 := of_not_ne (fun hu => cl510 p7 hu)
    let p9 := fun hu => cl303 hu p8
    let p10 := of_not_ne (fun hu => cl50 hu p1 p9)
    let p11 := fun hu => cl295 p10 hu
    let p12 := fun hu => cl511 hu p3
    let p13 := of_not_ne (fun hu => cl22 a1 p12 hu)
    let p14 := fun hu => cl231 p13 hu
    let p15 := of_not_ne (fun hu => cl86 p11 hu p14)
    let p16 := fun hu => cl365 hu p15
    let p17 := fun hu => cl369 hu p8
    let p18 := of_not_ne (fun hu => cl82 hu p16 p17)
    let p19 := fun hu => cl244 hu p18
    let p20 := fun hu => cl228 p13 hu
    let p21 := of_not_ne (fun hu => cl26 p19 hu p20)
    let p22 := fun hu => cl242 p21 hu
    let p23 := fun hu => cl322 hu p18
    let p24 := fun hu => cl200 p5 hu
    let p25 := of_not_ne (fun hu => cl62 p23 p24 hu)
    let p26 := fun hu => cl282 hu p25
    cl42 p0 p22 p26
  have cl514 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl476 hu
    let p1 := fun hu => cl361 a0 hu
    let p2 := fun hu => cl494 hu
    let p3 := of_not_ne (fun hu => cl174 p1 hu p2)
    let p4 := fun hu => cl392 hu p3
    let p5 := fun hu => cl178 hu a0
    let p6 := fun hu => cl440 hu
    let p7 := of_not_ne (fun hu => cl2 p5 p6 hu)
    let p8 := fun hu => cl183 p7 hu
    cl102 p0 p4 p8
  have cl515 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl420 a0 hu
    let p1 := of_not_ne (fun hu => cl508 p0 hu)
    let p2 := fun hu => cl238 p1 hu
    let p3 := fun hu => cl514 hu
    let p4 := fun hu => cl360 hu a0
    let p5 := of_not_ne (fun hu => cl78 p3 hu p4)
    let p6 := fun hu => cl362 p5 hu
    let p7 := fun hu => cl494 hu
    cl174 p2 p6 p7
  have cl516 : col 36 = 0 → False := fun a0 =>
    let p0 := fun hu => cl514 hu
    let p1 := fun hu => cl515 hu
    cl509 a0 p0 p1
  have cl524 : col 43 = 0 → False := fun a0 =>
    let p0 := fun hu => cl238 hu a0
    let p1 := of_not_ne (fun hu => cl513 hu p0)
    cl516 p1
  have cl526 : col 43 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl524 hu
    let p1 := fun hu => cl494 hu
    cl174 p0 a0 p1
  have cl528 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl242 hu a0
    let p1 := fun hu => cl497 hu p0
    let p2 := of_not_ne (fun hu => cl513 hu p1)
    cl516 p2
  have cl529 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl245 hu a0
    let p1 := fun hu => cl497 hu p0
    let p2 := of_not_ne (fun hu => cl513 hu p1)
    cl516 p2
  have cl532 : col 37 = 1 → False := fun a0 =>
    let p0 := fun hu => cl434 a0 hu
    cl526 p0
  have cl533 : col 10 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl528 hu
    cl42 p0 p1 a0
  have cl538 : col 15 = 2 → False := fun a0 =>
    let p0 := fun hu => cl282 hu a0
    cl533 p0
  have cl545 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl200 a0 hu
    let p1 := fun hu => cl538 hu
    let p2 := of_not_ne (fun hu => cl62 hu p0 p1)
    let p3 := fun hu => cl322 p2 hu
    let p4 := fun hu => cl529 hu
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    let p6 := fun hu => cl516 hu
    let p7 := fun hu => cl209 a0 hu
    let p8 := of_not_ne (fun hu => cl146 p6 p7 hu)
    let p9 := of_not_ne (fun hu => cl510 p8 hu)
    cl369 p5 p9
  have cl546 : col 2 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl502 hu
    let p1 := fun hu => cl545 hu
    cl10 p0 p1 a0
  have cl549 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl210 hu a0
    cl546 p0
  have cl550 : col 37 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl546 hu)
    let p1 := fun hu => cl516 hu
    cl512 p0 p1 a0
  have cl551 : col 36 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl516 hu
    let p1 := fun hu => cl549 hu
    cl146 p0 a0 p1
  have cl553 : col 37 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl532 hu
    let p1 := fun hu => cl550 hu
    cl150 a0 p0 p1
  have cl554 : col 29 = 1 → False := fun a0 =>
    let p0 := fun hu => cl416 a0 hu
    cl551 p0
  have cl555 : col 29 = 0 → False := fun a0 =>
    let p0 := fun hu => cl418 a0 hu
    cl553 p0
  have cl556 : False := 
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl554 hu
    let p2 := fun hu => cl515 hu
    cl118 p0 p1 p2
  exact cl556
