import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27451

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

end PEqualNP.Outside.L_lib_27451

open PEqualNP.Outside.L_lib_27451 in
theorem PEqualNP.Outside.L_lib_27451 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 7), (0, 22), (0, 25), (0, 29), (1, 15), (1, 20), (1, 25), (2, 4), (2, 6), (2, 29), (3, 14), (3, 34), (3, 37), (4, 15), (4, 21), (4, 30), (5, 13), (5, 15), (5, 19), (5, 21), (6, 10), (6, 12), (6, 30), (7, 20), (7, 31), (8, 10), (8, 12), (8, 16), (8, 36), (9, 17), (9, 26), (9, 37), (10, 11), (10, 32), (11, 29), (11, 36), (12, 29), (13, 16), (13, 33), (13, 36), (14, 18), (14, 19), (14, 26), (16, 29), (17, 26), (17, 37), (18, 19), (18, 24), (19, 36), (20, 22), (20, 28), (20, 35), (21, 27), (21, 33), (22, 23), (23, 25), (23, 31), (23, 35), (24, 29), (24, 34), (25, 28), (26, 34), (27, 29), (27, 30), (28, 31), (29, 31), (29, 32), (29, 33), (29, 35), (30, 32)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 9) (col0 17) (col0 n)
  have h : ∀ e ∈ [(0, 7), (0, 22), (0, 25), (0, 29), (1, 15), (1, 20), (1, 25), (2, 4), (2, 6), (2, 29), (3, 14), (3, 34), (3, 37), (4, 15), (4, 21), (4, 30), (5, 13), (5, 15), (5, 19), (5, 21), (6, 10), (6, 12), (6, 30), (7, 20), (7, 31), (8, 10), (8, 12), (8, 16), (8, 36), (9, 17), (9, 26), (9, 37), (10, 11), (10, 32), (11, 29), (11, 36), (12, 29), (13, 16), (13, 33), (13, 36), (14, 18), (14, 19), (14, 26), (16, 29), (17, 26), (17, 37), (18, 19), (18, 24), (19, 36), (20, 22), (20, 28), (20, 35), (21, 27), (21, 33), (22, 23), (23, 25), (23, 31), (23, 35), (24, 29), (24, 34), (25, 28), (26, 34), (27, 29), (27, 30), (28, 31), (29, 31), (29, 32), (29, 33), (29, 35), (30, 32)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 9) (col0 17) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 9 = 0 := perm_left (col0 9) (col0 17)
  have cv0 : col 17 = 1 := perm_right (col0 9) (col0 17) h_uv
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
  have e69 := (peel h).1
  have cl0 : col 9 ≠ 0 → False := fun h => h cu0
  have cl1 : col 17 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl23 : col 5 = 0 → col 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl24 : col 5 = 0 → col 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl27 : col 6 = 0 → col 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl28 : col 6 = 0 → col 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl36 : col 8 = 0 → col 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl43 : col 10 = 0 → col 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl44 : col 10 = 0 → col 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl45 : col 10 = 1 → col 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl51 : col 12 = 0 → col 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl55 : col 13 = 0 → col 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl83 : col 20 = 0 → col 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl84 : col 20 = 0 → col 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl97 : col 23 = 1 → col 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl104 : col 25 = 0 → col 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 0 = 0 → col 7 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl155 : col 0 = 1 → col 7 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl156 : col 0 = 2 → col 7 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl157 : col 0 = 0 → col 22 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl158 : col 0 = 1 → col 22 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl159 : col 0 = 2 → col 22 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl160 : col 0 = 0 → col 25 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl161 : col 0 = 1 → col 25 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl162 : col 0 = 2 → col 25 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl163 : col 0 = 0 → col 29 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl164 : col 0 = 1 → col 29 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl165 : col 0 = 2 → col 29 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl166 : col 1 = 0 → col 15 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl167 : col 1 = 1 → col 15 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl168 : col 1 = 2 → col 15 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl169 : col 1 = 0 → col 20 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl170 : col 1 = 1 → col 20 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl171 : col 1 = 2 → col 20 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl172 : col 1 = 0 → col 25 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl173 : col 1 = 1 → col 25 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl174 : col 1 = 2 → col 25 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl175 : col 2 = 0 → col 4 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl176 : col 2 = 1 → col 4 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl177 : col 2 = 2 → col 4 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl178 : col 2 = 0 → col 6 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl179 : col 2 = 1 → col 6 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl180 : col 2 = 2 → col 6 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl181 : col 2 = 0 → col 29 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl182 : col 2 = 1 → col 29 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl183 : col 2 = 2 → col 29 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl184 : col 3 = 0 → col 14 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl185 : col 3 = 1 → col 14 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl187 : col 3 = 0 → col 34 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl188 : col 3 = 1 → col 34 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl192 : col 3 = 2 → col 37 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl193 : col 4 = 0 → col 15 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl194 : col 4 = 1 → col 15 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl195 : col 4 = 2 → col 15 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl196 : col 4 = 0 → col 21 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl197 : col 4 = 1 → col 21 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl198 : col 4 = 2 → col 21 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl199 : col 4 = 0 → col 30 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl200 : col 4 = 1 → col 30 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl201 : col 4 = 2 → col 30 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl202 : col 5 = 0 → col 13 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl203 : col 5 = 1 → col 13 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl204 : col 5 = 2 → col 13 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl205 : col 5 = 0 → col 15 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl206 : col 5 = 1 → col 15 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl207 : col 5 = 2 → col 15 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl208 : col 5 = 0 → col 19 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl209 : col 5 = 1 → col 19 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl210 : col 5 = 2 → col 19 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl211 : col 5 = 0 → col 21 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl212 : col 5 = 1 → col 21 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl213 : col 5 = 2 → col 21 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl214 : col 6 = 0 → col 10 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl215 : col 6 = 1 → col 10 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl216 : col 6 = 2 → col 10 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl217 : col 6 = 0 → col 12 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl218 : col 6 = 1 → col 12 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl219 : col 6 = 2 → col 12 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl220 : col 6 = 0 → col 30 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl221 : col 6 = 1 → col 30 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl222 : col 6 = 2 → col 30 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl223 : col 7 = 0 → col 20 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl224 : col 7 = 1 → col 20 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl225 : col 7 = 2 → col 20 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl226 : col 7 = 0 → col 31 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl227 : col 7 = 1 → col 31 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl228 : col 7 = 2 → col 31 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl229 : col 8 = 0 → col 10 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl230 : col 8 = 1 → col 10 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl231 : col 8 = 2 → col 10 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl232 : col 8 = 0 → col 12 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl233 : col 8 = 1 → col 12 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl234 : col 8 = 2 → col 12 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl235 : col 8 = 0 → col 16 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl236 : col 8 = 1 → col 16 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl237 : col 8 = 2 → col 16 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl238 : col 8 = 0 → col 36 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl239 : col 8 = 1 → col 36 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl240 : col 8 = 2 → col 36 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl244 : col 9 = 0 → col 26 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl247 : col 9 = 0 → col 37 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl250 : col 10 = 0 → col 11 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl251 : col 10 = 1 → col 11 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl252 : col 10 = 2 → col 11 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl253 : col 10 = 0 → col 32 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl254 : col 10 = 1 → col 32 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl255 : col 10 = 2 → col 32 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl256 : col 11 = 0 → col 29 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl257 : col 11 = 1 → col 29 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl258 : col 11 = 2 → col 29 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl259 : col 11 = 0 → col 36 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl260 : col 11 = 1 → col 36 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl261 : col 11 = 2 → col 36 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl262 : col 12 = 0 → col 29 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl263 : col 12 = 1 → col 29 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl264 : col 12 = 2 → col 29 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl265 : col 13 = 0 → col 16 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl266 : col 13 = 1 → col 16 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl267 : col 13 = 2 → col 16 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl268 : col 13 = 0 → col 33 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl269 : col 13 = 1 → col 33 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl270 : col 13 = 2 → col 33 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl271 : col 13 = 0 → col 36 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl272 : col 13 = 1 → col 36 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl273 : col 13 = 2 → col 36 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl274 : col 14 = 0 → col 18 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl275 : col 14 = 1 → col 18 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl277 : col 14 = 0 → col 19 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl278 : col 14 = 1 → col 19 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl282 : col 14 = 2 → col 26 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl283 : col 16 = 0 → col 29 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl284 : col 16 = 1 → col 29 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl285 : col 16 = 2 → col 29 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl287 : col 17 = 1 → col 26 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl290 : col 17 = 1 → col 37 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl292 : col 18 = 0 → col 19 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl293 : col 18 = 1 → col 19 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl294 : col 18 = 2 → col 19 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl295 : col 18 = 0 → col 24 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl296 : col 18 = 1 → col 24 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl297 : col 18 = 2 → col 24 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl298 : col 19 = 0 → col 36 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl299 : col 19 = 1 → col 36 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl300 : col 19 = 2 → col 36 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl301 : col 20 = 0 → col 22 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl302 : col 20 = 1 → col 22 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl303 : col 20 = 2 → col 22 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl304 : col 20 = 0 → col 28 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl305 : col 20 = 1 → col 28 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl306 : col 20 = 2 → col 28 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl307 : col 20 = 0 → col 35 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl308 : col 20 = 1 → col 35 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl309 : col 20 = 2 → col 35 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl310 : col 21 = 0 → col 27 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl311 : col 21 = 1 → col 27 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl312 : col 21 = 2 → col 27 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl313 : col 21 = 0 → col 33 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl314 : col 21 = 1 → col 33 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl315 : col 21 = 2 → col 33 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl316 : col 22 = 0 → col 23 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl317 : col 22 = 1 → col 23 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl318 : col 22 = 2 → col 23 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl319 : col 23 = 0 → col 25 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl320 : col 23 = 1 → col 25 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl321 : col 23 = 2 → col 25 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl322 : col 23 = 0 → col 31 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl323 : col 23 = 1 → col 31 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl324 : col 23 = 2 → col 31 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl325 : col 23 = 0 → col 35 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl326 : col 23 = 1 → col 35 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl327 : col 23 = 2 → col 35 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl328 : col 24 = 0 → col 29 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl329 : col 24 = 1 → col 29 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl330 : col 24 = 2 → col 29 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl331 : col 24 = 0 → col 34 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl332 : col 24 = 1 → col 34 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl334 : col 25 = 0 → col 28 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl335 : col 25 = 1 → col 28 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl336 : col 25 = 2 → col 28 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl339 : col 26 = 2 → col 34 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl340 : col 27 = 0 → col 29 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl341 : col 27 = 1 → col 29 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl342 : col 27 = 2 → col 29 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl343 : col 27 = 0 → col 30 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl344 : col 27 = 1 → col 30 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl345 : col 27 = 2 → col 30 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl346 : col 28 = 0 → col 31 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl347 : col 28 = 1 → col 31 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl348 : col 28 = 2 → col 31 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl349 : col 29 = 0 → col 31 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl350 : col 29 = 1 → col 31 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl351 : col 29 = 2 → col 31 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl352 : col 29 = 0 → col 32 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl353 : col 29 = 1 → col 32 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl354 : col 29 = 2 → col 32 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl355 : col 29 = 0 → col 33 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl356 : col 29 = 1 → col 33 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl357 : col 29 = 2 → col 33 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl358 : col 29 = 0 → col 35 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl359 : col 29 = 1 → col 35 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl360 : col 29 = 2 → col 35 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl361 : col 30 = 0 → col 32 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl362 : col 30 = 1 → col 32 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl363 : col 30 = 2 → col 32 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl368 : col 26 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl244 p0 a0
  have cl369 : col 37 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl247 p0 a0
  have cl370 : col 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl287 p0 a0
  have cl371 : col 26 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl368 hu
    let p1 := fun hu => cl370 hu
    cl106 p0 p1 a0
  have cl372 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl282 a0 hu
    cl371 p0
  have cl373 : col 37 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl290 p0 a0
  have cl374 : col 37 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl369 hu
    let p1 := fun hu => cl373 hu
    cl150 p0 p1 a0
  have cl375 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl192 a0 hu
    cl374 p0
  have cl376 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl339 hu a0
    cl371 p0
  have cl377 : col 28 = 1 → col 1 ≠ 1 → col 0 ≠ 1 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl305 hu a0
    let p1 := fun hu => cl309 hu a3
    let p2 := of_not_ne (fun hu => cl82 hu p0 p1)
    let p3 := fun hu => cl301 p2 hu
    let p4 := fun hu => cl335 hu a0
    let p5 := fun hu => cl169 hu p2
    let p6 := of_not_ne (fun hu => cl6 p5 a1 hu)
    let p7 := fun hu => cl174 p6 hu
    let p8 := of_not_ne (fun hu => cl102 hu p4 p7)
    let p9 := fun hu => cl319 hu p8
    let p10 := fun hu => cl327 hu a3
    let p11 := of_not_ne (fun hu => cl94 p9 hu p10)
    let p12 := fun hu => cl317 hu p11
    let p13 := fun hu => cl160 hu p8
    let p14 := of_not_ne (fun hu => cl2 p13 a2 hu)
    let p15 := fun hu => cl159 p14 hu
    cl90 p3 p12 p15
  have cl378 : col 31 = 2 → col 28 ≠ 1 → col 0 ≠ 1 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl348 hu a0
    let p1 := of_not_ne (fun hu => cl114 hu a1 p0)
    let p2 := fun hu => cl304 hu p1
    let p3 := fun hu => cl309 hu a3
    let p4 := of_not_ne (fun hu => cl82 p2 hu p3)
    let p5 := fun hu => cl302 p4 hu
    let p6 := fun hu => cl224 hu p4
    let p7 := fun hu => cl228 hu a0
    let p8 := of_not_ne (fun hu => cl30 hu p6 p7)
    let p9 := fun hu => cl154 hu p8
    let p10 := of_not_ne (fun hu => cl2 p9 a2 hu)
    let p11 := fun hu => cl159 p10 hu
    let p12 := of_not_ne (fun hu => cl90 hu p5 p11)
    let p13 := fun hu => cl316 p12 hu
    let p14 := fun hu => cl334 hu p1
    let p15 := fun hu => cl162 p10 hu
    let p16 := of_not_ne (fun hu => cl102 p14 hu p15)
    let p17 := fun hu => cl320 hu p16
    let p18 := fun hu => cl324 hu a0
    cl94 p13 p17 p18
  have cl379 : col 28 ≠ 1 → col 29 = 1 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl350 a1 hu
    let p1 := fun hu => cl164 hu a1
    let p2 := fun hu => cl378 hu a0 p1 a2
    let p3 := of_not_ne (fun hu => cl126 hu p0 p2)
    let p4 := fun hu => cl322 hu p3
    let p5 := fun hu => cl327 hu a2
    let p6 := of_not_ne (fun hu => cl94 p4 hu p5)
    let p7 := fun hu => cl317 hu p6
    let p8 := fun hu => cl320 p6 hu
    let p9 := fun hu => cl346 hu p3
    let p10 := of_not_ne (fun hu => cl114 p9 a0 hu)
    let p11 := fun hu => cl336 hu p10
    let p12 := of_not_ne (fun hu => cl102 hu p8 p11)
    let p13 := fun hu => cl160 hu p12
    let p14 := of_not_ne (fun hu => cl2 p13 p1 hu)
    let p15 := fun hu => cl159 p14 hu
    let p16 := of_not_ne (fun hu => cl90 hu p7 p15)
    let p17 := fun hu => cl301 hu p16
    let p18 := fun hu => cl226 hu p3
    let p19 := fun hu => cl156 p14 hu
    let p20 := of_not_ne (fun hu => cl30 p18 hu p19)
    let p21 := fun hu => cl224 p20 hu
    let p22 := fun hu => cl309 hu a2
    cl82 p17 p21 p22
  have cl380 : col 25 = 0 → col 22 ≠ 0 → col 0 ≠ 1 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl319 hu a0
    let p1 := of_not_ne (fun hu => cl94 p0 hu a3)
    let p2 := fun hu => cl317 hu p1
    let p3 := fun hu => cl160 hu a0
    let p4 := of_not_ne (fun hu => cl2 p3 a2 hu)
    let p5 := fun hu => cl159 p4 hu
    cl90 a1 p2 p5
  have cl381 : col 4 = 0 → col 21 ≠ 2 → col 15 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl196 a0 hu
    let p1 := of_not_ne (fun hu => cl86 p0 hu a1)
    let p2 := fun hu => cl212 hu p1
    let p3 := fun hu => cl193 a0 hu
    let p4 := of_not_ne (fun hu => cl62 p3 a2 hu)
    let p5 := fun hu => cl207 hu p4
    cl22 a3 p2 p5
  have cl382 : col 10 = 1 → col 6 ≠ 0 → col 12 ≠ 1 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl230 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu p0 a3)
    let p2 := fun hu => cl232 p1 hu
    let p3 := fun hu => cl215 hu a0
    let p4 := of_not_ne (fun hu => cl26 a1 p3 hu)
    let p5 := fun hu => cl219 p4 hu
    cl50 p2 a2 p5
  have cl383 : col 4 = 2 → col 10 ≠ 0 → col 32 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 1 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl177 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a4 p0)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl382 hu p2 a3 a5
    let p4 := of_not_ne (fun hu => cl42 a1 p3 hu)
    let p5 := fun hu => cl255 p4 hu
    let p6 := of_not_ne (fun hu => cl130 hu a2 p5)
    let p7 := fun hu => cl361 hu p6
    let p8 := fun hu => cl216 hu p4
    let p9 := of_not_ne (fun hu => cl26 p2 hu p8)
    let p10 := fun hu => cl221 p9 hu
    let p11 := fun hu => cl201 a0 hu
    cl122 p7 p10 p11
  have cl384 : col 30 = 0 → col 10 ≠ 0 → col 32 ≠ 1 → col 12 ≠ 1 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl220 hu a0
    let p1 := fun hu => cl382 hu p0 a3 a4
    let p2 := of_not_ne (fun hu => cl42 a1 p1 hu)
    let p3 := fun hu => cl361 a0 hu
    let p4 := of_not_ne (fun hu => cl130 p3 a2 hu)
    cl255 p2 p4
  have cl385 : col 21 = 2 → col 33 ≠ 1 → col 5 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl315 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu a1 p0)
    let p2 := fun hu => cl268 hu p1
    let p3 := fun hu => cl213 hu a0
    let p4 := of_not_ne (fun hu => cl22 a2 hu p3)
    let p5 := fun hu => cl203 p4 hu
    cl54 p2 p5 a3
  have cl386 : col 34 = 1 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl332 hu a0
    let p1 := fun hu => cl188 hu a0
    let p2 := fun hu => cl375 hu
    let p3 := of_not_ne (fun hu => cl14 hu p1 p2)
    let p4 := fun hu => cl184 p3 hu
    let p5 := fun hu => cl372 hu
    let p6 := of_not_ne (fun hu => cl58 p4 hu p5)
    let p7 := fun hu => cl278 p6 hu
    let p8 := fun hu => cl300 hu a2
    let p9 := of_not_ne (fun hu => cl78 hu p7 p8)
    let p10 := fun hu => cl292 hu p9
    let p11 := fun hu => cl275 p6 hu
    let p12 := of_not_ne (fun hu => cl74 p10 p11 hu)
    let p13 := fun hu => cl297 p12 hu
    let p14 := of_not_ne (fun hu => cl98 hu p0 p13)
    let p15 := fun hu => cl328 p14 hu
    let p16 := fun hu => cl360 hu a1
    let p17 := of_not_ne (fun hu => cl118 p15 hu p16)
    let p18 := fun hu => cl356 p17 hu
    let p19 := fun hu => cl208 hu p9
    let p20 := fun hu => cl273 hu a2
    let p21 := fun hu => cl385 hu p18 p19 p20
    let p22 := of_not_ne (fun hu => cl379 hu p17 a1)
    let p23 := fun hu => cl164 hu p17
    let p24 := of_not_ne (fun hu => cl377 p22 hu p23 a1)
    let p25 := fun hu => cl167 p24 hu
    let p26 := fun hu => cl381 hu p21 p25 p19
    let p27 := fun hu => cl257 hu p17
    let p28 := fun hu => cl261 hu a2
    let p29 := of_not_ne (fun hu => cl46 hu p27 p28)
    let p30 := fun hu => cl250 hu p29
    let p31 := fun hu => cl353 p17 hu
    let p32 := fun hu => cl263 hu p17
    let p33 := fun hu => cl182 hu p17
    let p34 := fun hu => cl240 hu a2
    let p35 := fun hu => cl383 hu p30 p31 p32 p33 p34
    let p36 := of_not_ne (fun hu => cl18 p26 hu p35)
    let p37 := fun hu => cl197 p36 hu
    let p38 := of_not_ne (fun hu => cl86 hu p37 p21)
    let p39 := fun hu => cl310 p38 hu
    let p40 := fun hu => cl341 hu p17
    let p41 := fun hu => cl384 hu p30 p31 p32 p34
    let p42 := fun hu => cl200 p36 hu
    let p43 := of_not_ne (fun hu => cl122 p41 p42 hu)
    let p44 := fun hu => cl345 hu p43
    cl110 p39 p40 p44
  have cl387 : col 0 ≠ 1 → col 22 ≠ 0 → col 25 ≠ 1 → col 0 ≠ 0 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl380 hu a1 a0 a4
    let p1 := of_not_ne (fun hu => cl2 a3 a0 hu)
    let p2 := fun hu => cl162 p1 hu
    cl102 p0 a2 p2
  have cl388 : col 1 = 1 → col 31 ≠ 0 → col 0 ≠ 0 → col 23 ≠ 2 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl170 a0 hu
    let p1 := of_not_ne (fun hu => cl82 hu p0 a4)
    let p2 := fun hu => cl223 hu p1
    let p3 := fun hu => cl301 p1 hu
    let p4 := fun hu => cl173 a0 hu
    let p5 := of_not_ne (fun hu => cl387 hu p3 p4 a2 a3)
    let p6 := fun hu => cl155 p5 hu
    let p7 := of_not_ne (fun hu => cl30 p2 p6 hu)
    let p8 := fun hu => cl228 p7 hu
    let p9 := of_not_ne (fun hu => cl126 a1 hu p8)
    let p10 := fun hu => cl323 hu p9
    let p11 := of_not_ne (fun hu => cl94 hu p10 a3)
    let p12 := fun hu => cl319 p11 hu
    let p13 := fun hu => cl304 p1 hu
    let p14 := fun hu => cl347 hu p9
    let p15 := of_not_ne (fun hu => cl114 p13 p14 hu)
    let p16 := fun hu => cl336 hu p15
    cl102 p12 p4 p16
  have cl389 : col 0 = 1 → col 25 ≠ 2 → col 31 ≠ 0 → col 23 ≠ 2 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl155 a0 hu
    let p1 := fun hu => cl161 a0 hu
    let p2 := of_not_ne (fun hu => cl102 hu p1 a1)
    let p3 := fun hu => cl319 hu p2
    let p4 := of_not_ne (fun hu => cl94 p3 hu a3)
    let p5 := fun hu => cl323 p4 hu
    let p6 := of_not_ne (fun hu => cl126 a2 p5 hu)
    let p7 := fun hu => cl228 hu p6
    let p8 := of_not_ne (fun hu => cl30 hu p0 p7)
    let p9 := fun hu => cl223 p8 hu
    let p10 := fun hu => cl334 p2 hu
    let p11 := fun hu => cl348 hu p6
    let p12 := of_not_ne (fun hu => cl114 p10 hu p11)
    let p13 := fun hu => cl305 hu p12
    cl82 p9 p13 a4
  have cl390 : col 0 ≠ 1 → col 31 ≠ 0 → col 0 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl327 hu a3
    let p1 := fun hu => cl309 hu a3
    let p2 := fun hu => cl388 hu a1 a2 p0 p1
    let p3 := fun hu => cl377 hu p2 a0 a3
    let p4 := fun hu => cl378 hu p3 a0 a3
    let p5 := of_not_ne (fun hu => cl126 a1 hu p4)
    let p6 := fun hu => cl227 hu p5
    let p7 := of_not_ne (fun hu => cl2 a2 a0 hu)
    let p8 := fun hu => cl156 p7 hu
    let p9 := of_not_ne (fun hu => cl30 hu p6 p8)
    let p10 := fun hu => cl223 p9 hu
    let p11 := of_not_ne (fun hu => cl82 p10 hu p1)
    let p12 := fun hu => cl323 hu p5
    let p13 := of_not_ne (fun hu => cl94 hu p12 p0)
    let p14 := fun hu => cl316 hu p13
    let p15 := fun hu => cl159 p7 hu
    let p16 := of_not_ne (fun hu => cl90 p14 hu p15)
    cl302 p11 p16
  have cl391 : col 6 = 0 → col 30 ≠ 2 → col 10 ≠ 1 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl220 a0 hu
    let p1 := of_not_ne (fun hu => cl122 p0 hu a1)
    let p2 := fun hu => cl362 p1 hu
    let p3 := fun hu => cl214 a0 hu
    let p4 := of_not_ne (fun hu => cl42 p3 a2 hu)
    let p5 := fun hu => cl255 p4 hu
    cl130 a3 p2 p5
  have cl392 : col 6 = 2 → col 10 ≠ 1 → col 12 ≠ 0 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl216 a0 hu
    let p1 := of_not_ne (fun hu => cl42 hu a1 p0)
    let p2 := fun hu => cl229 hu p1
    let p3 := fun hu => cl219 a0 hu
    let p4 := of_not_ne (fun hu => cl50 a2 hu p3)
    let p5 := fun hu => cl233 hu p4
    cl34 p2 p5 a3
  have cl393 : col 4 = 1 → col 21 ≠ 2 → col 15 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl197 a0 hu
    let p1 := of_not_ne (fun hu => cl86 hu p0 a1)
    let p2 := fun hu => cl211 hu p1
    let p3 := fun hu => cl194 a0 hu
    let p4 := of_not_ne (fun hu => cl62 a2 p3 hu)
    let p5 := fun hu => cl207 hu p4
    cl22 p2 a3 p5
  have cl394 : col 6 = 1 → col 4 ≠ 1 → col 21 ≠ 2 → col 29 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl340 hu a3
    let p1 := fun hu => cl181 hu a3
    let p2 := fun hu => cl179 hu a0
    let p3 := of_not_ne (fun hu => cl10 p1 p2 hu)
    let p4 := fun hu => cl177 p3 hu
    let p5 := of_not_ne (fun hu => cl18 hu a1 p4)
    let p6 := fun hu => cl196 p5 hu
    let p7 := of_not_ne (fun hu => cl86 p6 hu a2)
    let p8 := fun hu => cl311 p7 hu
    let p9 := fun hu => cl199 p5 hu
    let p10 := fun hu => cl221 a0 hu
    let p11 := of_not_ne (fun hu => cl122 p9 p10 hu)
    let p12 := fun hu => cl345 hu p11
    cl110 p0 p8 p12
  have cl395 : col 21 ≠ 2 → col 6 ≠ 2 → col 15 ≠ 0 → col 10 ≠ 1 → col 29 = 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl393 hu a0 a2 a5
    let p1 := fun hu => cl394 hu p0 a0 a4
    let p2 := of_not_ne (fun hu => cl26 hu p1 a1)
    let p3 := fun hu => cl352 a4 hu
    let p4 := of_not_ne (fun hu => cl391 p2 hu a3 p3)
    let p5 := fun hu => cl201 hu p4
    let p6 := of_not_ne (fun hu => cl18 hu p0 p5)
    let p7 := fun hu => cl196 p6 hu
    let p8 := fun hu => cl340 hu a4
    let p9 := fun hu => cl345 hu p4
    let p10 := of_not_ne (fun hu => cl110 p8 hu p9)
    let p11 := fun hu => cl311 hu p10
    cl86 p7 p11 a0
  have cl396 : col 35 = 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl386 hu a0 a1
    let p1 := fun hu => cl376 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl187 hu p2
    let p4 := fun hu => cl375 hu
    let p5 := of_not_ne (fun hu => cl14 p3 hu p4)
    let p6 := fun hu => cl185 p5 hu
    let p7 := fun hu => cl372 hu
    let p8 := of_not_ne (fun hu => cl58 hu p6 p7)
    let p9 := fun hu => cl277 p8 hu
    let p10 := fun hu => cl300 hu a1
    let p11 := of_not_ne (fun hu => cl78 p9 hu p10)
    let p12 := fun hu => cl209 hu p11
    let p13 := fun hu => cl331 hu p2
    let p14 := fun hu => cl274 p8 hu
    let p15 := fun hu => cl293 hu p11
    let p16 := of_not_ne (fun hu => cl74 p14 p15 hu)
    let p17 := fun hu => cl297 p16 hu
    let p18 := of_not_ne (fun hu => cl98 p13 hu p17)
    let p19 := fun hu => cl329 p18 hu
    let p20 := fun hu => cl360 hu a0
    let p21 := of_not_ne (fun hu => cl118 hu p19 p20)
    let p22 := fun hu => cl256 hu p21
    let p23 := fun hu => cl261 hu a1
    let p24 := of_not_ne (fun hu => cl46 p22 hu p23)
    let p25 := fun hu => cl251 hu p24
    let p26 := fun hu => cl262 hu p21
    let p27 := fun hu => cl240 hu a1
    let p28 := fun hu => cl392 hu p25 p26 p27
    let p29 := fun hu => cl349 p21 hu
    let p30 := fun hu => cl163 hu p21
    let p31 := fun hu => cl327 hu a0
    let p32 := fun hu => cl309 hu a0
    let p33 := fun hu => cl388 hu p29 p30 p31 p32
    let p34 := of_not_ne (fun hu => cl390 hu p29 p30 a0)
    let p35 := of_not_ne (fun hu => cl389 p34 hu p29 p31 p32)
    let p36 := fun hu => cl174 hu p35
    let p37 := of_not_ne (fun hu => cl6 hu p33 p36)
    let p38 := fun hu => cl166 p37 hu
    let p39 := of_not_ne (fun hu => cl395 hu p28 p38 p25 p21 p12)
    let p40 := fun hu => cl213 hu p39
    let p41 := of_not_ne (fun hu => cl22 hu p12 p40)
    let p42 := fun hu => cl202 p41 hu
    let p43 := fun hu => cl355 p21 hu
    let p44 := fun hu => cl315 p39 hu
    let p45 := of_not_ne (fun hu => cl134 p43 hu p44)
    let p46 := fun hu => cl269 hu p45
    let p47 := fun hu => cl273 hu a1
    cl54 p42 p46 p47
  have cl397 : col 20 = 1 → col 25 = 2 → col 31 ≠ 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl308 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a3)
    let p2 := fun hu => cl325 hu p1
    let p3 := fun hu => cl321 hu a1
    let p4 := of_not_ne (fun hu => cl94 p2 hu p3)
    let p5 := fun hu => cl305 a0 hu
    let p6 := fun hu => cl336 a1 hu
    let p7 := of_not_ne (fun hu => cl114 hu p5 p6)
    let p8 := fun hu => cl346 p7 hu
    let p9 := of_not_ne (fun hu => cl126 p8 hu a2)
    cl323 p4 p9
  have cl398 : col 0 = 1 → col 1 = 0 → col 31 ≠ 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl158 a0 hu
    let p1 := fun hu => cl169 a1 hu
    let p2 := fun hu => cl172 a1 hu
    let p3 := fun hu => cl161 a0 hu
    let p4 := of_not_ne (fun hu => cl102 p2 p3 hu)
    let p5 := fun hu => cl397 hu p4 a2 a3
    let p6 := of_not_ne (fun hu => cl82 p1 p5 hu)
    let p7 := fun hu => cl303 p6 hu
    let p8 := of_not_ne (fun hu => cl90 hu p0 p7)
    let p9 := fun hu => cl316 p8 hu
    let p10 := fun hu => cl321 hu p4
    let p11 := of_not_ne (fun hu => cl94 p9 hu p10)
    let p12 := fun hu => cl155 a0 hu
    let p13 := fun hu => cl225 hu p6
    let p14 := of_not_ne (fun hu => cl30 hu p12 p13)
    let p15 := fun hu => cl226 p14 hu
    let p16 := of_not_ne (fun hu => cl126 p15 hu a2)
    cl323 p11 p16
  have cl399 : col 25 = 2 → col 22 ≠ 0 → col 7 ≠ 0 → col 20 ≠ 0 → col 31 ≠ 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl397 hu a0 a4 a5
    let p1 := of_not_ne (fun hu => cl82 a3 p0 hu)
    let p2 := fun hu => cl303 p1 hu
    let p3 := of_not_ne (fun hu => cl90 a1 hu p2)
    let p4 := fun hu => cl317 p3 hu
    let p5 := fun hu => cl321 hu a0
    let p6 := of_not_ne (fun hu => cl94 hu p4 p5)
    let p7 := fun hu => cl225 hu p1
    let p8 := of_not_ne (fun hu => cl30 a2 hu p7)
    let p9 := fun hu => cl227 p8 hu
    let p10 := of_not_ne (fun hu => cl126 hu p9 a4)
    cl322 p6 p10
  have cl400 : col 23 = 0 → col 7 ≠ 0 → col 20 ≠ 0 → col 31 ≠ 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl322 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 hu a3)
    let p2 := fun hu => cl227 hu p1
    let p3 := of_not_ne (fun hu => cl30 a1 p2 hu)
    let p4 := fun hu => cl325 a0 hu
    let p5 := of_not_ne (fun hu => cl142 p4 hu a4)
    let p6 := fun hu => cl308 hu p5
    let p7 := of_not_ne (fun hu => cl82 a2 p6 hu)
    cl225 p3 p7
  have cl401 : col 1 = 0 → col 29 = 2 → col 35 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl172 a0 hu
    let p1 := fun hu => cl351 a1 hu
    let p2 := fun hu => cl398 hu a0 p1 a2
    let p3 := fun hu => cl165 hu a1
    let p4 := of_not_ne (fun hu => cl2 hu p2 p3)
    let p5 := fun hu => cl157 p4 hu
    let p6 := fun hu => cl154 p4 hu
    let p7 := fun hu => cl169 a0 hu
    let p8 := fun hu => cl399 hu p5 p6 p7 p1 a2
    let p9 := of_not_ne (fun hu => cl102 p0 hu p8)
    let p10 := fun hu => cl335 p9 hu
    let p11 := fun hu => cl400 hu p6 p7 p1 a2
    let p12 := fun hu => cl320 hu p9
    let p13 := of_not_ne (fun hu => cl94 p11 p12 hu)
    let p14 := fun hu => cl318 hu p13
    let p15 := of_not_ne (fun hu => cl90 p5 hu p14)
    let p16 := fun hu => cl302 hu p15
    let p17 := of_not_ne (fun hu => cl82 p7 p16 hu)
    let p18 := fun hu => cl306 p17 hu
    let p19 := of_not_ne (fun hu => cl114 hu p10 p18)
    let p20 := fun hu => cl346 p19 hu
    let p21 := fun hu => cl225 hu p17
    let p22 := of_not_ne (fun hu => cl30 p6 hu p21)
    let p23 := fun hu => cl227 p22 hu
    cl126 p20 p23 p1
  have cl402 : col 23 = 2 → col 1 = 1 → col 29 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl173 a1 hu
    let p1 := fun hu => cl321 a0 hu
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl160 hu p2
    let p4 := fun hu => cl165 hu a2
    let p5 := of_not_ne (fun hu => cl2 p3 hu p4)
    let p6 := fun hu => cl155 p5 hu
    let p7 := fun hu => cl158 p5 hu
    let p8 := fun hu => cl318 hu a0
    let p9 := of_not_ne (fun hu => cl90 hu p7 p8)
    let p10 := fun hu => cl301 hu p9
    let p11 := fun hu => cl170 a1 hu
    let p12 := of_not_ne (fun hu => cl82 p10 p11 hu)
    let p13 := fun hu => cl225 hu p12
    let p14 := of_not_ne (fun hu => cl30 hu p6 p13)
    let p15 := fun hu => cl226 p14 hu
    let p16 := fun hu => cl334 p2 hu
    let p17 := fun hu => cl306 p12 hu
    let p18 := of_not_ne (fun hu => cl114 p16 hu p17)
    let p19 := fun hu => cl347 p18 hu
    let p20 := fun hu => cl324 a0 hu
    cl126 p15 p19 p20
  have cl403 : col 31 = 1 → col 20 = 2 → col 23 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl227 hu a0
    let p1 := fun hu => cl225 hu a1
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl154 hu p2
    let p4 := of_not_ne (fun hu => cl2 p3 hu a3)
    let p5 := fun hu => cl323 hu a0
    let p6 := of_not_ne (fun hu => cl94 hu p5 a2)
    let p7 := fun hu => cl316 hu p6
    let p8 := fun hu => cl303 a1 hu
    let p9 := of_not_ne (fun hu => cl90 p7 hu p8)
    cl158 p4 p9
  have cl404 : col 20 = 2 → col 23 ≠ 2 → col 29 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl165 hu a2
    let p1 := fun hu => cl403 hu a0 a1 p0
    let p2 := fun hu => cl351 a2 hu
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := fun hu => cl226 hu p3
    let p5 := fun hu => cl225 hu a0
    let p6 := of_not_ne (fun hu => cl30 p4 hu p5)
    let p7 := fun hu => cl155 hu p6
    let p8 := of_not_ne (fun hu => cl2 hu p7 p0)
    let p9 := fun hu => cl322 hu p3
    let p10 := of_not_ne (fun hu => cl94 p9 hu a1)
    let p11 := fun hu => cl317 hu p10
    let p12 := fun hu => cl303 a0 hu
    let p13 := of_not_ne (fun hu => cl90 hu p11 p12)
    cl157 p8 p13
  have cl405 : col 1 = 1 → col 29 = 2 → col 35 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl170 a0 hu
    let p1 := fun hu => cl402 hu a0 a1
    let p2 := fun hu => cl404 hu p1 a1
    let p3 := of_not_ne (fun hu => cl82 hu p0 p2)
    let p4 := fun hu => cl304 p3 hu
    let p5 := fun hu => cl307 p3 hu
    let p6 := of_not_ne (fun hu => cl142 p5 hu a2)
    let p7 := fun hu => cl326 hu p6
    let p8 := of_not_ne (fun hu => cl94 hu p7 p1)
    let p9 := fun hu => cl322 p8 hu
    let p10 := fun hu => cl351 a1 hu
    let p11 := of_not_ne (fun hu => cl126 p9 hu p10)
    let p12 := fun hu => cl347 hu p11
    let p13 := fun hu => cl319 p8 hu
    let p14 := fun hu => cl173 a0 hu
    let p15 := of_not_ne (fun hu => cl102 p13 p14 hu)
    let p16 := fun hu => cl336 p15 hu
    cl114 p4 p12 p16
  have cl406 : col 5 = 0 → col 21 = 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl202 a0 hu
    let p1 := fun hu => cl273 hu a2
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl266 p2 hu
    let p4 := fun hu => cl269 p2 hu
    let p5 := fun hu => cl315 a1 hu
    let p6 := of_not_ne (fun hu => cl134 hu p4 p5)
    let p7 := fun hu => cl355 hu p6
    let p8 := fun hu => cl208 a0 hu
    let p9 := fun hu => cl300 hu a2
    let p10 := of_not_ne (fun hu => cl78 p8 hu p9)
    let p11 := fun hu => cl278 hu p10
    let p12 := fun hu => cl372 hu
    let p13 := of_not_ne (fun hu => cl58 hu p11 p12)
    let p14 := fun hu => cl184 hu p13
    let p15 := fun hu => cl375 hu
    let p16 := of_not_ne (fun hu => cl14 p14 hu p15)
    let p17 := fun hu => cl188 p16 hu
    let p18 := fun hu => cl376 hu
    let p19 := of_not_ne (fun hu => cl138 hu p17 p18)
    let p20 := fun hu => cl331 hu p19
    let p21 := fun hu => cl274 p13 hu
    let p22 := fun hu => cl293 hu p10
    let p23 := of_not_ne (fun hu => cl74 p21 p22 hu)
    let p24 := fun hu => cl297 p23 hu
    let p25 := of_not_ne (fun hu => cl98 p20 hu p24)
    let p26 := fun hu => cl329 p25 hu
    let p27 := of_not_ne (fun hu => cl118 p7 p26 hu)
    let p28 := fun hu => cl285 hu p27
    let p29 := of_not_ne (fun hu => cl66 hu p3 p28)
    let p30 := fun hu => cl235 hu p29
    let p31 := fun hu => cl240 hu a2
    let p32 := of_not_ne (fun hu => cl34 p30 hu p31)
    let p33 := fun hu => cl230 p32 hu
    let p34 := fun hu => cl233 p32 hu
    let p35 := fun hu => cl264 hu p27
    let p36 := of_not_ne (fun hu => cl50 hu p34 p35)
    let p37 := fun hu => cl217 hu p36
    let p38 := fun hu => cl205 a0 hu
    let p39 := fun hu => cl396 hu a2
    let p40 := fun hu => cl401 hu p27 p39
    let p41 := fun hu => cl405 hu p27 p39
    let p42 := of_not_ne (fun hu => cl6 p40 p41 hu)
    let p43 := fun hu => cl168 p42 hu
    let p44 := of_not_ne (fun hu => cl62 p38 hu p43)
    let p45 := fun hu => cl194 hu p44
    let p46 := fun hu => cl198 hu a1
    let p47 := of_not_ne (fun hu => cl18 hu p45 p46)
    let p48 := fun hu => cl175 hu p47
    let p49 := fun hu => cl183 hu p27
    let p50 := of_not_ne (fun hu => cl10 p48 hu p49)
    let p51 := fun hu => cl179 p50 hu
    let p52 := of_not_ne (fun hu => cl26 p37 p51 hu)
    let p53 := fun hu => cl216 p52 hu
    let p54 := of_not_ne (fun hu => cl42 hu p33 p53)
    let p55 := fun hu => cl253 p54 hu
    let p56 := fun hu => cl199 p47 hu
    let p57 := fun hu => cl222 p52 hu
    let p58 := of_not_ne (fun hu => cl122 p56 hu p57)
    let p59 := fun hu => cl362 p58 hu
    let p60 := fun hu => cl354 p27 hu
    cl130 p55 p59 p60
  have cl407 : col 21 = 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl406 hu a0 a1
    let p1 := fun hu => cl213 hu a0
    let p2 := of_not_ne (fun hu => cl22 p0 hu p1)
    let p3 := fun hu => cl206 p2 hu
    let p4 := fun hu => cl209 p2 hu
    let p5 := fun hu => cl300 hu a1
    let p6 := of_not_ne (fun hu => cl78 hu p4 p5)
    let p7 := fun hu => cl277 hu p6
    let p8 := fun hu => cl372 hu
    let p9 := of_not_ne (fun hu => cl58 p7 hu p8)
    let p10 := fun hu => cl185 hu p9
    let p11 := fun hu => cl375 hu
    let p12 := of_not_ne (fun hu => cl14 hu p10 p11)
    let p13 := fun hu => cl187 p12 hu
    let p14 := fun hu => cl376 hu
    let p15 := of_not_ne (fun hu => cl138 p13 hu p14)
    let p16 := fun hu => cl332 hu p15
    let p17 := fun hu => cl292 hu p6
    let p18 := fun hu => cl275 p9 hu
    let p19 := of_not_ne (fun hu => cl74 p17 p18 hu)
    let p20 := fun hu => cl297 p19 hu
    let p21 := of_not_ne (fun hu => cl98 hu p16 p20)
    let p22 := fun hu => cl328 p21 hu
    let p23 := fun hu => cl273 hu a1
    let p24 := of_not_ne (fun hu => cl385 a0 hu p0 p23)
    let p25 := fun hu => cl356 hu p24
    let p26 := of_not_ne (fun hu => cl118 p22 p25 hu)
    let p27 := fun hu => cl396 hu a1
    let p28 := fun hu => cl401 hu p26 p27
    let p29 := fun hu => cl405 hu p26 p27
    let p30 := of_not_ne (fun hu => cl6 p28 p29 hu)
    let p31 := fun hu => cl168 p30 hu
    let p32 := of_not_ne (fun hu => cl62 hu p3 p31)
    let p33 := fun hu => cl193 hu p32
    let p34 := fun hu => cl198 hu a0
    let p35 := of_not_ne (fun hu => cl18 p33 hu p34)
    let p36 := fun hu => cl200 p35 hu
    let p37 := fun hu => cl176 hu p35
    let p38 := fun hu => cl183 hu p26
    let p39 := of_not_ne (fun hu => cl10 hu p37 p38)
    let p40 := fun hu => cl178 p39 hu
    let p41 := fun hu => cl203 p2 hu
    let p42 := of_not_ne (fun hu => cl54 hu p41 p23)
    let p43 := fun hu => cl265 p42 hu
    let p44 := fun hu => cl285 hu p26
    let p45 := of_not_ne (fun hu => cl66 p43 hu p44)
    let p46 := fun hu => cl236 hu p45
    let p47 := fun hu => cl240 hu a1
    let p48 := of_not_ne (fun hu => cl34 hu p46 p47)
    let p49 := fun hu => cl232 p48 hu
    let p50 := fun hu => cl264 hu p26
    let p51 := of_not_ne (fun hu => cl50 p49 hu p50)
    let p52 := fun hu => cl218 hu p51
    let p53 := of_not_ne (fun hu => cl26 p40 p52 hu)
    let p54 := fun hu => cl222 p53 hu
    let p55 := of_not_ne (fun hu => cl122 hu p36 p54)
    let p56 := fun hu => cl361 p55 hu
    let p57 := of_not_ne (fun hu => cl392 p53 hu p49 p47)
    let p58 := fun hu => cl254 p57 hu
    let p59 := fun hu => cl354 p26 hu
    cl130 p56 p58 p59
  have cl408 : col 6 = 2 → col 12 ≠ 0 → col 30 ≠ 1 → col 32 ≠ 2 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl222 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu a2 p0)
    let p2 := fun hu => cl361 p1 hu
    let p3 := of_not_ne (fun hu => cl392 a0 hu a1 a4)
    let p4 := fun hu => cl254 p3 hu
    cl130 p2 p4 a3
  have cl410 : col 12 = 1 → col 6 ≠ 2 → col 29 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl218 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu p0 a1)
    let p2 := fun hu => cl220 p1 hu
    let p3 := fun hu => cl233 hu a0
    let p4 := fun hu => cl240 hu a3
    let p5 := of_not_ne (fun hu => cl34 hu p3 p4)
    let p6 := fun hu => cl235 p5 hu
    let p7 := fun hu => cl285 hu a2
    let p8 := of_not_ne (fun hu => cl66 p6 hu p7)
    let p9 := fun hu => cl266 hu p8
    let p10 := fun hu => cl273 hu a3
    let p11 := of_not_ne (fun hu => cl54 hu p9 p10)
    let p12 := fun hu => cl268 p11 hu
    let p13 := fun hu => cl357 a2 hu
    let p14 := of_not_ne (fun hu => cl134 p12 hu p13)
    let p15 := fun hu => cl314 hu p14
    let p16 := fun hu => cl407 hu a3
    let p17 := of_not_ne (fun hu => cl86 hu p15 p16)
    let p18 := fun hu => cl310 p17 hu
    let p19 := fun hu => cl342 hu a2
    let p20 := of_not_ne (fun hu => cl110 p18 hu p19)
    let p21 := fun hu => cl344 p20 hu
    let p22 := fun hu => cl196 hu p17
    let p23 := fun hu => cl178 hu p1
    let p24 := fun hu => cl183 hu a2
    let p25 := of_not_ne (fun hu => cl10 p23 hu p24)
    let p26 := fun hu => cl176 p25 hu
    let p27 := of_not_ne (fun hu => cl18 p22 p26 hu)
    let p28 := fun hu => cl201 p27 hu
    cl122 p2 p21 p28
  have cl411 : col 6 ≠ 2 → col 29 = 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl410 hu a0 a1 a2
    let p1 := fun hu => cl264 hu a1
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl232 hu p2
    let p4 := fun hu => cl240 hu a2
    let p5 := of_not_ne (fun hu => cl34 p3 hu p4)
    let p6 := fun hu => cl236 p5 hu
    let p7 := fun hu => cl285 hu a1
    let p8 := of_not_ne (fun hu => cl66 hu p6 p7)
    let p9 := fun hu => cl265 hu p8
    let p10 := fun hu => cl273 hu a2
    let p11 := of_not_ne (fun hu => cl54 p9 hu p10)
    let p12 := fun hu => cl269 p11 hu
    let p13 := fun hu => cl357 a1 hu
    let p14 := of_not_ne (fun hu => cl134 hu p12 p13)
    let p15 := fun hu => cl313 hu p14
    let p16 := fun hu => cl407 hu a2
    let p17 := of_not_ne (fun hu => cl86 p15 hu p16)
    let p18 := fun hu => cl311 p17 hu
    let p19 := fun hu => cl342 hu a1
    let p20 := of_not_ne (fun hu => cl110 hu p18 p19)
    let p21 := fun hu => cl343 p20 hu
    let p22 := fun hu => cl217 hu p2
    let p23 := of_not_ne (fun hu => cl26 p22 hu a0)
    let p24 := fun hu => cl221 p23 hu
    let p25 := fun hu => cl179 hu p23
    let p26 := fun hu => cl183 hu a1
    let p27 := of_not_ne (fun hu => cl10 hu p25 p26)
    let p28 := fun hu => cl175 p27 hu
    let p29 := fun hu => cl197 hu p17
    let p30 := of_not_ne (fun hu => cl18 p28 p29 hu)
    let p31 := fun hu => cl201 p30 hu
    cl122 p21 p24 p31
  have cl412 : col 12 = 0 → col 29 = 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := fun hu => cl240 hu a2
    let p2 := of_not_ne (fun hu => cl34 p0 hu p1)
    let p3 := fun hu => cl236 p2 hu
    let p4 := fun hu => cl285 hu a1
    let p5 := of_not_ne (fun hu => cl66 hu p3 p4)
    let p6 := fun hu => cl265 hu p5
    let p7 := fun hu => cl273 hu a2
    let p8 := of_not_ne (fun hu => cl54 p6 hu p7)
    let p9 := fun hu => cl269 p8 hu
    let p10 := fun hu => cl357 a1 hu
    let p11 := of_not_ne (fun hu => cl134 hu p9 p10)
    let p12 := fun hu => cl313 hu p11
    let p13 := fun hu => cl407 hu a2
    let p14 := of_not_ne (fun hu => cl86 p12 hu p13)
    let p15 := fun hu => cl217 hu a0
    let p16 := fun hu => cl51 a0 hu
    let p17 := fun hu => cl382 hu p15 p16 p1
    let p18 := of_not_ne (fun hu => cl411 hu a1 a2)
    let p19 := fun hu => cl216 p18 hu
    let p20 := of_not_ne (fun hu => cl42 hu p17 p19)
    let p21 := fun hu => cl253 p20 hu
    let p22 := fun hu => cl354 a1 hu
    let p23 := of_not_ne (fun hu => cl130 p21 hu p22)
    let p24 := fun hu => cl362 hu p23
    let p25 := fun hu => cl222 p18 hu
    let p26 := of_not_ne (fun hu => cl122 hu p24 p25)
    let p27 := fun hu => cl343 hu p26
    let p28 := fun hu => cl342 hu a1
    let p29 := of_not_ne (fun hu => cl110 p27 hu p28)
    cl311 p14 p29
  have cl413 : col 29 = 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl412 hu a0 a1
    let p1 := fun hu => cl264 hu a0
    let p2 := of_not_ne (fun hu => cl50 p0 hu p1)
    let p3 := fun hu => cl233 hu p2
    let p4 := fun hu => cl240 hu a1
    let p5 := of_not_ne (fun hu => cl34 hu p3 p4)
    let p6 := fun hu => cl235 p5 hu
    let p7 := fun hu => cl285 hu a0
    let p8 := of_not_ne (fun hu => cl66 p6 hu p7)
    let p9 := fun hu => cl266 hu p8
    let p10 := fun hu => cl273 hu a1
    let p11 := of_not_ne (fun hu => cl54 hu p9 p10)
    let p12 := fun hu => cl268 p11 hu
    let p13 := of_not_ne (fun hu => cl411 hu a0 a1)
    let p14 := fun hu => cl354 a0 hu
    let p15 := of_not_ne (fun hu => cl408 p13 p0 hu p14 p4)
    let p16 := fun hu => cl344 hu p15
    let p17 := fun hu => cl342 hu a0
    let p18 := of_not_ne (fun hu => cl110 hu p16 p17)
    let p19 := fun hu => cl310 hu p18
    let p20 := fun hu => cl407 hu a1
    let p21 := of_not_ne (fun hu => cl86 p19 hu p20)
    let p22 := fun hu => cl314 p21 hu
    let p23 := fun hu => cl357 a0 hu
    cl134 p12 p22 p23
  have cl414 : col 29 = 0 → col 10 ≠ 0 → col 32 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl256 hu a0
    let p1 := of_not_ne (fun hu => cl46 p0 hu a3)
    let p2 := fun hu => cl251 hu p1
    let p3 := fun hu => cl352 a0 hu
    let p4 := of_not_ne (fun hu => cl130 p3 a2 hu)
    let p5 := fun hu => cl255 hu p4
    cl42 a1 p2 p5
  have cl415 : col 25 = 0 → col 20 = 1 → col 29 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl224 hu a1
    let p1 := fun hu => cl160 hu a0
    let p2 := fun hu => cl164 hu a2
    let p3 := of_not_ne (fun hu => cl2 p1 p2 hu)
    let p4 := fun hu => cl156 p3 hu
    let p5 := of_not_ne (fun hu => cl30 hu p0 p4)
    let p6 := fun hu => cl350 a2 hu
    let p7 := fun hu => cl334 a0 hu
    let p8 := fun hu => cl305 a1 hu
    let p9 := of_not_ne (fun hu => cl114 p7 p8 hu)
    let p10 := fun hu => cl348 p9 hu
    let p11 := of_not_ne (fun hu => cl126 hu p6 p10)
    cl226 p5 p11
  have cl416 : col 1 = 2 → col 23 ≠ 0 → col 20 ≠ 0 → col 29 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl171 a0 hu
    let p1 := of_not_ne (fun hu => cl82 a2 hu p0)
    let p2 := fun hu => cl302 p1 hu
    let p3 := fun hu => cl415 hu p1 a3
    let p4 := fun hu => cl174 a0 hu
    let p5 := of_not_ne (fun hu => cl102 p3 hu p4)
    let p6 := fun hu => cl320 hu p5
    let p7 := of_not_ne (fun hu => cl94 a1 p6 hu)
    let p8 := fun hu => cl318 hu p7
    let p9 := of_not_ne (fun hu => cl90 hu p2 p8)
    let p10 := fun hu => cl157 hu p9
    let p11 := fun hu => cl164 hu a3
    let p12 := of_not_ne (fun hu => cl2 p10 p11 hu)
    let p13 := fun hu => cl350 a3 hu
    let p14 := fun hu => cl324 p7 hu
    let p15 := of_not_ne (fun hu => cl126 hu p13 p14)
    let p16 := fun hu => cl226 hu p15
    let p17 := fun hu => cl224 hu p1
    let p18 := of_not_ne (fun hu => cl30 p16 p17 hu)
    cl156 p12 p18
  have cl417 : col 31 = 0 → col 20 = 1 → col 25 ≠ 0 → col 29 = 1 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl164 hu a3
    let p1 := fun hu => cl226 hu a0
    let p2 := fun hu => cl224 hu a1
    let p3 := of_not_ne (fun hu => cl30 p1 p2 hu)
    let p4 := fun hu => cl156 hu p3
    let p5 := of_not_ne (fun hu => cl2 hu p0 p4)
    let p6 := fun hu => cl157 p5 hu
    let p7 := fun hu => cl302 a1 hu
    let p8 := fun hu => cl322 hu a0
    let p9 := fun hu => cl128 a0 hu
    let p10 := fun hu => cl397 a1 hu p9 a4
    let p11 := of_not_ne (fun hu => cl102 a2 hu p10)
    let p12 := fun hu => cl320 hu p11
    let p13 := of_not_ne (fun hu => cl94 p8 p12 hu)
    let p14 := fun hu => cl318 hu p13
    cl90 p6 p7 p14
  have cl418 : col 20 = 1 → col 25 ≠ 0 → col 29 = 1 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl224 hu a0
    let p1 := fun hu => cl417 hu a0 a1 a2 a3
    let p2 := fun hu => cl350 a2 hu
    let p3 := of_not_ne (fun hu => cl126 p1 p2 hu)
    let p4 := fun hu => cl228 hu p3
    let p5 := of_not_ne (fun hu => cl30 hu p0 p4)
    let p6 := fun hu => cl154 hu p5
    let p7 := fun hu => cl164 hu a2
    let p8 := of_not_ne (fun hu => cl2 p6 p7 hu)
    let p9 := fun hu => cl308 a0 hu
    let p10 := of_not_ne (fun hu => cl142 hu p9 a3)
    let p11 := fun hu => cl325 hu p10
    let p12 := fun hu => cl324 hu p3
    let p13 := of_not_ne (fun hu => cl94 p11 hu p12)
    let p14 := fun hu => cl320 p13 hu
    let p15 := of_not_ne (fun hu => cl102 a1 p14 hu)
    cl162 p8 p15
  have cl419 : col 23 = 1 → col 22 ≠ 2 → col 25 ≠ 0 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl317 hu a0
    let p1 := of_not_ne (fun hu => cl90 hu p0 a1)
    let p2 := fun hu => cl157 hu p1
    let p3 := fun hu => cl320 a0 hu
    let p4 := of_not_ne (fun hu => cl102 a2 p3 hu)
    let p5 := fun hu => cl162 hu p4
    cl2 p2 a3 p5
  have cl420 : col 25 ≠ 0 → col 29 = 1 → col 35 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl350 a1 hu
    let p1 := fun hu => cl359 a1 hu
    let p2 := of_not_ne (fun hu => cl142 hu p1 a2)
    let p3 := fun hu => cl325 hu p2
    let p4 := fun hu => cl307 hu p2
    let p5 := fun hu => cl418 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => cl82 p4 p5 hu)
    let p7 := fun hu => cl303 p6 hu
    let p8 := fun hu => cl164 hu a1
    let p9 := fun hu => cl419 hu p7 a0 p8
    let p10 := of_not_ne (fun hu => cl94 p3 p9 hu)
    let p11 := fun hu => cl324 p10 hu
    let p12 := of_not_ne (fun hu => cl126 hu p0 p11)
    let p13 := fun hu => cl346 hu p12
    let p14 := fun hu => cl321 p10 hu
    let p15 := of_not_ne (fun hu => cl102 a0 hu p14)
    let p16 := fun hu => cl335 p15 hu
    let p17 := fun hu => cl306 p6 hu
    cl114 p13 p16 p17
  have cl421 : col 10 ≠ 0 → col 30 = 1 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl362 a1 hu
    let p1 := fun hu => cl261 hu a2
    let p2 := fun hu => cl414 hu a0 p0 p1
    let p3 := fun hu => cl413 hu a2
    let p4 := of_not_ne (fun hu => cl118 p2 hu p3)
    let p5 := fun hu => cl329 hu p4
    let p6 := fun hu => cl200 hu a1
    let p7 := fun hu => cl263 hu p4
    let p8 := fun hu => cl182 hu p4
    let p9 := fun hu => cl240 hu a2
    let p10 := fun hu => cl383 hu a0 p0 p7 p8 p9
    let p11 := of_not_ne (fun hu => cl18 hu p6 p10)
    let p12 := fun hu => cl407 hu a2
    let p13 := fun hu => cl396 hu a2
    let p14 := of_not_ne (fun hu => cl420 hu p4 p13)
    let p15 := fun hu => cl172 hu p14
    let p16 := fun hu => cl319 hu p14
    let p17 := fun hu => cl359 p4 hu
    let p18 := of_not_ne (fun hu => cl142 hu p17 p13)
    let p19 := fun hu => cl307 hu p18
    let p20 := fun hu => cl416 hu p16 p19 p4
    let p21 := of_not_ne (fun hu => cl6 p15 hu p20)
    let p22 := fun hu => cl167 p21 hu
    let p23 := of_not_ne (fun hu => cl381 p11 p12 p22 hu)
    let p24 := fun hu => cl208 p23 hu
    let p25 := fun hu => cl300 hu a2
    let p26 := of_not_ne (fun hu => cl78 p24 hu p25)
    let p27 := fun hu => cl278 hu p26
    let p28 := fun hu => cl372 hu
    let p29 := of_not_ne (fun hu => cl58 hu p27 p28)
    let p30 := fun hu => cl274 p29 hu
    let p31 := fun hu => cl293 hu p26
    let p32 := of_not_ne (fun hu => cl74 p30 p31 hu)
    let p33 := fun hu => cl297 p32 hu
    let p34 := of_not_ne (fun hu => cl98 hu p5 p33)
    let p35 := fun hu => cl184 hu p29
    let p36 := fun hu => cl375 hu
    let p37 := of_not_ne (fun hu => cl14 p35 hu p36)
    let p38 := fun hu => cl188 p37 hu
    let p39 := fun hu => cl376 hu
    let p40 := of_not_ne (fun hu => cl138 hu p38 p39)
    cl331 p34 p40
  have cl422 : col 30 = 1 → col 12 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl421 hu a0 a2)
    let p1 := fun hu => cl214 hu p0
    let p2 := fun hu => cl221 hu a0
    let p3 := fun hu => cl43 p0 hu
    let p4 := fun hu => cl240 hu a2
    let p5 := fun hu => cl392 hu p3 a1 p4
    cl26 p1 p2 p5
  have cl423 : col 25 = 0 → col 23 ≠ 1 → col 20 ≠ 1 → col 31 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl334 a0 hu
    let p1 := fun hu => cl319 hu a0
    let p2 := of_not_ne (fun hu => cl94 p1 a1 hu)
    let p3 := fun hu => cl324 p2 hu
    let p4 := of_not_ne (fun hu => cl126 a3 hu p3)
    let p5 := fun hu => cl347 hu p4
    let p6 := of_not_ne (fun hu => cl114 p0 p5 hu)
    let p7 := fun hu => cl306 hu p6
    let p8 := of_not_ne (fun hu => cl82 hu a2 p7)
    let p9 := fun hu => cl301 p8 hu
    let p10 := fun hu => cl318 hu p2
    let p11 := of_not_ne (fun hu => cl90 p9 hu p10)
    let p12 := fun hu => cl158 hu p11
    let p13 := fun hu => cl223 hu p8
    let p14 := fun hu => cl227 hu p4
    let p15 := of_not_ne (fun hu => cl30 p13 p14 hu)
    let p16 := fun hu => cl156 hu p15
    cl2 a4 p12 p16
  have cl424 : col 19 = 0 → col 24 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl292 hu a0
    let p1 := fun hu => cl277 hu a0
    let p2 := fun hu => cl372 hu
    let p3 := of_not_ne (fun hu => cl58 p1 hu p2)
    let p4 := fun hu => cl275 p3 hu
    let p5 := of_not_ne (fun hu => cl74 p0 p4 hu)
    let p6 := fun hu => cl297 p5 hu
    let p7 := of_not_ne (fun hu => cl98 a1 hu p6)
    let p8 := fun hu => cl185 hu p3
    let p9 := fun hu => cl375 hu
    let p10 := of_not_ne (fun hu => cl14 hu p8 p9)
    let p11 := fun hu => cl187 p10 hu
    let p12 := fun hu => cl376 hu
    let p13 := of_not_ne (fun hu => cl138 p11 hu p12)
    cl332 p7 p13
  have cl425 : col 23 = 2 → col 1 ≠ 0 → col 25 ≠ 0 → col 20 ≠ 1 → col 31 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl324 a0 hu
    let p1 := of_not_ne (fun hu => cl126 a4 hu p0)
    let p2 := fun hu => cl227 hu p1
    let p3 := fun hu => cl321 a0 hu
    let p4 := of_not_ne (fun hu => cl102 a2 hu p3)
    let p5 := fun hu => cl161 hu p4
    let p6 := of_not_ne (fun hu => cl2 a5 p5 hu)
    let p7 := fun hu => cl156 p6 hu
    let p8 := of_not_ne (fun hu => cl30 hu p2 p7)
    let p9 := fun hu => cl173 hu p4
    let p10 := of_not_ne (fun hu => cl6 a1 p9 hu)
    let p11 := fun hu => cl171 p10 hu
    let p12 := of_not_ne (fun hu => cl82 hu a3 p11)
    cl223 p8 p12
  have cl426 : col 20 = 0 → col 23 ≠ 2 → col 1 ≠ 0 → col 25 ≠ 0 → col 31 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl223 hu a0
    let p1 := fun hu => cl84 a0 hu
    let p2 := fun hu => cl388 hu a4 a5 a1 p1
    let p3 := of_not_ne (fun hu => cl6 a2 p2 hu)
    let p4 := fun hu => cl174 p3 hu
    let p5 := fun hu => cl389 hu p4 a4 a1 p1
    let p6 := of_not_ne (fun hu => cl2 a5 p5 hu)
    let p7 := fun hu => cl156 p6 hu
    let p8 := of_not_ne (fun hu => cl30 p0 hu p7)
    let p9 := fun hu => cl227 p8 hu
    let p10 := fun hu => cl304 a0 hu
    let p11 := of_not_ne (fun hu => cl102 a3 hu p4)
    let p12 := fun hu => cl335 p11 hu
    let p13 := of_not_ne (fun hu => cl114 p10 p12 hu)
    let p14 := fun hu => cl348 p13 hu
    cl126 a4 p9 p14
  have cl427 : col 10 = 0 → col 12 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl250 a0 hu
    let p1 := fun hu => cl261 hu a2
    let p2 := of_not_ne (fun hu => cl46 p0 hu p1)
    let p3 := fun hu => cl257 p2 hu
    let p4 := fun hu => cl413 hu a2
    let p5 := of_not_ne (fun hu => cl118 hu p3 p4)
    let p6 := fun hu => cl358 p5 hu
    let p7 := fun hu => cl396 hu a2
    let p8 := of_not_ne (fun hu => cl142 p6 hu p7)
    let p9 := fun hu => cl326 hu p8
    let p10 := fun hu => cl214 hu a0
    let p11 := fun hu => cl43 a0 hu
    let p12 := fun hu => cl240 hu a2
    let p13 := fun hu => cl392 hu p11 a1 p12
    let p14 := of_not_ne (fun hu => cl26 p10 hu p13)
    let p15 := fun hu => cl407 hu a2
    let p16 := of_not_ne (fun hu => cl394 p14 hu p15 p5)
    let p17 := fun hu => cl328 hu p5
    let p18 := fun hu => cl424 hu p17
    let p19 := fun hu => cl300 hu a2
    let p20 := of_not_ne (fun hu => cl78 p18 hu p19)
    let p21 := fun hu => cl209 hu p20
    let p22 := of_not_ne (fun hu => cl393 p16 p15 hu p21)
    let p23 := fun hu => cl166 hu p22
    let p24 := fun hu => cl308 hu p8
    let p25 := fun hu => cl349 p5 hu
    let p26 := fun hu => cl163 hu p5
    let p27 := fun hu => cl423 hu p9 p24 p25 p26
    let p28 := fun hu => cl425 hu p23 p27 p24 p25 p26
    let p29 := of_not_ne (fun hu => cl94 hu p9 p28)
    let p30 := fun hu => cl316 hu p29
    let p31 := fun hu => cl426 hu p28 p23 p27 p25 p26
    let p32 := of_not_ne (fun hu => cl82 p31 p24 hu)
    let p33 := fun hu => cl303 p32 hu
    let p34 := of_not_ne (fun hu => cl90 p30 hu p33)
    let p35 := fun hu => cl158 hu p34
    let p36 := fun hu => cl171 hu p32
    let p37 := of_not_ne (fun hu => cl6 p23 hu p36)
    let p38 := fun hu => cl173 p37 hu
    cl387 p35 p30 p38 p26 p28
  have cl428 : col 29 = 0 → col 12 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl358 a0 hu
    let p1 := fun hu => cl396 hu a2
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl326 hu p2
    let p4 := fun hu => cl407 hu a2
    let p5 := fun hu => cl256 hu a0
    let p6 := fun hu => cl261 hu a2
    let p7 := of_not_ne (fun hu => cl46 p5 hu p6)
    let p8 := fun hu => cl251 hu p7
    let p9 := fun hu => cl240 hu a2
    let p10 := fun hu => cl392 hu p8 a1 p9
    let p11 := fun hu => cl328 hu a0
    let p12 := fun hu => cl424 hu p11
    let p13 := fun hu => cl300 hu a2
    let p14 := of_not_ne (fun hu => cl78 p12 hu p13)
    let p15 := fun hu => cl209 hu p14
    let p16 := of_not_ne (fun hu => cl395 p4 p10 hu p8 a0 p15)
    let p17 := fun hu => cl166 hu p16
    let p18 := fun hu => cl308 hu p2
    let p19 := fun hu => cl349 a0 hu
    let p20 := fun hu => cl163 hu a0
    let p21 := fun hu => cl423 hu p3 p18 p19 p20
    let p22 := fun hu => cl425 hu p17 p21 p18 p19 p20
    let p23 := of_not_ne (fun hu => cl94 hu p3 p22)
    let p24 := fun hu => cl316 hu p23
    let p25 := fun hu => cl426 hu p22 p17 p21 p19 p20
    let p26 := of_not_ne (fun hu => cl82 p25 p18 hu)
    let p27 := fun hu => cl303 p26 hu
    let p28 := of_not_ne (fun hu => cl90 p24 hu p27)
    let p29 := fun hu => cl158 hu p28
    let p30 := fun hu => cl171 hu p26
    let p31 := of_not_ne (fun hu => cl6 p17 hu p30)
    let p32 := fun hu => cl173 p31 hu
    cl387 p29 p24 p32 p20 p22
  have cl429 : col 12 ≠ 0 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl428 hu a0 a1
    let p1 := fun hu => cl413 hu a1
    let p2 := of_not_ne (fun hu => cl118 p0 hu p1)
    let p3 := fun hu => cl329 hu p2
    let p4 := fun hu => cl341 hu p2
    let p5 := fun hu => cl427 hu a0 a1
    let p6 := fun hu => cl353 p2 hu
    let p7 := fun hu => cl263 hu p2
    let p8 := fun hu => cl240 hu a1
    let p9 := fun hu => cl384 hu p5 p6 p7 p8
    let p10 := fun hu => cl422 hu a0 a1
    let p11 := of_not_ne (fun hu => cl122 p9 p10 hu)
    let p12 := fun hu => cl345 hu p11
    let p13 := of_not_ne (fun hu => cl110 hu p4 p12)
    let p14 := fun hu => cl310 hu p13
    let p15 := fun hu => cl407 hu a1
    let p16 := of_not_ne (fun hu => cl86 p14 hu p15)
    let p17 := fun hu => cl197 hu p16
    let p18 := fun hu => cl182 hu p2
    let p19 := fun hu => cl383 hu p5 p6 p7 p18 p8
    let p20 := of_not_ne (fun hu => cl18 hu p17 p19)
    let p21 := fun hu => cl396 hu a1
    let p22 := of_not_ne (fun hu => cl420 hu p2 p21)
    let p23 := fun hu => cl172 hu p22
    let p24 := fun hu => cl319 hu p22
    let p25 := fun hu => cl359 p2 hu
    let p26 := of_not_ne (fun hu => cl142 hu p25 p21)
    let p27 := fun hu => cl307 hu p26
    let p28 := fun hu => cl416 hu p24 p27 p2
    let p29 := of_not_ne (fun hu => cl6 p23 hu p28)
    let p30 := fun hu => cl167 p29 hu
    let p31 := of_not_ne (fun hu => cl381 p20 p15 p30 hu)
    let p32 := fun hu => cl208 p31 hu
    let p33 := fun hu => cl300 hu a1
    let p34 := of_not_ne (fun hu => cl78 p32 hu p33)
    let p35 := fun hu => cl278 hu p34
    let p36 := fun hu => cl372 hu
    let p37 := of_not_ne (fun hu => cl58 hu p35 p36)
    let p38 := fun hu => cl274 p37 hu
    let p39 := fun hu => cl293 hu p34
    let p40 := of_not_ne (fun hu => cl74 p38 p39 hu)
    let p41 := fun hu => cl297 p40 hu
    let p42 := of_not_ne (fun hu => cl98 hu p3 p41)
    let p43 := fun hu => cl184 hu p37
    let p44 := fun hu => cl375 hu
    let p45 := of_not_ne (fun hu => cl14 p43 hu p44)
    let p46 := fun hu => cl188 p45 hu
    let p47 := fun hu => cl376 hu
    let p48 := of_not_ne (fun hu => cl138 hu p46 p47)
    cl331 p42 p48
  have cl430 : col 36 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl429 hu a0)
    let p1 := fun hu => cl262 p0 hu
    let p2 := fun hu => cl413 hu a0
    let p3 := of_not_ne (fun hu => cl118 p1 hu p2)
    let p4 := fun hu => cl329 hu p3
    let p5 := fun hu => cl341 hu p3
    let p6 := fun hu => cl257 hu p3
    let p7 := fun hu => cl261 hu a0
    let p8 := of_not_ne (fun hu => cl46 hu p6 p7)
    let p9 := fun hu => cl250 hu p8
    let p10 := fun hu => cl353 p3 hu
    let p11 := fun hu => cl51 p0 hu
    let p12 := fun hu => cl240 hu a0
    let p13 := fun hu => cl384 hu p9 p10 p11 p12
    let p14 := fun hu => cl421 p9 hu a0
    let p15 := of_not_ne (fun hu => cl122 p13 p14 hu)
    let p16 := fun hu => cl345 hu p15
    let p17 := of_not_ne (fun hu => cl110 hu p5 p16)
    let p18 := fun hu => cl310 hu p17
    let p19 := fun hu => cl407 hu a0
    let p20 := of_not_ne (fun hu => cl86 p18 hu p19)
    let p21 := fun hu => cl197 hu p20
    let p22 := fun hu => cl182 hu p3
    let p23 := fun hu => cl383 hu p9 p10 p11 p22 p12
    let p24 := of_not_ne (fun hu => cl18 hu p21 p23)
    let p25 := fun hu => cl396 hu a0
    let p26 := of_not_ne (fun hu => cl420 hu p3 p25)
    let p27 := fun hu => cl172 hu p26
    let p28 := fun hu => cl319 hu p26
    let p29 := fun hu => cl359 p3 hu
    let p30 := of_not_ne (fun hu => cl142 hu p29 p25)
    let p31 := fun hu => cl307 hu p30
    let p32 := fun hu => cl416 hu p28 p31 p3
    let p33 := of_not_ne (fun hu => cl6 p27 hu p32)
    let p34 := fun hu => cl167 p33 hu
    let p35 := of_not_ne (fun hu => cl381 p24 p19 p34 hu)
    let p36 := fun hu => cl208 p35 hu
    let p37 := fun hu => cl300 hu a0
    let p38 := of_not_ne (fun hu => cl78 p36 hu p37)
    let p39 := fun hu => cl278 hu p38
    let p40 := fun hu => cl372 hu
    let p41 := of_not_ne (fun hu => cl58 hu p39 p40)
    let p42 := fun hu => cl274 p41 hu
    let p43 := fun hu => cl293 hu p38
    let p44 := of_not_ne (fun hu => cl74 p42 p43 hu)
    let p45 := fun hu => cl297 p44 hu
    let p46 := of_not_ne (fun hu => cl98 hu p4 p45)
    let p47 := fun hu => cl184 hu p41
    let p48 := fun hu => cl375 hu
    let p49 := of_not_ne (fun hu => cl14 p47 hu p48)
    let p50 := fun hu => cl188 p49 hu
    let p51 := fun hu => cl376 hu
    let p52 := of_not_ne (fun hu => cl138 hu p50 p51)
    cl331 p46 p52
  have cl431 : col 19 = 1 → col 24 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl278 hu a0
    let p1 := fun hu => cl372 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl274 p2 hu
    let p4 := fun hu => cl293 hu a0
    let p5 := of_not_ne (fun hu => cl74 p3 p4 hu)
    let p6 := fun hu => cl297 p5 hu
    let p7 := of_not_ne (fun hu => cl98 hu a1 p6)
    let p8 := fun hu => cl184 hu p2
    let p9 := fun hu => cl375 hu
    let p10 := of_not_ne (fun hu => cl14 p8 hu p9)
    let p11 := fun hu => cl188 p10 hu
    let p12 := fun hu => cl376 hu
    let p13 := of_not_ne (fun hu => cl138 hu p11 p12)
    cl331 p7 p13
  have cl432 : col 8 ≠ 2 → col 10 ≠ 0 → col 19 = 0 → col 33 ≠ 1 → col 32 ≠ 1 → col 27 ≠ 1 → col 16 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl208 hu a2
    let p1 := fun hu => cl298 a2 hu
    let p2 := fun hu => cl430 hu
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl239 hu p3
    let p5 := of_not_ne (fun hu => cl34 hu p4 a0)
    let p6 := fun hu => cl235 p5 hu
    let p7 := of_not_ne (fun hu => cl66 p6 a6 hu)
    let p8 := fun hu => cl267 hu p7
    let p9 := fun hu => cl385 hu a3 p0 p8
    let p10 := fun hu => cl381 hu p9 a9 p0
    let p11 := fun hu => cl383 hu a1 a4 a7 a8 a0
    let p12 := of_not_ne (fun hu => cl18 p10 hu p11)
    let p13 := fun hu => cl197 p12 hu
    let p14 := of_not_ne (fun hu => cl86 hu p13 p9)
    let p15 := fun hu => cl310 p14 hu
    let p16 := fun hu => cl384 hu a1 a4 a7 a0
    let p17 := fun hu => cl200 p12 hu
    let p18 := of_not_ne (fun hu => cl122 p16 p17 hu)
    let p19 := fun hu => cl345 hu p18
    cl110 p15 a5 p19
  have cl433 : col 10 ≠ 0 → col 19 = 0 → col 33 ≠ 1 → col 32 ≠ 1 → col 27 ≠ 1 → col 16 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl432 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
    let p1 := fun hu => cl237 p0 hu
    let p2 := of_not_ne (fun hu => cl66 hu a5 p1)
    let p3 := fun hu => cl265 hu p2
    let p4 := fun hu => cl298 a1 hu
    let p5 := fun hu => cl430 hu
    let p6 := of_not_ne (fun hu => cl146 p4 hu p5)
    let p7 := fun hu => cl272 hu p6
    let p8 := of_not_ne (fun hu => cl54 p3 p7 hu)
    let p9 := fun hu => cl270 p8 hu
    let p10 := of_not_ne (fun hu => cl134 hu a2 p9)
    let p11 := fun hu => cl313 hu p10
    let p12 := fun hu => cl208 hu a1
    let p13 := fun hu => cl204 hu p8
    let p14 := of_not_ne (fun hu => cl22 p12 hu p13)
    let p15 := fun hu => cl212 p14 hu
    let p16 := of_not_ne (fun hu => cl86 p11 p15 hu)
    let p17 := fun hu => cl312 p16 hu
    let p18 := of_not_ne (fun hu => cl110 hu a4 p17)
    let p19 := fun hu => cl343 p18 hu
    let p20 := fun hu => cl234 p0 hu
    let p21 := of_not_ne (fun hu => cl50 hu a6 p20)
    let p22 := fun hu => cl217 hu p21
    let p23 := fun hu => cl231 p0 hu
    let p24 := of_not_ne (fun hu => cl42 a0 hu p23)
    let p25 := fun hu => cl215 hu p24
    let p26 := of_not_ne (fun hu => cl26 p22 p25 hu)
    let p27 := fun hu => cl180 hu p26
    let p28 := of_not_ne (fun hu => cl10 hu a7 p27)
    let p29 := fun hu => cl175 p28 hu
    let p30 := fun hu => cl198 hu p16
    let p31 := of_not_ne (fun hu => cl18 p29 hu p30)
    let p32 := fun hu => cl200 p31 hu
    let p33 := fun hu => cl222 p26 hu
    cl122 p19 p32 p33
  have cl434 : col 19 = 0 → col 33 ≠ 1 → col 32 ≠ 1 → col 27 ≠ 1 → col 16 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl433 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p1 := fun hu => cl229 hu p0
    let p2 := fun hu => cl298 a0 hu
    let p3 := fun hu => cl430 hu
    let p4 := of_not_ne (fun hu => cl146 p2 hu p3)
    let p5 := fun hu => cl239 hu p4
    let p6 := of_not_ne (fun hu => cl34 p1 p5 hu)
    let p7 := fun hu => cl237 p6 hu
    let p8 := of_not_ne (fun hu => cl66 hu a4 p7)
    let p9 := fun hu => cl265 hu p8
    let p10 := fun hu => cl272 hu p4
    let p11 := of_not_ne (fun hu => cl54 p9 p10 hu)
    let p12 := fun hu => cl270 p11 hu
    let p13 := of_not_ne (fun hu => cl134 hu a1 p12)
    let p14 := fun hu => cl313 hu p13
    let p15 := fun hu => cl208 hu a0
    let p16 := fun hu => cl204 hu p11
    let p17 := of_not_ne (fun hu => cl22 p15 hu p16)
    let p18 := fun hu => cl212 p17 hu
    let p19 := of_not_ne (fun hu => cl86 p14 p18 hu)
    let p20 := fun hu => cl312 p19 hu
    let p21 := of_not_ne (fun hu => cl110 hu a3 p20)
    let p22 := fun hu => cl343 p21 hu
    let p23 := fun hu => cl253 p0 hu
    let p24 := of_not_ne (fun hu => cl130 p23 a2 hu)
    let p25 := fun hu => cl363 hu p24
    let p26 := of_not_ne (fun hu => cl122 p22 hu p25)
    let p27 := fun hu => cl200 hu p26
    let p28 := fun hu => cl198 hu p19
    let p29 := of_not_ne (fun hu => cl18 hu p27 p28)
    let p30 := fun hu => cl175 hu p29
    let p31 := fun hu => cl214 hu p0
    let p32 := fun hu => cl221 hu p26
    let p33 := of_not_ne (fun hu => cl26 p31 p32 hu)
    let p34 := fun hu => cl180 hu p33
    cl10 p30 a6 p34
  have cl435 : col 21 = 2 → col 10 = 0 → col 29 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl341 hu a2
    let p1 := fun hu => cl312 a0 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl343 p2 hu
    let p4 := fun hu => cl253 a1 hu
    let p5 := fun hu => cl353 a2 hu
    let p6 := of_not_ne (fun hu => cl130 p4 p5 hu)
    let p7 := fun hu => cl363 hu p6
    let p8 := of_not_ne (fun hu => cl122 p3 hu p7)
    let p9 := fun hu => cl200 hu p8
    let p10 := fun hu => cl198 hu a0
    let p11 := of_not_ne (fun hu => cl18 hu p9 p10)
    let p12 := fun hu => cl175 hu p11
    let p13 := fun hu => cl182 hu a2
    let p14 := fun hu => cl214 hu a1
    let p15 := fun hu => cl221 hu p8
    let p16 := of_not_ne (fun hu => cl26 p14 p15 hu)
    let p17 := fun hu => cl180 hu p16
    cl10 p12 p13 p17
  have cl436 : col 5 = 1 → col 13 ≠ 0 → col 21 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl212 a0 hu
    let p1 := of_not_ne (fun hu => cl86 hu p0 a2)
    let p2 := fun hu => cl313 p1 hu
    let p3 := fun hu => cl203 a0 hu
    let p4 := of_not_ne (fun hu => cl54 a1 p3 hu)
    let p5 := fun hu => cl270 p4 hu
    cl134 p2 a3 p5
  have cl437 : col 4 = 0 → col 30 ≠ 2 → col 6 ≠ 0 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl199 a0 hu
    let p1 := of_not_ne (fun hu => cl122 p0 hu a1)
    let p2 := fun hu => cl221 hu p1
    let p3 := fun hu => cl175 hu a0
    let p4 := of_not_ne (fun hu => cl10 p3 a3 hu)
    let p5 := fun hu => cl180 p4 hu
    cl26 a2 p2 p5
  have cl438 : col 13 = 0 → col 8 ≠ 0 → col 16 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl271 a0 hu
    let p1 := fun hu => cl430 hu
    let p2 := of_not_ne (fun hu => cl146 p0 hu p1)
    let p3 := fun hu => cl239 hu p2
    let p4 := fun hu => cl265 a0 hu
    let p5 := of_not_ne (fun hu => cl66 p4 a2 hu)
    let p6 := fun hu => cl237 hu p5
    cl34 a1 p3 p6
  have cl439 : col 10 = 0 → col 29 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl253 a0 hu
    let p1 := fun hu => cl353 a1 hu
    let p2 := of_not_ne (fun hu => cl130 p0 p1 hu)
    let p3 := fun hu => cl363 hu p2
    let p4 := fun hu => cl214 hu a0
    let p5 := fun hu => cl182 hu a1
    let p6 := fun hu => cl437 hu p3 p4 p5
    let p7 := fun hu => cl435 hu a0 a1
    let p8 := fun hu => cl229 hu a0
    let p9 := fun hu => cl284 hu a1
    let p10 := fun hu => cl438 hu p8 p9
    let p11 := fun hu => cl356 a1 hu
    let p12 := fun hu => cl436 hu p10 p7 p11
    let p13 := fun hu => cl341 hu a1
    let p14 := fun hu => cl263 hu a1
    let p15 := fun hu => cl434 hu p11 p1 p13 p9 p14 p5 a2
    let p16 := fun hu => cl329 hu a1
    let p17 := fun hu => cl431 hu p16
    let p18 := of_not_ne (fun hu => cl78 p15 p17 hu)
    let p19 := fun hu => cl210 hu p18
    let p20 := of_not_ne (fun hu => cl22 hu p12 p19)
    let p21 := fun hu => cl205 p20 hu
    let p22 := fun hu => cl393 hu p7 p21 p12
    let p23 := of_not_ne (fun hu => cl18 p6 p22 hu)
    let p24 := of_not_ne (fun hu => cl62 p21 a2 hu)
    cl195 p23 p24
  have cl440 : col 8 = 1 → col 10 ≠ 0 → col 11 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl239 a0 hu
    let p1 := fun hu => cl430 hu
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl259 hu p2
    let p4 := fun hu => cl230 a0 hu
    let p5 := of_not_ne (fun hu => cl42 a1 p4 hu)
    let p6 := fun hu => cl252 p5 hu
    cl46 p3 a2 p6
  have cl441 : col 8 = 2 → col 6 ≠ 2 → col 10 ≠ 0 → col 12 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl234 a0 hu
    let p1 := of_not_ne (fun hu => cl50 hu a3 p0)
    let p2 := fun hu => cl217 hu p1
    let p3 := fun hu => cl231 a0 hu
    let p4 := of_not_ne (fun hu => cl42 a2 hu p3)
    let p5 := fun hu => cl215 hu p4
    cl26 p2 p5 a1
  have cl442 : col 5 ≠ 1 → col 21 ≠ 2 → col 8 ≠ 1 → col 10 ≠ 0 → col 5 ≠ 2 → col 16 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl22 hu a0 a4)
    let p1 := fun hu => cl202 p0 hu
    let p2 := fun hu => cl205 p0 hu
    let p3 := fun hu => cl393 hu a1 p2 a0
    let p4 := of_not_ne (fun hu => cl62 p2 a8 hu)
    let p5 := fun hu => cl195 hu p4
    let p6 := of_not_ne (fun hu => cl18 hu p3 p5)
    let p7 := fun hu => cl175 hu p6
    let p8 := of_not_ne (fun hu => cl10 p7 a7 hu)
    let p9 := fun hu => cl180 p8 hu
    let p10 := fun hu => cl441 hu p9 a3 a6
    let p11 := of_not_ne (fun hu => cl34 hu a2 p10)
    let p12 := fun hu => cl238 p11 hu
    let p13 := fun hu => cl430 hu
    let p14 := of_not_ne (fun hu => cl146 p12 hu p13)
    let p15 := fun hu => cl272 hu p14
    let p16 := fun hu => cl235 p11 hu
    let p17 := of_not_ne (fun hu => cl66 p16 a5 hu)
    let p18 := fun hu => cl267 hu p17
    cl54 p1 p15 p18
  have cl443 : col 21 ≠ 2 → col 8 ≠ 1 → col 10 ≠ 0 → col 5 ≠ 2 → col 33 ≠ 1 → col 32 ≠ 1 → col 27 ≠ 1 → col 16 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl442 hu a0 a1 a2 a3 a7 a8 a9 a10)
    let p1 := of_not_ne (fun hu => cl436 p0 hu a0 a4)
    let p2 := of_not_ne (fun hu => cl438 p1 hu a7)
    let p3 := fun hu => cl36 p2 hu
    let p4 := fun hu => cl384 hu a2 a5 a8 p3
    let p5 := fun hu => cl23 hu p0
    let p6 := fun hu => cl381 hu a0 a10 p5
    let p7 := fun hu => cl383 hu a2 a5 a8 a9 p3
    let p8 := of_not_ne (fun hu => cl18 p6 hu p7)
    let p9 := fun hu => cl200 p8 hu
    let p10 := fun hu => cl212 p0 hu
    let p11 := of_not_ne (fun hu => cl86 hu p10 a0)
    let p12 := fun hu => cl310 p11 hu
    let p13 := of_not_ne (fun hu => cl110 p12 a6 hu)
    let p14 := fun hu => cl345 p13 hu
    cl122 p4 p9 p14
  have cl444 : col 8 = 0 → col 13 ≠ 0 → col 16 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl238 a0 hu
    let p1 := fun hu => cl232 a0 hu
    let p2 := fun hu => cl429 p1 hu
    let p3 := of_not_ne (fun hu => cl146 p0 hu p2)
    let p4 := fun hu => cl272 hu p3
    let p5 := fun hu => cl235 a0 hu
    let p6 := of_not_ne (fun hu => cl66 p5 a2 hu)
    let p7 := fun hu => cl267 hu p6
    cl54 a1 p4 p7
  have cl445 : col 8 ≠ 1 → col 15 ≠ 1 → col 10 ≠ 0 → col 5 ≠ 2 → col 33 ≠ 1 → col 32 ≠ 1 → col 27 ≠ 1 → col 16 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl443 hu a0 a2 a3 a4 a5 a6 a7 a8 a9 a1)
    let p1 := fun hu => cl315 p0 hu
    let p2 := of_not_ne (fun hu => cl134 hu a4 p1)
    let p3 := fun hu => cl268 hu p2
    let p4 := fun hu => cl444 hu p3 a7
    let p5 := of_not_ne (fun hu => cl34 p4 a0 hu)
    let p6 := of_not_ne (fun hu => cl441 p5 hu a2 a8)
    let p7 := fun hu => cl222 p6 hu
    let p8 := fun hu => cl28 hu p6
    let p9 := fun hu => cl437 hu p7 p8 a9
    let p10 := fun hu => cl198 hu p0
    let p11 := of_not_ne (fun hu => cl18 p9 hu p10)
    let p12 := fun hu => cl312 p0 hu
    let p13 := of_not_ne (fun hu => cl110 hu a6 p12)
    let p14 := fun hu => cl343 p13 hu
    let p15 := of_not_ne (fun hu => cl122 p14 hu p7)
    cl200 p11 p15
  have cl446 : col 1 = 1 → col 20 ≠ 0 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl170 a0 hu
    let p1 := of_not_ne (fun hu => cl82 a1 p0 hu)
    let p2 := fun hu => cl309 p1 hu
    let p3 := fun hu => cl405 a0 hu p2
    let p4 := of_not_ne (fun hu => cl118 a2 hu p3)
    let p5 := fun hu => cl167 a0 hu
    let p6 := fun hu => cl439 hu p4 p5
    let p7 := fun hu => cl257 hu p4
    let p8 := fun hu => cl440 hu p6 p7
    let p9 := fun hu => cl356 p4 hu
    let p10 := fun hu => cl353 p4 hu
    let p11 := fun hu => cl341 hu p4
    let p12 := fun hu => cl284 hu p4
    let p13 := fun hu => cl263 hu p4
    let p14 := fun hu => cl182 hu p4
    let p15 := of_not_ne (fun hu => cl445 p8 p5 p6 hu p9 p10 p11 p12 p13 p14)
    let p16 := fun hu => cl434 hu p9 p10 p11 p12 p13 p14 p5
    let p17 := fun hu => cl329 hu p4
    let p18 := fun hu => cl431 hu p17
    let p19 := of_not_ne (fun hu => cl78 p16 p18 hu)
    cl210 p15 p19
  have cl447 : col 30 = 1 → col 21 ≠ 1 → col 4 ≠ 0 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl344 hu a0
    let p1 := of_not_ne (fun hu => cl110 hu p0 a3)
    let p2 := fun hu => cl310 hu p1
    let p3 := fun hu => cl200 hu a0
    let p4 := of_not_ne (fun hu => cl18 a2 p3 hu)
    let p5 := fun hu => cl198 p4 hu
    cl86 p2 a1 p5
  have cl448 : col 10 = 1 → col 15 = 0 → col 13 ≠ 0 → col 29 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl215 hu a0
    let p1 := fun hu => cl254 a0 hu
    let p2 := fun hu => cl354 a3 hu
    let p3 := of_not_ne (fun hu => cl130 hu p1 p2)
    let p4 := fun hu => cl361 hu p3
    let p5 := fun hu => cl205 hu a1
    let p6 := fun hu => cl251 a0 hu
    let p7 := fun hu => cl258 hu a3
    let p8 := of_not_ne (fun hu => cl46 hu p6 p7)
    let p9 := fun hu => cl259 p8 hu
    let p10 := fun hu => cl413 a3 hu
    let p11 := of_not_ne (fun hu => cl146 p9 hu p10)
    let p12 := fun hu => cl272 hu p11
    let p13 := of_not_ne (fun hu => cl54 a2 p12 hu)
    let p14 := fun hu => cl204 hu p13
    let p15 := of_not_ne (fun hu => cl22 p5 hu p14)
    let p16 := fun hu => cl212 p15 hu
    let p17 := fun hu => cl193 hu a1
    let p18 := fun hu => cl342 hu a3
    let p19 := fun hu => cl447 hu p16 p17 p18
    let p20 := of_not_ne (fun hu => cl122 p4 p19 hu)
    let p21 := fun hu => cl222 hu p20
    let p22 := of_not_ne (fun hu => cl26 hu p0 p21)
    let p23 := fun hu => cl178 hu p22
    let p24 := fun hu => cl201 hu p20
    let p25 := of_not_ne (fun hu => cl18 p17 hu p24)
    let p26 := fun hu => cl176 hu p25
    let p27 := fun hu => cl183 hu a3
    cl10 p23 p26 p27
  have cl449 : col 24 = 0 → col 18 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl331 a0 hu
    let p1 := fun hu => cl376 hu
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl188 hu p2
    let p4 := fun hu => cl375 hu
    let p5 := of_not_ne (fun hu => cl14 hu p3 p4)
    let p6 := fun hu => cl295 hu a0
    let p7 := of_not_ne (fun hu => cl74 p6 hu a1)
    let p8 := fun hu => cl275 hu p7
    let p9 := fun hu => cl372 hu
    let p10 := of_not_ne (fun hu => cl58 hu p8 p9)
    cl184 p5 p10
  have cl450 : col 18 ≠ 2 → col 24 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl449 hu a0
    let p1 := of_not_ne (fun hu => cl98 p0 hu a1)
    let p2 := fun hu => cl332 p1 hu
    let p3 := fun hu => cl376 hu
    let p4 := of_not_ne (fun hu => cl138 hu p2 p3)
    let p5 := fun hu => cl187 hu p4
    let p6 := fun hu => cl375 hu
    let p7 := of_not_ne (fun hu => cl14 p5 hu p6)
    let p8 := fun hu => cl296 hu p1
    let p9 := of_not_ne (fun hu => cl74 hu p8 a0)
    let p10 := fun hu => cl274 hu p9
    let p11 := fun hu => cl372 hu
    let p12 := of_not_ne (fun hu => cl58 p10 hu p11)
    cl185 p7 p12
  have cl451 : col 15 = 0 → col 10 ≠ 0 → col 16 = 0 → col 29 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl265 hu a2
    let p1 := fun hu => cl205 hu a0
    let p2 := fun hu => cl235 hu a2
    let p3 := fun hu => cl448 hu a0 p0 a3
    let p4 := of_not_ne (fun hu => cl42 a1 p3 hu)
    let p5 := fun hu => cl231 hu p4
    let p6 := of_not_ne (fun hu => cl34 p2 hu p5)
    let p7 := fun hu => cl239 p6 hu
    let p8 := fun hu => cl413 a3 hu
    let p9 := of_not_ne (fun hu => cl146 hu p7 p8)
    let p10 := fun hu => cl298 hu p9
    let p11 := fun hu => cl330 hu a3
    let p12 := of_not_ne (fun hu => cl450 hu p11)
    let p13 := fun hu => cl294 p12 hu
    let p14 := of_not_ne (fun hu => cl78 p10 hu p13)
    let p15 := fun hu => cl209 hu p14
    let p16 := of_not_ne (fun hu => cl22 p1 p15 hu)
    let p17 := fun hu => cl204 p16 hu
    let p18 := of_not_ne (fun hu => cl54 p0 hu p17)
    let p19 := fun hu => cl269 p18 hu
    let p20 := fun hu => cl357 a3 hu
    let p21 := of_not_ne (fun hu => cl134 hu p19 p20)
    let p22 := fun hu => cl313 hu p21
    let p23 := fun hu => cl213 p16 hu
    let p24 := of_not_ne (fun hu => cl86 p22 hu p23)
    let p25 := fun hu => cl311 p24 hu
    let p26 := fun hu => cl342 hu a3
    let p27 := of_not_ne (fun hu => cl110 hu p25 p26)
    let p28 := fun hu => cl343 p27 hu
    let p29 := fun hu => cl233 p6 hu
    let p30 := fun hu => cl264 hu a3
    let p31 := of_not_ne (fun hu => cl50 hu p29 p30)
    let p32 := fun hu => cl217 hu p31
    let p33 := fun hu => cl216 hu p4
    let p34 := of_not_ne (fun hu => cl26 p32 hu p33)
    let p35 := fun hu => cl221 p34 hu
    let p36 := fun hu => cl193 hu a0
    let p37 := fun hu => cl197 hu p24
    let p38 := of_not_ne (fun hu => cl18 p36 p37 hu)
    let p39 := fun hu => cl201 p38 hu
    cl122 p28 p35 p39
  have cl452 : col 21 = 0 → col 5 ≠ 1 → col 13 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl313 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a3)
    let p2 := fun hu => cl269 hu p1
    let p3 := fun hu => cl211 hu a0
    let p4 := of_not_ne (fun hu => cl22 p3 a1 hu)
    let p5 := fun hu => cl204 p4 hu
    cl54 a2 p2 p5
  have cl453 : col 10 = 2 → col 6 ≠ 1 → col 8 ≠ 0 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl216 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a1 p0)
    let p2 := fun hu => cl217 p1 hu
    let p3 := fun hu => cl231 hu a0
    let p4 := of_not_ne (fun hu => cl34 a2 hu p3)
    let p5 := fun hu => cl233 p4 hu
    cl50 p2 p5 a3
  have cl454 : col 36 = 1 → col 5 ≠ 1 → col 13 ≠ 0 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl299 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu p0 a3)
    let p2 := fun hu => cl208 hu p1
    let p3 := fun hu => cl272 hu a0
    let p4 := of_not_ne (fun hu => cl54 a2 p3 hu)
    let p5 := fun hu => cl204 hu p4
    cl22 p2 a1 p5
  have cl455 : col 10 ≠ 0 → col 16 = 0 → col 29 = 2 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl451 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl62 p0 hu a3)
    let p2 := fun hu => cl206 hu p1
    let p3 := fun hu => cl265 hu a1
    let p4 := fun hu => cl330 hu a2
    let p5 := of_not_ne (fun hu => cl450 hu p4)
    let p6 := fun hu => cl294 p5 hu
    let p7 := fun hu => cl454 hu p2 p3 p6
    let p8 := fun hu => cl413 a2 hu
    let p9 := of_not_ne (fun hu => cl146 hu p7 p8)
    let p10 := fun hu => cl259 hu p9
    let p11 := fun hu => cl258 hu a2
    let p12 := of_not_ne (fun hu => cl46 p10 hu p11)
    let p13 := fun hu => cl251 hu p12
    let p14 := of_not_ne (fun hu => cl42 a0 p13 hu)
    let p15 := fun hu => cl235 hu a1
    let p16 := fun hu => cl264 hu a2
    let p17 := of_not_ne (fun hu => cl453 p14 hu p15 p16)
    let p18 := fun hu => cl221 p17 hu
    let p19 := fun hu => cl179 hu p17
    let p20 := fun hu => cl183 hu a2
    let p21 := of_not_ne (fun hu => cl10 hu p19 p20)
    let p22 := fun hu => cl175 p21 hu
    let p23 := fun hu => cl194 hu p1
    let p24 := of_not_ne (fun hu => cl18 p22 p23 hu)
    let p25 := fun hu => cl201 p24 hu
    let p26 := of_not_ne (fun hu => cl122 hu p18 p25)
    let p27 := fun hu => cl343 hu p26
    let p28 := fun hu => cl357 a2 hu
    let p29 := fun hu => cl452 hu p2 p3 p28
    let p30 := fun hu => cl198 p24 hu
    let p31 := of_not_ne (fun hu => cl86 p29 hu p30)
    let p32 := fun hu => cl311 p31 hu
    let p33 := fun hu => cl342 hu a2
    cl110 p27 p32 p33
  have cl456 : col 4 = 2 → col 21 ≠ 0 → col 30 ≠ 1 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl201 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu a2 p0)
    let p2 := fun hu => cl343 hu p1
    let p3 := fun hu => cl198 a0 hu
    let p4 := of_not_ne (fun hu => cl86 a1 hu p3)
    let p5 := fun hu => cl311 p4 hu
    cl110 p2 p5 a3
  have cl457 : col 4 = 0 → col 30 ≠ 1 → col 6 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl175 hu a0
    let p1 := of_not_ne (fun hu => cl10 p0 hu a3)
    let p2 := fun hu => cl179 p1 hu
    let p3 := fun hu => cl199 a0 hu
    let p4 := of_not_ne (fun hu => cl122 p3 a1 hu)
    let p5 := fun hu => cl222 hu p4
    cl26 a2 p2 p5
  have cl458 : col 16 = 0 → col 29 = 2 → col 15 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl455 hu a0 a1 a2)
    let p1 := fun hu => cl253 p0 hu
    let p2 := fun hu => cl354 a1 hu
    let p3 := of_not_ne (fun hu => cl130 p1 hu p2)
    let p4 := fun hu => cl362 hu p3
    let p5 := fun hu => cl214 hu p0
    let p6 := fun hu => cl183 hu a1
    let p7 := fun hu => cl457 hu p4 p5 p6
    let p8 := fun hu => cl250 p0 hu
    let p9 := fun hu => cl258 hu a1
    let p10 := of_not_ne (fun hu => cl46 p8 hu p9)
    let p11 := fun hu => cl260 p10 hu
    let p12 := fun hu => cl413 a1 hu
    let p13 := of_not_ne (fun hu => cl146 hu p11 p12)
    let p14 := fun hu => cl298 hu p13
    let p15 := fun hu => cl330 hu a1
    let p16 := of_not_ne (fun hu => cl450 hu p15)
    let p17 := fun hu => cl294 p16 hu
    let p18 := of_not_ne (fun hu => cl78 p14 hu p17)
    let p19 := fun hu => cl209 hu p18
    let p20 := fun hu => cl265 hu a0
    let p21 := fun hu => cl357 a1 hu
    let p22 := fun hu => cl452 hu p19 p20 p21
    let p23 := fun hu => cl342 hu a1
    let p24 := fun hu => cl456 hu p22 p4 p23
    let p25 := of_not_ne (fun hu => cl18 p7 hu p24)
    let p26 := fun hu => cl194 p25 hu
    let p27 := of_not_ne (fun hu => cl62 hu p26 a2)
    let p28 := fun hu => cl205 hu p27
    let p29 := fun hu => cl197 p25 hu
    let p30 := of_not_ne (fun hu => cl86 p22 p29 hu)
    let p31 := fun hu => cl213 hu p30
    cl22 p28 p19 p31
  have cl459 : col 36 = 0 → col 5 ≠ 0 → col 13 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl298 hu a0
    let p1 := of_not_ne (fun hu => cl78 p0 hu a3)
    let p2 := fun hu => cl209 hu p1
    let p3 := fun hu => cl271 hu a0
    let p4 := of_not_ne (fun hu => cl54 p3 a2 hu)
    let p5 := fun hu => cl204 hu p4
    cl22 a1 p2 p5
  have cl460 : col 10 = 2 → col 6 ≠ 0 → col 8 ≠ 1 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl231 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu a2 p0)
    let p2 := fun hu => cl232 p1 hu
    let p3 := fun hu => cl216 hu a0
    let p4 := of_not_ne (fun hu => cl26 a1 hu p3)
    let p5 := fun hu => cl218 p4 hu
    cl50 p2 p5 a3
  have cl461 : col 4 = 1 → col 30 ≠ 1 → col 13 ≠ 1 → col 8 ≠ 1 → col 19 ≠ 2 → col 32 ≠ 2 → col 12 ≠ 2 → col 11 ≠ 2 → col 2 ≠ 2 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl194 a0 hu
    let p1 := of_not_ne (fun hu => cl62 hu p0 a9)
    let p2 := fun hu => cl205 hu p1
    let p3 := fun hu => cl459 hu p2 a2 a4
    let p4 := fun hu => cl430 hu
    let p5 := of_not_ne (fun hu => cl146 p3 hu p4)
    let p6 := fun hu => cl260 hu p5
    let p7 := of_not_ne (fun hu => cl46 hu p6 a7)
    let p8 := fun hu => cl250 hu p7
    let p9 := fun hu => cl176 hu a0
    let p10 := of_not_ne (fun hu => cl10 hu p9 a8)
    let p11 := fun hu => cl178 p10 hu
    let p12 := fun hu => cl460 hu p11 a3 a6
    let p13 := of_not_ne (fun hu => cl42 p8 hu p12)
    let p14 := fun hu => cl254 p13 hu
    let p15 := of_not_ne (fun hu => cl130 hu p14 a5)
    let p16 := fun hu => cl361 hu p15
    let p17 := fun hu => cl215 hu p13
    let p18 := of_not_ne (fun hu => cl26 p11 p17 hu)
    let p19 := fun hu => cl222 p18 hu
    cl122 p16 a1 p19
  have cl462 : col 13 = 0 → col 5 ≠ 1 → col 21 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl268 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a3)
    let p2 := fun hu => cl314 hu p1
    let p3 := fun hu => cl202 hu a0
    let p4 := of_not_ne (fun hu => cl22 p3 a1 hu)
    let p5 := fun hu => cl213 p4 hu
    cl86 a2 p2 p5
  have cl463 : col 4 = 0 → col 30 ≠ 1 → col 19 ≠ 2 → col 33 ≠ 2 → col 12 ≠ 2 → col 11 ≠ 2 → col 2 ≠ 2 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl457 a0 a1 hu a6)
    let p1 := fun hu => cl214 p0 hu
    let p2 := fun hu => cl27 p0 hu
    let p3 := fun hu => cl193 a0 hu
    let p4 := of_not_ne (fun hu => cl62 p3 hu a7)
    let p5 := fun hu => cl206 hu p4
    let p6 := fun hu => cl196 a0 hu
    let p7 := fun hu => cl462 hu p5 p6 a3
    let p8 := fun hu => cl454 hu p5 p7 a2
    let p9 := fun hu => cl430 hu
    let p10 := of_not_ne (fun hu => cl146 hu p8 p9)
    let p11 := fun hu => cl238 hu p10
    let p12 := fun hu => cl453 hu p2 p11 a4
    let p13 := of_not_ne (fun hu => cl42 p1 hu p12)
    let p14 := fun hu => cl259 hu p10
    let p15 := of_not_ne (fun hu => cl46 p14 hu a5)
    cl251 p13 p15
  have cl464 : col 30 ≠ 1 → col 13 ≠ 1 → col 8 ≠ 1 → col 19 ≠ 2 → col 33 ≠ 2 → col 32 ≠ 2 → col 27 ≠ 2 → col 12 ≠ 2 → col 11 ≠ 2 → col 2 ≠ 2 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl463 hu a0 a3 a4 a7 a8 a9 a10
    let p1 := fun hu => cl461 hu a0 a1 a2 a3 a5 a7 a8 a9 a10
    let p2 := of_not_ne (fun hu => cl18 p0 p1 hu)
    let p3 := fun hu => cl201 p2 hu
    let p4 := of_not_ne (fun hu => cl122 hu a0 p3)
    let p5 := fun hu => cl361 p4 hu
    let p6 := of_not_ne (fun hu => cl130 p5 hu a5)
    let p7 := fun hu => cl254 hu p6
    let p8 := fun hu => cl220 hu p4
    let p9 := fun hu => cl460 hu p8 a2 a7
    let p10 := of_not_ne (fun hu => cl42 hu p7 p9)
    let p11 := of_not_ne (fun hu => cl456 p2 hu a0 a6)
    let p12 := fun hu => cl211 hu p11
    let p13 := fun hu => cl459 hu p12 a1 a3
    let p14 := fun hu => cl430 hu
    let p15 := of_not_ne (fun hu => cl146 p13 hu p14)
    let p16 := fun hu => cl260 hu p15
    let p17 := of_not_ne (fun hu => cl46 hu p16 a8)
    cl250 p10 p17
  have cl465 : col 5 ≠ 1 → col 36 = 1 → col 21 ≠ 0 → col 19 ≠ 2 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl454 a1 a0 hu a3)
    cl462 p0 a0 a2 a4
  have cl466 : col 5 = 1 → col 30 = 1 → col 27 ≠ 2 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl212 a0 hu
    let p1 := of_not_ne (fun hu => cl447 a1 p0 hu a2)
    let p2 := fun hu => cl206 a0 hu
    let p3 := of_not_ne (fun hu => cl62 hu p2 a3)
    cl193 p1 p3
  have cl467 : col 13 ≠ 1 → col 15 ≠ 2 → col 8 ≠ 1 → col 19 ≠ 2 → col 33 ≠ 2 → col 32 ≠ 2 → col 27 ≠ 2 → col 12 ≠ 2 → col 11 ≠ 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl464 hu a0 a2 a3 a4 a5 a6 a7 a8 a9 a1)
    let p1 := fun hu => cl362 p0 hu
    let p2 := of_not_ne (fun hu => cl130 hu p1 a5)
    let p3 := fun hu => cl253 hu p2
    let p4 := fun hu => cl221 hu p0
    let p5 := fun hu => cl466 hu p0 a6 a1
    let p6 := fun hu => cl344 hu p0
    let p7 := of_not_ne (fun hu => cl110 hu p6 a6)
    let p8 := fun hu => cl310 hu p7
    let p9 := fun hu => cl465 p5 hu p8 a3 a4
    let p10 := fun hu => cl430 hu
    let p11 := of_not_ne (fun hu => cl146 hu p9 p10)
    let p12 := fun hu => cl238 hu p11
    let p13 := fun hu => cl453 hu p4 p12 a7
    let p14 := of_not_ne (fun hu => cl42 p3 hu p13)
    let p15 := fun hu => cl259 hu p11
    let p16 := of_not_ne (fun hu => cl46 p15 hu a8)
    cl251 p14 p16
  have cl468 : col 20 ≠ 0 → col 25 = 0 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl172 hu a1
    let p1 := fun hu => cl446 hu a0 a2
    let p2 := of_not_ne (fun hu => cl6 p0 p1 hu)
    let p3 := fun hu => cl319 hu a1
    let p4 := fun hu => cl416 p2 p3 a0 hu
    let p5 := of_not_ne (fun hu => cl118 a2 p4 hu)
    let p6 := fun hu => cl168 p2 hu
    let p7 := fun hu => cl458 hu p5 p6
    let p8 := fun hu => cl285 hu p5
    let p9 := of_not_ne (fun hu => cl66 p7 hu p8)
    let p10 := fun hu => cl266 hu p9
    let p11 := fun hu => cl236 hu p9
    let p12 := fun hu => cl330 hu p5
    let p13 := of_not_ne (fun hu => cl450 hu p12)
    let p14 := fun hu => cl294 p13 hu
    let p15 := fun hu => cl357 p5 hu
    let p16 := fun hu => cl354 p5 hu
    let p17 := fun hu => cl342 hu p5
    let p18 := fun hu => cl264 hu p5
    let p19 := fun hu => cl258 hu p5
    let p20 := fun hu => cl183 hu p5
    cl467 p10 p6 p11 p14 p15 p16 p17 p18 p19 p20
  have cl469 : col 29 = 1 → col 35 ≠ 0 → col 22 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl164 hu a0
    let p1 := of_not_ne (fun hu => cl380 a3 a2 p0 hu)
    let p2 := fun hu => cl359 a0 hu
    let p3 := of_not_ne (fun hu => cl142 a1 p2 hu)
    cl327 p1 p3
  have cl470 : col 25 = 0 → col 29 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl468 hu a0 a1)
    let p1 := fun hu => cl301 p0 hu
    let p2 := fun hu => cl160 hu a0
    let p3 := fun hu => cl307 p0 hu
    let p4 := fun hu => cl469 hu p3 p1 a0
    let p5 := of_not_ne (fun hu => cl118 a1 p4 hu)
    let p6 := fun hu => cl165 hu p5
    let p7 := of_not_ne (fun hu => cl2 p2 hu p6)
    let p8 := fun hu => cl158 p7 hu
    let p9 := of_not_ne (fun hu => cl90 p1 p8 hu)
    let p10 := fun hu => cl319 hu a0
    let p11 := fun hu => cl360 p5 hu
    let p12 := of_not_ne (fun hu => cl142 p3 hu p11)
    let p13 := fun hu => cl326 hu p12
    let p14 := of_not_ne (fun hu => cl94 p10 p13 hu)
    cl318 p9 p14
  have cl471 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl360 a0 hu
    let p1 := fun hu => cl401 hu a0 p0
    let p2 := fun hu => cl405 hu a0 p0
    let p3 := of_not_ne (fun hu => cl6 p1 p2 hu)
    let p4 := fun hu => cl168 p3 hu
    let p5 := fun hu => cl458 hu a0 p4
    let p6 := fun hu => cl285 hu a0
    let p7 := of_not_ne (fun hu => cl66 p5 hu p6)
    let p8 := fun hu => cl266 hu p7
    let p9 := fun hu => cl236 hu p7
    let p10 := fun hu => cl330 hu a0
    let p11 := of_not_ne (fun hu => cl450 hu p10)
    let p12 := fun hu => cl294 p11 hu
    let p13 := fun hu => cl357 a0 hu
    let p14 := fun hu => cl354 a0 hu
    let p15 := fun hu => cl342 hu a0
    let p16 := fun hu => cl264 hu a0
    let p17 := fun hu => cl258 hu a0
    let p18 := fun hu => cl183 hu a0
    cl467 p8 p4 p9 p12 p13 p14 p15 p16 p17 p18
  have cl472 : col 29 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl471 hu
    let p1 := of_not_ne (fun hu => cl118 a0 hu p0)
    let p2 := fun hu => cl470 hu a0
    let p3 := of_not_ne (fun hu => cl420 p2 p1 hu)
    let p4 := of_not_ne (fun hu => cl379 hu p1 p3)
    let p5 := fun hu => cl164 hu p1
    let p6 := of_not_ne (fun hu => cl377 p4 hu p5 p3)
    let p7 := fun hu => cl167 p6 hu
    let p8 := fun hu => cl439 hu p1 p7
    let p9 := fun hu => cl257 hu p1
    let p10 := fun hu => cl440 hu p8 p9
    let p11 := fun hu => cl356 p1 hu
    let p12 := fun hu => cl353 p1 hu
    let p13 := fun hu => cl341 hu p1
    let p14 := fun hu => cl284 hu p1
    let p15 := fun hu => cl263 hu p1
    let p16 := fun hu => cl182 hu p1
    let p17 := of_not_ne (fun hu => cl445 p10 p7 p8 hu p11 p12 p13 p14 p15 p16)
    let p18 := fun hu => cl434 hu p11 p12 p13 p14 p15 p16 p7
    let p19 := fun hu => cl329 hu p1
    let p20 := fun hu => cl431 hu p19
    let p21 := of_not_ne (fun hu => cl78 p18 p20 hu)
    cl210 p17 p21
  have cl474 : col 0 = 0 → False := fun a0 =>
    let p0 := fun hu => cl163 a0 hu
    cl472 p0
  have cl475 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl181 a0 hu
    cl472 p0
  have cl476 : col 11 = 0 → False := fun a0 =>
    let p0 := fun hu => cl256 a0 hu
    cl472 p0
  have cl477 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl262 a0 hu
    cl472 p0
  have cl478 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl283 a0 hu
    cl472 p0
  have cl479 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl328 a0 hu
    cl472 p0
  have cl480 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl340 a0 hu
    cl472 p0
  have cl481 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl349 hu a0
    cl472 p0
  have cl482 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl352 hu a0
    cl472 p0
  have cl483 : col 33 = 0 → False := fun a0 =>
    let p0 := fun hu => cl355 hu a0
    cl472 p0
  have cl484 : col 35 = 0 → False := fun a0 =>
    let p0 := fun hu => cl358 hu a0
    cl472 p0
  have cl485 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl424 a0 hu)
    cl479 p0
  have cl486 : col 25 ≠ 0 → col 20 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl169 hu a1
    let p1 := fun hu => cl83 a1 hu
    let p2 := fun hu => cl481 hu
    let p3 := fun hu => cl474 hu
    let p4 := fun hu => cl425 hu p0 a0 p1 p2 p3
    cl426 a1 p4 p0 a0 p2 p3
  have cl487 : col 20 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl486 hu a0)
    let p1 := fun hu => cl301 a0 hu
    let p2 := fun hu => cl83 a0 hu
    let p3 := fun hu => cl481 hu
    let p4 := fun hu => cl474 hu
    let p5 := of_not_ne (fun hu => cl423 p0 hu p2 p3 p4)
    let p6 := fun hu => cl97 p5 hu
    let p7 := of_not_ne (fun hu => cl380 p0 p1 hu p6)
    let p8 := fun hu => cl104 p0 hu
    let p9 := fun hu => cl84 a0 hu
    cl389 p7 p8 p3 p6 p9
  have cl488 : col 23 ≠ 2 → col 25 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl104 a1 hu
    let p1 := fun hu => cl481 hu
    let p2 := fun hu => cl484 hu
    let p3 := fun hu => cl319 hu a1
    let p4 := of_not_ne (fun hu => cl94 p3 hu a0)
    let p5 := fun hu => cl326 p4 hu
    let p6 := of_not_ne (fun hu => cl142 p2 p5 hu)
    let p7 := fun hu => cl309 hu p6
    let p8 := fun hu => cl389 hu p0 p1 a0 p7
    let p9 := fun hu => cl160 hu a1
    cl390 p8 p1 p9 p6
  have cl489 : col 25 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl488 hu a0)
    let p1 := fun hu => cl97 hu p0
    let p2 := fun hu => cl481 hu
    let p3 := fun hu => cl160 hu a0
    let p4 := of_not_ne (fun hu => cl423 a0 p1 hu p2 p3)
    let p5 := fun hu => cl484 hu
    let p6 := fun hu => cl327 p0 hu
    let p7 := of_not_ne (fun hu => cl142 p5 hu p6)
    cl308 p4 p7
  have cl491 : col 21 = 2 → col 6 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl480 hu
    let p1 := fun hu => cl312 a0 hu
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl344 p2 hu
    let p4 := fun hu => cl457 hu p3 a1 a2
    let p5 := fun hu => cl475 hu
    let p6 := of_not_ne (fun hu => cl10 p5 hu a2)
    let p7 := fun hu => cl176 p6 hu
    let p8 := fun hu => cl198 hu a0
    cl18 p4 p7 p8
  have cl493 : col 21 = 0 → col 4 ≠ 1 → col 5 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl211 hu a0
    let p1 := of_not_ne (fun hu => cl22 p0 hu a2)
    let p2 := fun hu => cl206 p1 hu
    let p3 := fun hu => cl196 hu a0
    let p4 := of_not_ne (fun hu => cl18 p3 a1 hu)
    let p5 := fun hu => cl195 p4 hu
    cl62 a3 p2 p5
  have cl494 : col 2 ≠ 2 → col 10 ≠ 2 → col 21 ≠ 1 → col 5 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl482 hu
    let p1 := fun hu => cl475 hu
    let p2 := of_not_ne (fun hu => cl10 p1 hu a0)
    let p3 := fun hu => cl176 p2 hu
    let p4 := fun hu => cl493 hu p3 a3 a4
    let p5 := of_not_ne (fun hu => cl86 p4 a2 hu)
    let p6 := of_not_ne (fun hu => cl491 p5 hu a0)
    let p7 := fun hu => cl214 p6 hu
    let p8 := of_not_ne (fun hu => cl42 p7 hu a1)
    let p9 := fun hu => cl254 p8 hu
    let p10 := fun hu => cl198 hu p5
    let p11 := of_not_ne (fun hu => cl18 hu p3 p10)
    let p12 := fun hu => cl199 p11 hu
    let p13 := fun hu => cl480 hu
    let p14 := fun hu => cl312 p5 hu
    let p15 := of_not_ne (fun hu => cl110 p13 hu p14)
    let p16 := fun hu => cl344 p15 hu
    let p17 := of_not_ne (fun hu => cl122 p12 p16 hu)
    let p18 := fun hu => cl363 p17 hu
    cl130 p0 p9 p18
  have cl495 : col 30 = 1 → col 21 ≠ 1 → col 5 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl200 hu a0
    let p1 := fun hu => cl493 hu p0 a2 a3
    let p2 := of_not_ne (fun hu => cl86 p1 a1 hu)
    let p3 := fun hu => cl480 hu
    let p4 := fun hu => cl344 hu a0
    let p5 := of_not_ne (fun hu => cl110 p3 p4 hu)
    cl312 p2 p5
  have cl496 : col 10 = 2 → col 13 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl478 hu
    let p1 := fun hu => cl476 hu
    let p2 := fun hu => cl252 a0 hu
    let p3 := of_not_ne (fun hu => cl46 p1 hu p2)
    let p4 := fun hu => cl260 p3 hu
    let p5 := fun hu => cl430 hu
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl238 hu p6
    let p8 := fun hu => cl231 hu a0
    let p9 := of_not_ne (fun hu => cl34 p7 hu p8)
    let p10 := fun hu => cl236 p9 hu
    let p11 := fun hu => cl271 hu p6
    let p12 := of_not_ne (fun hu => cl54 p11 a1 hu)
    let p13 := fun hu => cl267 p12 hu
    cl66 p0 p10 p13
  have cl497 : col 30 = 2 → col 13 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl482 hu
    let p1 := fun hu => cl363 a0 hu
    let p2 := of_not_ne (fun hu => cl130 p0 hu p1)
    let p3 := fun hu => cl254 hu p2
    let p4 := fun hu => cl496 hu a1
    let p5 := of_not_ne (fun hu => cl42 hu p3 p4)
    let p6 := fun hu => cl229 hu p5
    let p7 := fun hu => cl477 hu
    let p8 := fun hu => cl214 hu p5
    let p9 := fun hu => cl222 hu a0
    let p10 := of_not_ne (fun hu => cl26 p8 hu p9)
    let p11 := fun hu => cl218 p10 hu
    let p12 := of_not_ne (fun hu => cl50 p7 p11 hu)
    let p13 := fun hu => cl234 hu p12
    let p14 := of_not_ne (fun hu => cl34 p6 hu p13)
    let p15 := fun hu => cl236 p14 hu
    let p16 := fun hu => cl438 hu p6 p15
    let p17 := of_not_ne (fun hu => cl54 p16 a1 hu)
    let p18 := fun hu => cl478 hu
    let p19 := of_not_ne (fun hu => cl66 p18 p15 hu)
    cl267 p17 p19
  have cl498 : col 33 = 1 → col 5 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := fun hu => cl495 hu p0 a1 a2
    let p2 := fun hu => cl269 hu a0
    let p3 := fun hu => cl497 hu p2
    let p4 := of_not_ne (fun hu => cl122 hu p1 p3)
    let p5 := fun hu => cl220 hu p4
    let p6 := fun hu => cl496 hu p2
    let p7 := of_not_ne (fun hu => cl494 hu p6 p0 a1 a2)
    let p8 := fun hu => cl180 p7 hu
    let p9 := of_not_ne (fun hu => cl26 p5 hu p8)
    let p10 := fun hu => cl215 p9 hu
    let p11 := of_not_ne (fun hu => cl42 hu p10 p6)
    let p12 := fun hu => cl229 hu p11
    let p13 := fun hu => cl477 hu
    let p14 := fun hu => cl218 p9 hu
    let p15 := of_not_ne (fun hu => cl50 p13 p14 hu)
    let p16 := fun hu => cl234 hu p15
    let p17 := of_not_ne (fun hu => cl34 p12 hu p16)
    let p18 := fun hu => cl236 p17 hu
    let p19 := fun hu => cl438 hu p12 p18
    let p20 := of_not_ne (fun hu => cl54 p19 p2 hu)
    let p21 := fun hu => cl478 hu
    let p22 := of_not_ne (fun hu => cl66 p21 p18 hu)
    cl267 p20 p22
  have cl499 : col 13 ≠ 0 → col 10 ≠ 1 → col 33 ≠ 1 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := of_not_ne (fun hu => cl134 p0 a2 hu)
    let p2 := fun hu => cl315 hu p1
    let p3 := of_not_ne (fun hu => cl472 hu)
    let p4 := fun hu => cl436 hu a0 p2 a2
    let p5 := of_not_ne (fun hu => cl395 p2 hu a3 a1 p3 p4)
    let p6 := fun hu => cl477 hu
    let p7 := fun hu => cl478 hu
    let p8 := fun hu => cl270 hu p1
    let p9 := of_not_ne (fun hu => cl54 a0 hu p8)
    let p10 := fun hu => cl266 p9 hu
    let p11 := of_not_ne (fun hu => cl66 p7 p10 hu)
    let p12 := fun hu => cl237 hu p11
    cl392 p5 a1 p6 p12
  have cl500 : col 10 = 0 → col 5 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl214 hu a0
    let p1 := fun hu => cl44 a0 hu
    let p2 := fun hu => cl43 a0 hu
    let p3 := fun hu => cl498 hu a1 a2
    let p4 := of_not_ne (fun hu => cl499 hu p2 p3 a2)
    let p5 := fun hu => cl202 hu p4
    let p6 := of_not_ne (fun hu => cl22 p5 hu a1)
    let p7 := fun hu => cl212 p6 hu
    let p8 := of_not_ne (fun hu => cl494 hu p1 p7 a1 a2)
    let p9 := fun hu => cl180 p8 hu
    let p10 := of_not_ne (fun hu => cl26 p0 hu p9)
    let p11 := fun hu => cl477 hu
    let p12 := fun hu => cl229 hu a0
    let p13 := of_not_ne (fun hu => cl438 p4 p12 hu)
    let p14 := fun hu => cl236 hu p13
    let p15 := of_not_ne (fun hu => cl34 p12 p14 hu)
    let p16 := fun hu => cl234 p15 hu
    let p17 := of_not_ne (fun hu => cl50 p11 hu p16)
    cl218 p10 p17
  have cl501 : col 10 ≠ 1 → col 5 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl500 hu a1 a2
    let p1 := of_not_ne (fun hu => cl42 p0 a0 hu)
    let p2 := fun hu => cl498 hu a1 a2
    let p3 := of_not_ne (fun hu => cl499 hu a0 p2 a2)
    let p4 := fun hu => cl55 p3 hu
    cl496 p1 p4
  have cl502 : col 21 ≠ 1 → col 5 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl501 hu a1 a2)
    let p1 := fun hu => cl215 hu p0
    let p2 := fun hu => cl45 p0 hu
    let p3 := of_not_ne (fun hu => cl494 hu p2 a0 a1 a2)
    let p4 := fun hu => cl180 p3 hu
    let p5 := of_not_ne (fun hu => cl26 hu p1 p4)
    let p6 := fun hu => cl495 hu a0 a1 a2
    let p7 := fun hu => cl482 hu
    let p8 := fun hu => cl254 p0 hu
    let p9 := of_not_ne (fun hu => cl130 p7 p8 hu)
    let p10 := fun hu => cl363 hu p9
    let p11 := of_not_ne (fun hu => cl122 hu p6 p10)
    cl220 p5 p11
  have cl503 : col 5 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl502 hu a0 a1)
    let p1 := fun hu => cl212 hu p0
    let p2 := of_not_ne (fun hu => cl22 hu p1 a0)
    let p3 := fun hu => cl202 p2 hu
    let p4 := fun hu => cl483 hu
    let p5 := fun hu => cl498 hu a0 a1
    let p6 := of_not_ne (fun hu => cl134 p4 p5 hu)
    let p7 := fun hu => cl270 hu p6
    let p8 := of_not_ne (fun hu => cl54 p3 hu p7)
    let p9 := fun hu => cl266 p8 hu
    let p10 := fun hu => cl444 hu p3 p9
    let p11 := of_not_ne (fun hu => cl501 hu a0 a1)
    let p12 := fun hu => cl230 hu p11
    let p13 := of_not_ne (fun hu => cl34 p10 p12 hu)
    let p14 := fun hu => cl478 hu
    let p15 := of_not_ne (fun hu => cl66 p14 p9 hu)
    cl237 p13 p15
  have cl504 : col 15 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl485 hu
    let p1 := of_not_ne (fun hu => cl503 hu a0)
    let p2 := fun hu => cl210 p1 hu
    let p3 := of_not_ne (fun hu => cl78 p0 hu p2)
    let p4 := fun hu => cl299 p3 hu
    let p5 := fun hu => cl430 hu
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl238 hu p6
    let p8 := fun hu => cl271 hu p6
    let p9 := fun hu => cl24 hu p1
    let p10 := of_not_ne (fun hu => cl459 p6 p9 hu p2)
    let p11 := fun hu => cl269 p10 hu
    let p12 := of_not_ne (fun hu => cl499 p8 hu p11 a0)
    let p13 := fun hu => cl230 hu p12
    let p14 := fun hu => cl478 hu
    let p15 := fun hu => cl266 p10 hu
    let p16 := of_not_ne (fun hu => cl66 p14 p15 hu)
    let p17 := fun hu => cl237 hu p16
    cl34 p7 p13 p17
  have cl507 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl166 a0 hu
    cl504 p0
  have cl511 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl507 hu
    let p1 := fun hu => cl489 hu
    let p2 := fun hu => cl484 hu
    let p3 := fun hu => cl327 a0 hu
    let p4 := of_not_ne (fun hu => cl142 p2 hu p3)
    let p5 := fun hu => cl308 hu p4
    let p6 := fun hu => cl481 hu
    let p7 := fun hu => cl474 hu
    cl425 a0 p0 p1 p5 p6 p7
  have cl512 : col 35 = 1 → False := fun a0 =>
    let p0 := fun hu => cl326 hu a0
    let p1 := fun hu => cl511 hu
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl316 hu p2
    let p4 := fun hu => cl487 hu
    let p5 := fun hu => cl308 hu a0
    let p6 := of_not_ne (fun hu => cl82 p4 p5 hu)
    let p7 := fun hu => cl303 p6 hu
    let p8 := of_not_ne (fun hu => cl90 p3 hu p7)
    let p9 := fun hu => cl158 hu p8
    let p10 := fun hu => cl507 hu
    let p11 := fun hu => cl171 hu p6
    let p12 := of_not_ne (fun hu => cl6 p10 hu p11)
    let p13 := fun hu => cl173 p12 hu
    let p14 := fun hu => cl474 hu
    cl387 p9 p3 p13 p14 p1
  have cl513 : col 35 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl484 hu
    let p1 := fun hu => cl512 hu
    cl142 p0 p1 a0
  have cl514 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl309 a0 hu
    cl513 p0
  have cl515 : col 0 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl481 hu
    let p1 := fun hu => cl474 hu
    let p2 := of_not_ne (fun hu => cl513 hu)
    cl390 a0 p0 p1 p2
  have cl516 : col 20 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl487 hu
    let p1 := fun hu => cl514 hu
    cl82 p0 a0 p1
  have cl517 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl170 a0 hu
    cl516 p0
  have cl521 : col 25 = 1 → False := fun a0 =>
    let p0 := fun hu => cl161 hu a0
    cl515 p0
  have cl522 : col 25 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl489 hu
    let p1 := fun hu => cl521 hu
    cl102 p0 p1 a0
  have cl524 : col 1 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl507 hu
    let p1 := fun hu => cl517 hu
    cl6 p0 p1 a0
  have cl526 : False := 
    let p0 := of_not_ne (fun hu => cl524 hu)
    let p1 := of_not_ne (fun hu => cl522 hu)
    cl174 p0 p1
  exact cl526
