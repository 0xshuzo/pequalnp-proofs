import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27479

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

end PEqualNP.Outside.L_lib_27479

open PEqualNP.Outside.L_lib_27479 in
theorem PEqualNP.Outside.L_lib_27479 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 20), (0, 21), (0, 24), (1, 10), (1, 27), (1, 28), (1, 34), (1, 35), (2, 17), (2, 22), (2, 33), (2, 38), (3, 5), (3, 18), (3, 38), (4, 10), (4, 16), (4, 28), (4, 29), (5, 8), (5, 22), (5, 25), (5, 30), (6, 11), (6, 13), (6, 27), (6, 31), (7, 12), (7, 15), (7, 33), (8, 17), (8, 39), (9, 13), (9, 19), (9, 27), (9, 37), (10, 25), (10, 36), (11, 15), (11, 33), (12, 23), (12, 25), (12, 36), (13, 16), (13, 33), (14, 21), (14, 34), (14, 35), (15, 23), (15, 26), (15, 28), (15, 29), (15, 31), (16, 19), (16, 25), (17, 18), (17, 30), (18, 25), (18, 39), (19, 26), (19, 29), (20, 21), (20, 31), (21, 24), (21, 32), (21, 35), (22, 39), (23, 37), (24, 32), (24, 35), (26, 37), (27, 36), (30, 38), (32, 34), (36, 37), (38, 39)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 21) (col0 24) (col0 n)
  have h : ∀ e ∈ [(0, 20), (0, 21), (0, 24), (1, 10), (1, 27), (1, 28), (1, 34), (1, 35), (2, 17), (2, 22), (2, 33), (2, 38), (3, 5), (3, 18), (3, 38), (4, 10), (4, 16), (4, 28), (4, 29), (5, 8), (5, 22), (5, 25), (5, 30), (6, 11), (6, 13), (6, 27), (6, 31), (7, 12), (7, 15), (7, 33), (8, 17), (8, 39), (9, 13), (9, 19), (9, 27), (9, 37), (10, 25), (10, 36), (11, 15), (11, 33), (12, 23), (12, 25), (12, 36), (13, 16), (13, 33), (14, 21), (14, 34), (14, 35), (15, 23), (15, 26), (15, 28), (15, 29), (15, 31), (16, 19), (16, 25), (17, 18), (17, 30), (18, 25), (18, 39), (19, 26), (19, 29), (20, 21), (20, 31), (21, 24), (21, 32), (21, 35), (22, 39), (23, 37), (24, 32), (24, 35), (26, 37), (27, 36), (30, 38), (32, 34), (36, 37), (38, 39)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 21) (col0 24) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 21 = 0 := perm_left (col0 21) (col0 24)
  have cv0 : col 24 = 1 := perm_right (col0 21) (col0 24) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e75 := (peel h).1
  have cl0 : col 21 ≠ 0 → False := fun h => h cu0
  have cl1 : col 24 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl39 : col 9 = 0 → col 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl40 : col 9 = 0 → col 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl53 : col 12 = 1 → col 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl57 : col 13 = 1 → col 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl68 : col 16 = 0 → col 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl69 : col 16 = 1 → col 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl79 : col 19 = 0 → col 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl81 : col 19 = 1 → col 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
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
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl164 : col 0 = 2 → col 20 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl165 : col 0 = 0 → col 21 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl169 : col 0 = 1 → col 24 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl172 : col 1 = 1 → col 10 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl175 : col 1 = 1 → col 27 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl178 : col 1 = 1 → col 28 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl180 : col 1 = 0 → col 34 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl185 : col 1 = 2 → col 35 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl186 : col 2 = 0 → col 17 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl187 : col 2 = 1 → col 17 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl188 : col 2 = 2 → col 17 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl189 : col 2 = 0 → col 22 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl190 : col 2 = 1 → col 22 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl191 : col 2 = 2 → col 22 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl192 : col 2 = 0 → col 33 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl193 : col 2 = 1 → col 33 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl194 : col 2 = 2 → col 33 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl195 : col 2 = 0 → col 38 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl196 : col 2 = 1 → col 38 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl197 : col 2 = 2 → col 38 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl198 : col 3 = 0 → col 5 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl199 : col 3 = 1 → col 5 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl200 : col 3 = 2 → col 5 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl201 : col 3 = 0 → col 18 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl202 : col 3 = 1 → col 18 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl203 : col 3 = 2 → col 18 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl204 : col 3 = 0 → col 38 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl205 : col 3 = 1 → col 38 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl206 : col 3 = 2 → col 38 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl207 : col 4 = 0 → col 10 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl209 : col 4 = 2 → col 10 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl210 : col 4 = 0 → col 16 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl211 : col 4 = 1 → col 16 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl212 : col 4 = 2 → col 16 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl213 : col 4 = 0 → col 28 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl215 : col 4 = 2 → col 28 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl216 : col 4 = 0 → col 29 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl217 : col 4 = 1 → col 29 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl218 : col 4 = 2 → col 29 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl219 : col 5 = 0 → col 8 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl220 : col 5 = 1 → col 8 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl221 : col 5 = 2 → col 8 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl222 : col 5 = 0 → col 22 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl223 : col 5 = 1 → col 22 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl224 : col 5 = 2 → col 22 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl225 : col 5 = 0 → col 25 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl226 : col 5 = 1 → col 25 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl227 : col 5 = 2 → col 25 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl228 : col 5 = 0 → col 30 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl229 : col 5 = 1 → col 30 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl230 : col 5 = 2 → col 30 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl231 : col 6 = 0 → col 11 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl232 : col 6 = 1 → col 11 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl233 : col 6 = 2 → col 11 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl234 : col 6 = 0 → col 13 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl235 : col 6 = 1 → col 13 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl236 : col 6 = 2 → col 13 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl237 : col 6 = 0 → col 27 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl239 : col 6 = 2 → col 27 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl240 : col 6 = 0 → col 31 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl242 : col 6 = 2 → col 31 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl243 : col 7 = 0 → col 12 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl244 : col 7 = 1 → col 12 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl245 : col 7 = 2 → col 12 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl246 : col 7 = 0 → col 15 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl247 : col 7 = 1 → col 15 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl248 : col 7 = 2 → col 15 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl249 : col 7 = 0 → col 33 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl250 : col 7 = 1 → col 33 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl251 : col 7 = 2 → col 33 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl252 : col 8 = 0 → col 17 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl253 : col 8 = 1 → col 17 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl254 : col 8 = 2 → col 17 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl255 : col 8 = 0 → col 39 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl256 : col 8 = 1 → col 39 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl257 : col 8 = 2 → col 39 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl258 : col 9 = 0 → col 13 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl259 : col 9 = 1 → col 13 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl260 : col 9 = 2 → col 13 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl261 : col 9 = 0 → col 19 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl262 : col 9 = 1 → col 19 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl263 : col 9 = 2 → col 19 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl264 : col 9 = 0 → col 27 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl266 : col 9 = 2 → col 27 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl267 : col 9 = 0 → col 37 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl268 : col 9 = 1 → col 37 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl269 : col 9 = 2 → col 37 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl270 : col 10 = 0 → col 25 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl272 : col 10 = 2 → col 25 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl273 : col 10 = 0 → col 36 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl275 : col 10 = 2 → col 36 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl276 : col 11 = 0 → col 15 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl277 : col 11 = 1 → col 15 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl278 : col 11 = 2 → col 15 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl279 : col 11 = 0 → col 33 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl281 : col 11 = 2 → col 33 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl282 : col 12 = 0 → col 23 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl283 : col 12 = 1 → col 23 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl284 : col 12 = 2 → col 23 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl285 : col 12 = 0 → col 25 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl286 : col 12 = 1 → col 25 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl287 : col 12 = 2 → col 25 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl288 : col 12 = 0 → col 36 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl289 : col 12 = 1 → col 36 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl290 : col 12 = 2 → col 36 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl291 : col 13 = 0 → col 16 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl292 : col 13 = 1 → col 16 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl293 : col 13 = 2 → col 16 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl294 : col 13 = 0 → col 33 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl295 : col 13 = 1 → col 33 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl296 : col 13 = 2 → col 33 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl297 : col 14 = 0 → col 21 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl301 : col 14 = 1 → col 34 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl305 : col 14 = 2 → col 35 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl306 : col 15 = 0 → col 23 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl307 : col 15 = 1 → col 23 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl308 : col 15 = 2 → col 23 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl309 : col 15 = 0 → col 26 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl310 : col 15 = 1 → col 26 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl311 : col 15 = 2 → col 26 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl312 : col 15 = 0 → col 28 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl314 : col 15 = 2 → col 28 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl315 : col 15 = 0 → col 29 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl316 : col 15 = 1 → col 29 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl317 : col 15 = 2 → col 29 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl318 : col 15 = 0 → col 31 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl320 : col 15 = 2 → col 31 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl321 : col 16 = 0 → col 19 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl322 : col 16 = 1 → col 19 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl323 : col 16 = 2 → col 19 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl324 : col 16 = 0 → col 25 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl325 : col 16 = 1 → col 25 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl326 : col 16 = 2 → col 25 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl327 : col 17 = 0 → col 18 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl328 : col 17 = 1 → col 18 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl329 : col 17 = 2 → col 18 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl330 : col 17 = 0 → col 30 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl331 : col 17 = 1 → col 30 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl332 : col 17 = 2 → col 30 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl333 : col 18 = 0 → col 25 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl334 : col 18 = 1 → col 25 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl335 : col 18 = 2 → col 25 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl336 : col 18 = 0 → col 39 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl337 : col 18 = 1 → col 39 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl338 : col 18 = 2 → col 39 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl339 : col 19 = 0 → col 26 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl340 : col 19 = 1 → col 26 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl341 : col 19 = 2 → col 26 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl342 : col 19 = 0 → col 29 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl344 : col 19 = 2 → col 29 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl345 : col 20 = 0 → col 21 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl349 : col 20 = 1 → col 31 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl354 : col 21 = 0 → col 32 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl357 : col 21 = 0 → col 35 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl360 : col 22 = 0 → col 39 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl361 : col 22 = 1 → col 39 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl362 : col 22 = 2 → col 39 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl363 : col 23 = 0 → col 37 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl364 : col 23 = 1 → col 37 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl365 : col 23 = 2 → col 37 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl367 : col 24 = 1 → col 32 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl370 : col 24 = 1 → col 35 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl372 : col 26 = 0 → col 37 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl373 : col 26 = 1 → col 37 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl374 : col 26 = 2 → col 37 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl375 : col 27 = 0 → col 36 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl377 : col 27 = 2 → col 36 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl378 : col 30 = 0 → col 38 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl379 : col 30 = 1 → col 38 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl380 : col 30 = 2 → col 38 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl383 : col 32 = 2 → col 34 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl384 : col 36 = 0 → col 37 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl385 : col 36 = 1 → col 37 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl386 : col 36 = 2 → col 37 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl387 : col 38 = 0 → col 39 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl388 : col 38 = 1 → col 39 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl389 : col 38 = 2 → col 39 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl394 : col 0 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl165 a0 p0
  have cl395 : col 0 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl169 a0 p0
  have cl396 : col 0 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl395 hu
    cl2 p0 p1 a0
  have cl397 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl164 hu a0
    cl396 p0
  have cl398 : col 14 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl297 a0 p0
  have cl399 : col 20 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl345 a0 p0
  have cl400 : col 20 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl399 hu
    let p1 := fun hu => cl397 hu
    cl82 p0 a0 p1
  have cl401 : col 31 = 1 → False := fun a0 =>
    let p0 := fun hu => cl349 hu a0
    cl400 p0
  have cl402 : col 32 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl354 p0 a0
  have cl403 : col 35 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl357 p0 a0
  have cl404 : col 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl367 p0 a0
  have cl405 : col 32 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl402 hu
    let p1 := fun hu => cl404 hu
    cl130 p0 p1 a0
  have cl406 : col 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl370 p0 a0
  have cl407 : col 35 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl403 hu
    let p1 := fun hu => cl406 hu
    cl142 p0 p1 a0
  have cl408 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl185 a0 hu
    cl407 p0
  have cl409 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl305 a0 hu
    cl407 p0
  have cl410 : col 14 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl398 hu
    let p1 := fun hu => cl409 hu
    cl58 p0 a0 p1
  have cl411 : col 34 = 1 → False := fun a0 =>
    let p0 := fun hu => cl301 hu a0
    cl410 p0
  have cl412 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl383 hu a0
    cl405 p0
  have cl413 : col 34 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl411 hu
    let p1 := fun hu => cl412 hu
    cl138 a0 p0 p1
  have cl414 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl180 a0 hu
    cl413 p0
  have cl415 : col 1 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl408 hu
    cl6 p0 a0 p1
  have cl416 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl172 hu a0
    cl415 p0
  have cl417 : col 27 = 1 → False := fun a0 =>
    let p0 := fun hu => cl175 hu a0
    cl415 p0
  have cl418 : col 28 = 1 → False := fun a0 =>
    let p0 := fun hu => cl178 hu a0
    cl415 p0
  have cl419 : col 30 = 2 → col 5 ≠ 1 → col 17 ≠ 0 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl230 hu a0
    let p1 := of_not_ne (fun hu => cl22 hu a1 p0)
    let p2 := fun hu => cl219 p1 hu
    let p3 := fun hu => cl332 hu a0
    let p4 := of_not_ne (fun hu => cl70 a2 hu p3)
    let p5 := fun hu => cl253 hu p4
    cl34 p2 p5 a3
  have cl420 : col 26 = 1 → col 19 ≠ 2 → col 31 = 2 → col 33 = 2 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl310 hu a0
    let p1 := fun hu => cl320 hu a2
    let p2 := of_not_ne (fun hu => cl62 hu p0 p1)
    let p3 := fun hu => cl276 hu p2
    let p4 := fun hu => cl281 hu a3
    let p5 := of_not_ne (fun hu => cl46 p3 hu p4)
    let p6 := fun hu => cl232 hu p5
    let p7 := fun hu => cl242 hu a2
    let p8 := of_not_ne (fun hu => cl26 hu p6 p7)
    let p9 := fun hu => cl340 hu a0
    let p10 := of_not_ne (fun hu => cl78 hu p9 a1)
    let p11 := fun hu => cl261 hu p10
    let p12 := of_not_ne (fun hu => cl38 p11 hu a4)
    let p13 := fun hu => cl259 p12 hu
    let p14 := fun hu => cl296 hu a3
    let p15 := of_not_ne (fun hu => cl54 hu p13 p14)
    cl234 p8 p15
  have cl421 : col 19 ≠ 2 → col 31 = 2 → col 33 = 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl269 hu a3
    let p1 := fun hu => cl420 hu a0 a1 a2 p0
    let p2 := fun hu => cl374 hu a3
    let p3 := of_not_ne (fun hu => cl106 hu p1 p2)
    let p4 := fun hu => cl309 hu p3
    let p5 := fun hu => cl320 hu a1
    let p6 := of_not_ne (fun hu => cl62 p4 hu p5)
    let p7 := fun hu => cl277 hu p6
    let p8 := fun hu => cl281 hu a2
    let p9 := of_not_ne (fun hu => cl46 hu p7 p8)
    let p10 := fun hu => cl231 hu p9
    let p11 := fun hu => cl242 hu a1
    let p12 := of_not_ne (fun hu => cl26 p10 hu p11)
    let p13 := fun hu => cl339 hu p3
    let p14 := of_not_ne (fun hu => cl78 p13 hu a0)
    let p15 := fun hu => cl262 hu p14
    let p16 := of_not_ne (fun hu => cl38 hu p15 p0)
    let p17 := fun hu => cl258 p16 hu
    let p18 := fun hu => cl296 hu a2
    let p19 := of_not_ne (fun hu => cl54 p17 hu p18)
    cl235 p12 p19
  have cl422 : col 31 = 2 → col 4 ≠ 2 → col 16 ≠ 0 → col 33 = 2 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl421 hu a0 a3 a4)
    let p1 := fun hu => cl323 hu p0
    let p2 := of_not_ne (fun hu => cl66 a2 hu p1)
    let p3 := fun hu => cl292 hu p2
    let p4 := fun hu => cl296 hu a3
    let p5 := of_not_ne (fun hu => cl54 hu p3 p4)
    let p6 := fun hu => cl234 hu p5
    let p7 := fun hu => cl242 hu a0
    let p8 := of_not_ne (fun hu => cl26 p6 hu p7)
    let p9 := fun hu => cl232 p8 hu
    let p10 := fun hu => cl281 hu a3
    let p11 := of_not_ne (fun hu => cl46 hu p9 p10)
    let p12 := fun hu => cl211 hu p2
    let p13 := of_not_ne (fun hu => cl18 hu p12 a1)
    let p14 := fun hu => cl216 p13 hu
    let p15 := fun hu => cl344 p0 hu
    let p16 := of_not_ne (fun hu => cl118 p14 hu p15)
    let p17 := fun hu => cl316 hu p16
    let p18 := fun hu => cl320 hu a0
    let p19 := of_not_ne (fun hu => cl62 hu p17 p18)
    cl276 p11 p19
  have cl423 : col 4 = 0 → col 29 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl216 a0 hu
    let p1 := of_not_ne (fun hu => cl118 p0 hu a1)
    let p2 := fun hu => cl316 hu p1
    let p3 := fun hu => cl213 a0 hu
    let p4 := fun hu => cl418 hu
    let p5 := of_not_ne (fun hu => cl114 p3 p4 hu)
    let p6 := fun hu => cl314 hu p5
    cl62 a2 p2 p6
  have cl424 : col 9 = 0 → col 6 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl258 a0 hu
    let p1 := of_not_ne (fun hu => cl54 p0 hu a2)
    let p2 := fun hu => cl235 hu p1
    let p3 := fun hu => cl264 a0 hu
    let p4 := fun hu => cl417 hu
    let p5 := of_not_ne (fun hu => cl110 p3 p4 hu)
    let p6 := fun hu => cl239 hu p5
    cl26 a1 p2 p6
  have cl425 : col 29 ≠ 2 → col 19 ≠ 1 → col 15 ≠ 0 → col 4 ≠ 2 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl423 hu a0 a2
    let p1 := of_not_ne (fun hu => cl18 p0 hu a3)
    let p2 := fun hu => cl217 p1 hu
    let p3 := of_not_ne (fun hu => cl118 hu p2 a0)
    let p4 := fun hu => cl342 hu p3
    let p5 := fun hu => cl211 p1 hu
    let p6 := of_not_ne (fun hu => cl66 a4 p5 hu)
    let p7 := fun hu => cl323 p6 hu
    cl78 p4 a1 p7
  have cl426 : col 33 = 2 → col 37 = 2 → col 38 = 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl401 hu
    let p1 := fun hu => cl205 hu a2
    let p2 := fun hu => cl379 hu a2
    let p3 := fun hu => cl196 hu a2
    let p4 := fun hu => cl194 hu a0
    let p5 := of_not_ne (fun hu => cl10 hu p3 p4)
    let p6 := fun hu => cl189 p5 hu
    let p7 := fun hu => cl362 hu a3
    let p8 := of_not_ne (fun hu => cl90 p6 hu p7)
    let p9 := fun hu => cl223 hu p8
    let p10 := fun hu => cl186 p5 hu
    let p11 := fun hu => cl257 hu a3
    let p12 := fun hu => cl419 hu p9 p10 p11
    let p13 := of_not_ne (fun hu => cl122 hu p2 p12)
    let p14 := fun hu => cl228 hu p13
    let p15 := of_not_ne (fun hu => cl22 p14 p9 hu)
    let p16 := fun hu => cl200 hu p15
    let p17 := of_not_ne (fun hu => cl14 hu p1 p16)
    let p18 := fun hu => cl201 p17 hu
    let p19 := fun hu => cl338 hu a3
    let p20 := of_not_ne (fun hu => cl74 p18 hu p19)
    let p21 := fun hu => cl334 p20 hu
    let p22 := fun hu => cl227 p15 hu
    let p23 := of_not_ne (fun hu => cl102 hu p21 p22)
    let p24 := fun hu => cl270 hu p23
    let p25 := fun hu => cl416 hu
    let p26 := of_not_ne (fun hu => cl42 p24 p25 hu)
    let p27 := fun hu => cl209 hu p26
    let p28 := fun hu => cl324 hu p23
    let p29 := fun hu => cl422 hu p27 p28 a0 a1
    let p30 := of_not_ne (fun hu => cl126 hu p0 p29)
    let p31 := fun hu => cl240 hu p30
    let p32 := fun hu => cl296 hu a0
    let p33 := fun hu => cl424 hu p31 p32
    let p34 := fun hu => cl269 hu a1
    let p35 := of_not_ne (fun hu => cl38 p33 hu p34)
    let p36 := fun hu => cl262 p35 hu
    let p37 := fun hu => cl318 hu p30
    let p38 := of_not_ne (fun hu => cl425 hu p36 p37 p27 p28)
    let p39 := fun hu => cl344 hu p38
    let p40 := of_not_ne (fun hu => cl78 hu p36 p39)
    let p41 := fun hu => cl339 p40 hu
    let p42 := fun hu => cl317 hu p38
    let p43 := of_not_ne (fun hu => cl62 p37 hu p42)
    let p44 := fun hu => cl310 p43 hu
    let p45 := fun hu => cl374 hu a1
    cl106 p41 p44 p45
  have cl427 : col 29 = 2 → col 19 ≠ 1 → col 15 ≠ 0 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl344 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu a1 p0)
    let p2 := fun hu => cl339 p1 hu
    let p3 := fun hu => cl317 hu a0
    let p4 := of_not_ne (fun hu => cl62 a2 hu p3)
    let p5 := fun hu => cl310 p4 hu
    cl106 p2 p5 a3
  have cl429 : col 33 = 0 → col 11 ≠ 2 → col 13 ≠ 1 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl279 hu a0
    let p1 := of_not_ne (fun hu => cl46 p0 hu a1)
    let p2 := fun hu => cl232 hu p1
    let p3 := fun hu => cl294 hu a0
    let p4 := of_not_ne (fun hu => cl54 p3 a2 hu)
    let p5 := fun hu => cl236 hu p4
    cl26 a3 p2 p5
  have cl430 : col 25 = 1 → col 38 = 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl379 hu a1
    let p1 := fun hu => cl226 hu a0
    let p2 := fun hu => cl334 hu a0
    let p3 := fun hu => cl338 hu a2
    let p4 := of_not_ne (fun hu => cl74 hu p2 p3)
    let p5 := fun hu => cl327 hu p4
    let p6 := fun hu => cl257 hu a2
    let p7 := fun hu => cl419 hu p1 p5 p6
    let p8 := of_not_ne (fun hu => cl122 hu p0 p7)
    let p9 := fun hu => cl228 hu p8
    let p10 := fun hu => cl201 hu p4
    let p11 := fun hu => cl205 hu a1
    let p12 := of_not_ne (fun hu => cl14 p10 p11 hu)
    let p13 := fun hu => cl200 p12 hu
    cl22 p9 p1 p13
  have cl431 : col 25 = 0 → col 29 ≠ 2 → col 19 ≠ 1 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl324 hu a0
    let p1 := of_not_ne (fun hu => cl425 a1 a2 a3 hu p0)
    let p2 := fun hu => cl270 hu a0
    let p3 := fun hu => cl416 hu
    let p4 := of_not_ne (fun hu => cl42 p2 p3 hu)
    cl209 p1 p4
  have cl432 : col 9 = 1 → col 31 = 0 → col 12 ≠ 1 → col 33 ≠ 2 → col 26 ≠ 2 → col 23 ≠ 2 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl262 a0 hu
    let p1 := fun hu => cl318 hu a1
    let p2 := fun hu => cl427 hu p0 p1 a4
    let p3 := fun hu => cl431 hu p2 p0 p1
    let p4 := of_not_ne (fun hu => cl102 p3 a6 hu)
    let p5 := fun hu => cl287 hu p4
    let p6 := of_not_ne (fun hu => cl50 hu a2 p5)
    let p7 := fun hu => cl243 hu p6
    let p8 := fun hu => cl282 p6 hu
    let p9 := of_not_ne (fun hu => cl94 p8 hu a5)
    let p10 := fun hu => cl307 hu p9
    let p11 := of_not_ne (fun hu => cl62 p1 p10 hu)
    let p12 := fun hu => cl248 hu p11
    let p13 := of_not_ne (fun hu => cl30 p7 hu p12)
    let p14 := fun hu => cl278 hu p11
    let p15 := fun hu => cl259 a0 hu
    let p16 := fun hu => cl240 hu a1
    let p17 := fun hu => cl429 hu p14 p15 p16
    let p18 := of_not_ne (fun hu => cl134 p17 hu a3)
    cl250 p13 p18
  have cl433 : col 12 = 0 → col 13 ≠ 1 → col 15 ≠ 0 → col 6 ≠ 0 → col 33 ≠ 2 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl243 hu a0
    let p1 := fun hu => cl282 a0 hu
    let p2 := of_not_ne (fun hu => cl94 p1 hu a5)
    let p3 := fun hu => cl307 hu p2
    let p4 := of_not_ne (fun hu => cl62 a2 p3 hu)
    let p5 := fun hu => cl248 hu p4
    let p6 := of_not_ne (fun hu => cl30 p0 hu p5)
    let p7 := fun hu => cl278 hu p4
    let p8 := fun hu => cl429 hu p7 a1 a3
    let p9 := of_not_ne (fun hu => cl134 p8 hu a4)
    cl250 p6 p9
  have cl434 : col 31 = 0 → col 12 ≠ 1 → col 33 ≠ 2 → col 26 ≠ 2 → col 23 ≠ 2 → col 9 ≠ 2 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl432 hu a0 a1 a2 a3 a4 a6
    let p1 := of_not_ne (fun hu => cl38 hu p0 a5)
    let p2 := fun hu => cl240 hu a0
    let p3 := of_not_ne (fun hu => cl424 p1 p2 hu)
    let p4 := fun hu => cl57 hu p3
    let p5 := fun hu => cl318 hu a0
    let p6 := fun hu => cl433 hu p4 p5 p2 a2 a4
    let p7 := of_not_ne (fun hu => cl50 p6 a1 hu)
    let p8 := fun hu => cl287 p7 hu
    let p9 := of_not_ne (fun hu => cl102 hu a6 p8)
    let p10 := fun hu => cl324 hu p9
    let p11 := fun hu => cl293 p3 hu
    let p12 := of_not_ne (fun hu => cl66 p10 hu p11)
    let p13 := fun hu => cl322 p12 hu
    let p14 := fun hu => cl270 hu p9
    let p15 := fun hu => cl416 hu
    let p16 := of_not_ne (fun hu => cl42 p14 p15 hu)
    let p17 := fun hu => cl209 hu p16
    let p18 := of_not_ne (fun hu => cl425 hu p13 p5 p17 p10)
    cl427 p18 p13 p5 a3
  have cl435 : col 19 ≠ 1 → col 25 = 0 → col 15 ≠ 0 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl427 hu a0 a2 a3
    cl431 a1 p0 a0 a2
  have cl436 : col 15 ≠ 0 → col 12 ≠ 1 → col 33 ≠ 2 → col 26 ≠ 2 → col 23 ≠ 2 → col 9 ≠ 2 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl434 hu a1 a2 a3 a4 a5 a6
    let p1 := fun hu => cl401 hu
    let p2 := of_not_ne (fun hu => cl126 p0 p1 hu)
    let p3 := fun hu => cl320 hu p2
    let p4 := of_not_ne (fun hu => cl62 a0 hu p3)
    let p5 := fun hu => cl307 p4 hu
    let p6 := of_not_ne (fun hu => cl94 hu p5 a4)
    let p7 := fun hu => cl282 hu p6
    let p8 := of_not_ne (fun hu => cl50 p7 a1 hu)
    let p9 := fun hu => cl287 p8 hu
    let p10 := of_not_ne (fun hu => cl102 hu a6 p9)
    let p11 := of_not_ne (fun hu => cl435 hu p10 a0 a3)
    let p12 := fun hu => cl262 hu p11
    let p13 := of_not_ne (fun hu => cl38 hu p12 a5)
    let p14 := fun hu => cl258 p13 hu
    let p15 := fun hu => cl247 hu p4
    let p16 := fun hu => cl245 hu p8
    let p17 := of_not_ne (fun hu => cl30 hu p15 p16)
    let p18 := fun hu => cl249 p17 hu
    let p19 := of_not_ne (fun hu => cl134 p18 hu a2)
    let p20 := fun hu => cl295 hu p19
    let p21 := fun hu => cl324 hu p10
    let p22 := fun hu => cl322 hu p11
    let p23 := of_not_ne (fun hu => cl66 p21 p22 hu)
    let p24 := fun hu => cl293 hu p23
    cl54 p14 p20 p24
  have cl437 : col 25 = 0 → col 7 ≠ 0 → col 12 ≠ 1 → col 33 ≠ 2 → col 38 = 1 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl225 hu a0
    let p1 := fun hu => cl333 hu a0
    let p2 := fun hu => cl338 hu a5
    let p3 := of_not_ne (fun hu => cl74 p1 hu p2)
    let p4 := fun hu => cl328 hu p3
    let p5 := fun hu => cl285 hu a0
    let p6 := of_not_ne (fun hu => cl50 p5 a2 hu)
    let p7 := fun hu => cl245 hu p6
    let p8 := of_not_ne (fun hu => cl30 a1 hu p7)
    let p9 := fun hu => cl250 p8 hu
    let p10 := of_not_ne (fun hu => cl134 hu p9 a3)
    let p11 := fun hu => cl192 hu p10
    let p12 := fun hu => cl196 hu a4
    let p13 := of_not_ne (fun hu => cl10 p11 p12 hu)
    let p14 := fun hu => cl188 p13 hu
    let p15 := of_not_ne (fun hu => cl70 hu p4 p14)
    let p16 := fun hu => cl252 hu p15
    let p17 := fun hu => cl257 hu a5
    let p18 := of_not_ne (fun hu => cl34 p16 hu p17)
    let p19 := fun hu => cl220 hu p18
    let p20 := fun hu => cl330 p15 hu
    let p21 := fun hu => cl379 hu a4
    let p22 := of_not_ne (fun hu => cl122 p20 p21 hu)
    let p23 := fun hu => cl230 hu p22
    cl22 p0 p19 p23
  have cl438 : col 12 ≠ 1 → col 37 = 2 → col 38 = 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl416 hu
    let p1 := fun hu => cl426 hu a1 a2 a3
    let p2 := fun hu => cl374 hu a1
    let p3 := fun hu => cl365 hu a1
    let p4 := fun hu => cl269 hu a1
    let p5 := fun hu => cl430 hu a2 a3
    let p6 := of_not_ne (fun hu => cl436 hu a0 p1 p2 p3 p4 p5)
    let p7 := fun hu => cl246 hu p6
    let p8 := fun hu => cl437 hu p7 a0 p1 a2 a3
    let p9 := of_not_ne (fun hu => cl102 p8 p5 hu)
    let p10 := fun hu => cl272 hu p9
    let p11 := of_not_ne (fun hu => cl42 hu p0 p10)
    let p12 := fun hu => cl207 hu p11
    let p13 := fun hu => cl312 p6 hu
    let p14 := fun hu => cl418 hu
    let p15 := of_not_ne (fun hu => cl114 p13 p14 hu)
    let p16 := fun hu => cl215 hu p15
    let p17 := of_not_ne (fun hu => cl18 p12 hu p16)
    let p18 := fun hu => cl211 p17 hu
    let p19 := fun hu => cl326 hu p9
    let p20 := of_not_ne (fun hu => cl66 hu p18 p19)
    let p21 := fun hu => cl321 p20 hu
    let p22 := fun hu => cl309 p6 hu
    let p23 := of_not_ne (fun hu => cl106 p22 hu p2)
    let p24 := fun hu => cl340 hu p23
    let p25 := fun hu => cl315 p6 hu
    let p26 := fun hu => cl217 p17 hu
    let p27 := of_not_ne (fun hu => cl118 p25 p26 hu)
    let p28 := fun hu => cl344 hu p27
    cl78 p21 p24 p28
  have cl439 : col 37 = 2 → col 38 = 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl430 hu a1 a2
    let p1 := of_not_ne (fun hu => cl438 hu a0 a1 a2)
    let p2 := fun hu => cl289 p1 hu
    let p3 := fun hu => cl386 hu a0
    let p4 := of_not_ne (fun hu => cl146 hu p2 p3)
    let p5 := fun hu => cl273 hu p4
    let p6 := fun hu => cl416 hu
    let p7 := of_not_ne (fun hu => cl42 p5 p6 hu)
    let p8 := fun hu => cl272 p7 hu
    let p9 := of_not_ne (fun hu => cl102 hu p0 p8)
    let p10 := fun hu => cl225 hu p9
    let p11 := fun hu => cl333 hu p9
    let p12 := fun hu => cl338 hu a2
    let p13 := of_not_ne (fun hu => cl74 p11 hu p12)
    let p14 := fun hu => cl328 hu p13
    let p15 := fun hu => cl283 p1 hu
    let p16 := fun hu => cl365 hu a0
    let p17 := of_not_ne (fun hu => cl94 hu p15 p16)
    let p18 := fun hu => cl306 hu p17
    let p19 := fun hu => cl374 hu a0
    let p20 := of_not_ne (fun hu => cl435 hu p9 p18 p19)
    let p21 := fun hu => cl262 hu p20
    let p22 := fun hu => cl269 hu a0
    let p23 := of_not_ne (fun hu => cl38 hu p21 p22)
    let p24 := fun hu => cl258 p23 hu
    let p25 := fun hu => cl324 hu p9
    let p26 := fun hu => cl322 hu p20
    let p27 := of_not_ne (fun hu => cl66 p25 p26 hu)
    let p28 := fun hu => cl293 hu p27
    let p29 := of_not_ne (fun hu => cl54 p24 hu p28)
    let p30 := fun hu => cl295 p29 hu
    let p31 := fun hu => cl426 hu a0 a1 a2
    let p32 := of_not_ne (fun hu => cl134 hu p30 p31)
    let p33 := fun hu => cl192 hu p32
    let p34 := fun hu => cl196 hu a1
    let p35 := of_not_ne (fun hu => cl10 p33 p34 hu)
    let p36 := fun hu => cl188 p35 hu
    let p37 := of_not_ne (fun hu => cl70 hu p14 p36)
    let p38 := fun hu => cl252 hu p37
    let p39 := fun hu => cl257 hu a2
    let p40 := of_not_ne (fun hu => cl34 p38 hu p39)
    let p41 := fun hu => cl220 hu p40
    let p42 := fun hu => cl330 p37 hu
    let p43 := fun hu => cl379 hu a1
    let p44 := of_not_ne (fun hu => cl122 p42 p43 hu)
    let p45 := fun hu => cl230 hu p44
    cl22 p10 p41 p45
  have cl440 : col 17 = 0 → col 5 ≠ 0 → col 30 ≠ 1 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl252 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 hu a3)
    let p2 := fun hu => cl220 hu p1
    let p3 := fun hu => cl330 a0 hu
    let p4 := of_not_ne (fun hu => cl122 p3 a2 hu)
    let p5 := fun hu => cl230 hu p4
    cl22 a1 p2 p5
  have cl441 : col 9 = 0 → col 13 ≠ 1 → col 25 = 0 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl261 a0 hu
    let p1 := fun hu => cl324 hu a2
    let p2 := fun hu => cl258 a0 hu
    let p3 := of_not_ne (fun hu => cl54 p2 a1 hu)
    let p4 := fun hu => cl293 p3 hu
    let p5 := of_not_ne (fun hu => cl66 p1 hu p4)
    let p6 := fun hu => cl322 p5 hu
    let p7 := of_not_ne (fun hu => cl78 p0 p6 hu)
    let p8 := fun hu => cl270 hu a2
    let p9 := fun hu => cl416 hu
    let p10 := of_not_ne (fun hu => cl42 p8 p9 hu)
    let p11 := fun hu => cl209 hu p10
    let p12 := of_not_ne (fun hu => cl425 hu p6 a3 p11 p1)
    let p13 := of_not_ne (fun hu => cl427 p12 p6 a3 hu)
    cl341 p7 p13
  have cl442 : col 37 = 0 → col 23 ≠ 1 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl285 hu a2
    let p1 := fun hu => cl363 hu a0
    let p2 := of_not_ne (fun hu => cl94 p1 a1 hu)
    let p3 := fun hu => cl284 hu p2
    let p4 := of_not_ne (fun hu => cl50 p0 hu p3)
    let p5 := fun hu => cl384 hu a0
    let p6 := fun hu => cl270 hu a2
    let p7 := fun hu => cl416 hu
    let p8 := of_not_ne (fun hu => cl42 p6 p7 hu)
    let p9 := fun hu => cl275 p8 hu
    let p10 := of_not_ne (fun hu => cl146 p5 hu p9)
    cl289 p4 p10
  have cl443 : col 37 = 1 → col 9 ≠ 0 → col 36 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl385 hu a0
    let p1 := of_not_ne (fun hu => cl146 hu p0 a2)
    let p2 := fun hu => cl375 hu p1
    let p3 := fun hu => cl417 hu
    let p4 := fun hu => cl268 hu a0
    let p5 := of_not_ne (fun hu => cl38 a1 p4 hu)
    let p6 := fun hu => cl266 p5 hu
    cl110 p2 p3 p6
  have cl444 : col 37 = 0 → col 25 = 0 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl442 a0 hu a1)
    let p1 := fun hu => cl307 hu p0
    let p2 := of_not_ne (fun hu => cl62 a2 p1 hu)
    let p3 := fun hu => cl317 p2 hu
    let p4 := fun hu => cl270 hu a1
    let p5 := fun hu => cl416 hu
    let p6 := of_not_ne (fun hu => cl42 p4 p5 hu)
    let p7 := fun hu => cl209 hu p6
    let p8 := fun hu => cl324 hu a1
    let p9 := of_not_ne (fun hu => cl425 p3 hu a2 p7 p8)
    let p10 := fun hu => cl372 hu a0
    let p11 := fun hu => cl311 p2 hu
    let p12 := of_not_ne (fun hu => cl106 p10 hu p11)
    cl340 p9 p12
  have cl445 : col 25 = 0 → col 15 ≠ 0 → col 38 = 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl444 hu a0 a1
    let p1 := fun hu => cl439 hu a2 a3
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl270 hu a0
    let p4 := fun hu => cl416 hu
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl275 p5 hu
    let p7 := of_not_ne (fun hu => cl443 p2 hu p6)
    let p8 := of_not_ne (fun hu => cl441 p7 hu a0 a1)
    let p9 := fun hu => cl57 p8 hu
    let p10 := of_not_ne (fun hu => cl424 p7 hu p9)
    let p11 := fun hu => cl231 p10 hu
    let p12 := fun hu => cl196 hu a2
    let p13 := fun hu => cl225 hu a0
    let p14 := fun hu => cl379 hu a2
    let p15 := fun hu => cl257 hu a3
    let p16 := fun hu => cl440 hu p13 p14 p15
    let p17 := fun hu => cl333 hu a0
    let p18 := fun hu => cl338 hu a3
    let p19 := of_not_ne (fun hu => cl74 p17 hu p18)
    let p20 := fun hu => cl328 hu p19
    let p21 := of_not_ne (fun hu => cl70 p16 p20 hu)
    let p22 := fun hu => cl188 hu p21
    let p23 := of_not_ne (fun hu => cl10 hu p12 p22)
    let p24 := fun hu => cl192 p23 hu
    let p25 := fun hu => cl295 p8 hu
    let p26 := of_not_ne (fun hu => cl134 p24 p25 hu)
    let p27 := fun hu => cl281 hu p26
    let p28 := of_not_ne (fun hu => cl46 p11 hu p27)
    let p29 := fun hu => cl277 p28 hu
    let p30 := fun hu => cl240 p10 hu
    let p31 := fun hu => cl401 hu
    let p32 := of_not_ne (fun hu => cl126 p30 p31 hu)
    let p33 := fun hu => cl320 hu p32
    cl62 a1 p29 p33
  have cl446 : col 2 = 0 → col 5 ≠ 2 → col 30 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl189 a0 hu
    let p1 := fun hu => cl362 hu a3
    let p2 := of_not_ne (fun hu => cl90 p0 hu p1)
    let p3 := fun hu => cl223 hu p2
    let p4 := of_not_ne (fun hu => cl22 hu p3 a1)
    let p5 := fun hu => cl186 a0 hu
    let p6 := fun hu => cl257 hu a3
    let p7 := fun hu => cl419 hu p3 p5 p6
    let p8 := of_not_ne (fun hu => cl122 hu a2 p7)
    cl228 p4 p8
  have cl447 : col 15 = 2 → col 19 ≠ 2 → col 13 ≠ 2 → col 26 ≠ 1 → col 23 ≠ 1 → col 33 ≠ 2 → col 16 ≠ 2 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl311 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu a3 p0)
    let p2 := fun hu => cl339 hu p1
    let p3 := of_not_ne (fun hu => cl78 p2 hu a1)
    let p4 := fun hu => cl322 hu p3
    let p5 := of_not_ne (fun hu => cl66 hu p4 a6)
    let p6 := fun hu => cl291 hu p5
    let p7 := of_not_ne (fun hu => cl54 p6 hu a2)
    let p8 := fun hu => cl308 a0 hu
    let p9 := of_not_ne (fun hu => cl94 hu a4 p8)
    let p10 := fun hu => cl282 hu p9
    let p11 := of_not_ne (fun hu => cl50 p10 hu a7)
    let p12 := fun hu => cl244 hu p11
    let p13 := fun hu => cl248 hu a0
    let p14 := of_not_ne (fun hu => cl30 hu p12 p13)
    let p15 := fun hu => cl249 p14 hu
    let p16 := of_not_ne (fun hu => cl134 p15 hu a5)
    cl295 p7 p16
  have cl448 : col 13 = 1 → col 11 ≠ 1 → col 6 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl295 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu p0 a3)
    let p2 := fun hu => cl279 hu p1
    let p3 := fun hu => cl235 hu a0
    let p4 := of_not_ne (fun hu => cl26 a2 p3 hu)
    let p5 := fun hu => cl233 p4 hu
    cl46 p2 a1 p5
  have cl449 : col 37 = 1 → col 33 ≠ 2 → col 36 ≠ 0 → col 4 ≠ 0 → col 16 ≠ 2 → col 12 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl385 hu a0
    let p2 := of_not_ne (fun hu => cl146 a2 p1 hu)
    let p3 := fun hu => cl377 hu p2
    let p4 := of_not_ne (fun hu => cl110 hu p0 p3)
    let p5 := fun hu => cl264 hu p4
    let p6 := fun hu => cl268 hu a0
    let p7 := of_not_ne (fun hu => cl38 p5 p6 hu)
    let p8 := fun hu => cl263 p7 hu
    let p9 := fun hu => cl260 p7 hu
    let p10 := fun hu => cl373 hu a0
    let p11 := fun hu => cl364 hu a0
    let p12 := fun hu => cl447 hu p8 p9 p10 p11 a1 a4 a5
    let p13 := of_not_ne (fun hu => cl62 a6 hu p12)
    let p14 := fun hu => cl277 hu p13
    let p15 := fun hu => cl237 hu p4
    let p16 := fun hu => cl448 hu p14 p15 a1
    let p17 := of_not_ne (fun hu => cl54 hu p16 p9)
    let p18 := fun hu => cl291 p17 hu
    let p19 := of_not_ne (fun hu => cl66 p18 hu a4)
    let p20 := fun hu => cl322 p19 hu
    let p21 := of_not_ne (fun hu => cl78 hu p20 p8)
    let p22 := fun hu => cl342 p21 hu
    let p23 := fun hu => cl316 p13 hu
    let p24 := fun hu => cl211 hu p19
    let p25 := of_not_ne (fun hu => cl18 a3 p24 hu)
    let p26 := fun hu => cl218 p25 hu
    cl118 p22 p23 p26
  have cl450 : col 16 = 1 → col 19 ≠ 2 → col 29 ≠ 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl322 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu p0 a1)
    let p2 := fun hu => cl342 p1 hu
    let p3 := fun hu => cl211 hu a0
    let p4 := of_not_ne (fun hu => cl18 a3 p3 hu)
    let p5 := fun hu => cl218 p4 hu
    cl118 p2 a2 p5
  have cl451 : col 15 = 1 → col 26 ≠ 0 → col 9 ≠ 0 → col 33 ≠ 2 → col 4 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl310 a0 hu
    let p1 := of_not_ne (fun hu => cl106 a1 p0 hu)
    let p2 := fun hu => cl341 hu p1
    let p3 := fun hu => cl316 a0 hu
    let p4 := fun hu => cl450 hu p2 p3 a4
    let p5 := of_not_ne (fun hu => cl66 hu p4 a5)
    let p6 := fun hu => cl291 hu p5
    let p7 := fun hu => cl321 p5 hu
    let p8 := of_not_ne (fun hu => cl78 p7 hu p2)
    let p9 := fun hu => cl262 hu p8
    let p10 := of_not_ne (fun hu => cl38 a2 p9 hu)
    let p11 := fun hu => cl260 p10 hu
    let p12 := of_not_ne (fun hu => cl54 p6 hu p11)
    let p13 := fun hu => cl277 hu a0
    let p14 := fun hu => cl417 hu
    let p15 := fun hu => cl266 p10 hu
    let p16 := of_not_ne (fun hu => cl110 hu p14 p15)
    let p17 := fun hu => cl237 hu p16
    cl448 p12 p13 p17 a3
  have cl452 : col 15 ≠ 0 → col 38 = 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl445 hu a0 a1 a2
    let p1 := fun hu => cl430 hu a1 a2
    let p2 := of_not_ne (fun hu => cl102 p0 p1 hu)
    let p3 := fun hu => cl227 hu p2
    let p4 := fun hu => cl379 hu a1
    let p5 := fun hu => cl446 hu p3 p4 a2
    let p6 := fun hu => cl196 hu a1
    let p7 := of_not_ne (fun hu => cl10 p5 p6 hu)
    let p8 := fun hu => cl194 p7 hu
    let p9 := fun hu => cl416 hu
    let p10 := fun hu => cl272 hu p2
    let p11 := of_not_ne (fun hu => cl42 hu p9 p10)
    let p12 := fun hu => cl273 p11 hu
    let p13 := fun hu => cl207 hu p11
    let p14 := fun hu => cl326 hu p2
    let p15 := fun hu => cl287 hu p2
    let p16 := fun hu => cl449 hu p8 p12 p13 p14 p15 a0
    let p17 := fun hu => cl439 hu a1 a2
    let p18 := of_not_ne (fun hu => cl150 hu p16 p17)
    let p19 := fun hu => cl372 hu p18
    let p20 := fun hu => cl267 hu p18
    let p21 := fun hu => cl451 hu p19 p20 p8 p13 p14
    let p22 := of_not_ne (fun hu => cl62 a0 p21 hu)
    let p23 := fun hu => cl311 p22 hu
    let p24 := of_not_ne (fun hu => cl106 p19 hu p23)
    let p25 := fun hu => cl340 hu p24
    let p26 := fun hu => cl401 hu
    let p27 := fun hu => cl320 p22 hu
    let p28 := of_not_ne (fun hu => cl126 hu p26 p27)
    let p29 := fun hu => cl363 hu p18
    let p30 := fun hu => cl308 p22 hu
    let p31 := of_not_ne (fun hu => cl94 p29 hu p30)
    let p32 := fun hu => cl283 hu p31
    let p33 := of_not_ne (fun hu => cl434 p28 p32 p8 p23 p30 hu p1)
    let p34 := fun hu => cl263 p33 hu
    let p35 := of_not_ne (fun hu => cl78 hu p25 p34)
    let p36 := fun hu => cl321 hu p35
    let p37 := of_not_ne (fun hu => cl50 hu p32 p15)
    let p38 := fun hu => cl240 hu p28
    let p39 := of_not_ne (fun hu => cl433 p37 hu a0 p38 p8 p30)
    let p40 := fun hu => cl292 p39 hu
    cl66 p36 p40 p14
  have cl453 : col 16 = 2 → col 19 ≠ 1 → col 38 = 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl323 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu a1 p0)
    let p2 := fun hu => cl261 hu p1
    let p3 := of_not_ne (fun hu => cl452 hu a2 a3)
    let p4 := fun hu => cl276 hu p3
    let p5 := fun hu => cl430 hu a2 a3
    let p6 := fun hu => cl326 a0 hu
    let p7 := of_not_ne (fun hu => cl102 hu p5 p6)
    let p8 := fun hu => cl246 hu p3
    let p9 := fun hu => cl270 hu p7
    let p10 := fun hu => cl416 hu
    let p11 := of_not_ne (fun hu => cl42 p9 p10 hu)
    let p12 := fun hu => cl275 p11 hu
    let p13 := fun hu => cl443 hu p2 p12
    let p14 := fun hu => cl439 hu a2 a3
    let p15 := of_not_ne (fun hu => cl150 hu p13 p14)
    let p16 := of_not_ne (fun hu => cl442 p15 hu p7)
    let p17 := fun hu => cl283 hu p16
    let p18 := of_not_ne (fun hu => cl437 p7 p8 p17 hu a2 a3)
    let p19 := fun hu => cl281 hu p18
    let p20 := of_not_ne (fun hu => cl46 p4 hu p19)
    let p21 := fun hu => cl232 hu p20
    let p22 := fun hu => cl318 p3 hu
    let p23 := fun hu => cl401 hu
    let p24 := of_not_ne (fun hu => cl126 p22 p23 hu)
    let p25 := fun hu => cl242 hu p24
    let p26 := of_not_ne (fun hu => cl26 hu p21 p25)
    let p27 := fun hu => cl234 p26 hu
    let p28 := fun hu => cl293 hu a0
    let p29 := of_not_ne (fun hu => cl54 p27 hu p28)
    let p30 := fun hu => cl259 hu p29
    let p31 := fun hu => cl237 p26 hu
    let p32 := fun hu => cl417 hu
    let p33 := of_not_ne (fun hu => cl110 p31 p32 hu)
    let p34 := fun hu => cl266 hu p33
    cl38 p2 p30 p34
  have cl454 : col 16 = 0 → col 19 ≠ 1 → col 15 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl210 hu a0
    let p1 := fun hu => cl312 a2 hu
    let p2 := fun hu => cl418 hu
    let p3 := of_not_ne (fun hu => cl114 p1 p2 hu)
    let p4 := fun hu => cl215 hu p3
    let p5 := of_not_ne (fun hu => cl18 p0 hu p4)
    let p6 := fun hu => cl315 a2 hu
    let p7 := fun hu => cl321 a0 hu
    let p8 := of_not_ne (fun hu => cl78 p7 a1 hu)
    let p9 := fun hu => cl344 p8 hu
    let p10 := of_not_ne (fun hu => cl118 p6 hu p9)
    cl217 p5 p10
  have cl455 : col 33 = 2 → col 13 ≠ 1 → col 15 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl296 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu a1 p0)
    let p2 := fun hu => cl234 hu p1
    let p3 := fun hu => cl276 hu a2
    let p4 := fun hu => cl281 hu a0
    let p5 := of_not_ne (fun hu => cl46 p3 hu p4)
    let p6 := fun hu => cl232 hu p5
    let p7 := fun hu => cl318 a2 hu
    let p8 := fun hu => cl401 hu
    let p9 := of_not_ne (fun hu => cl126 p7 p8 hu)
    let p10 := fun hu => cl242 hu p9
    cl26 p2 p6 p10
  have cl456 : col 19 ≠ 1 → col 38 = 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl430 hu a1 a2
    let p1 := of_not_ne (fun hu => cl452 hu a1 a2)
    let p2 := fun hu => cl454 hu a0 p1
    let p3 := fun hu => cl453 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => cl66 p2 hu p3)
    let p5 := fun hu => cl211 hu p4
    let p6 := fun hu => cl312 p1 hu
    let p7 := fun hu => cl418 hu
    let p8 := of_not_ne (fun hu => cl114 p6 p7 hu)
    let p9 := fun hu => cl215 hu p8
    let p10 := of_not_ne (fun hu => cl18 hu p5 p9)
    let p11 := fun hu => cl207 p10 hu
    let p12 := fun hu => cl416 hu
    let p13 := of_not_ne (fun hu => cl42 p11 p12 hu)
    let p14 := fun hu => cl272 p13 hu
    let p15 := of_not_ne (fun hu => cl102 hu p0 p14)
    let p16 := fun hu => cl246 hu p1
    let p17 := fun hu => cl292 hu p4
    let p18 := fun hu => cl455 hu p17 p1
    let p19 := of_not_ne (fun hu => cl437 p15 p16 hu p18 a1 a2)
    let p20 := fun hu => cl283 p19 hu
    let p21 := fun hu => cl442 hu p20 p15
    let p22 := fun hu => cl439 hu a1 a2
    let p23 := of_not_ne (fun hu => cl150 p21 hu p22)
    let p24 := fun hu => cl275 p13 hu
    let p25 := of_not_ne (fun hu => cl443 p23 hu p24)
    let p26 := fun hu => cl261 p25 hu
    let p27 := fun hu => cl309 p1 hu
    let p28 := fun hu => cl373 hu p23
    let p29 := of_not_ne (fun hu => cl106 p27 p28 hu)
    let p30 := fun hu => cl341 hu p29
    cl78 p26 a0 p30
  have cl457 : col 25 = 0 → col 23 ≠ 1 → col 13 ≠ 1 → col 16 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl442 hu a1 a0
    let p1 := of_not_ne (fun hu => cl150 p0 hu a4)
    let p2 := fun hu => cl270 hu a0
    let p3 := fun hu => cl416 hu
    let p4 := of_not_ne (fun hu => cl42 p2 p3 hu)
    let p5 := fun hu => cl275 p4 hu
    let p6 := of_not_ne (fun hu => cl443 p1 hu p5)
    let p7 := fun hu => cl324 hu a0
    let p8 := of_not_ne (fun hu => cl66 p7 a3 hu)
    let p9 := fun hu => cl293 hu p8
    let p10 := of_not_ne (fun hu => cl54 hu a2 p9)
    cl258 p6 p10
  have cl458 : col 12 = 1 → col 13 ≠ 1 → col 16 ≠ 1 → col 9 ≠ 1 → col 37 ≠ 2 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl283 a0 hu
    let p1 := fun hu => cl457 hu p0 a1 a2 a4
    let p2 := of_not_ne (fun hu => cl102 p1 a5 hu)
    let p3 := fun hu => cl326 hu p2
    let p4 := of_not_ne (fun hu => cl66 hu a2 p3)
    let p5 := fun hu => cl291 hu p4
    let p6 := of_not_ne (fun hu => cl54 p5 a1 hu)
    let p7 := fun hu => cl260 hu p6
    let p8 := of_not_ne (fun hu => cl38 hu a3 p7)
    let p9 := fun hu => cl417 hu
    let p10 := fun hu => cl416 hu
    let p11 := fun hu => cl272 hu p2
    let p12 := of_not_ne (fun hu => cl42 hu p10 p11)
    let p13 := fun hu => cl273 p12 hu
    let p14 := fun hu => cl289 a0 hu
    let p15 := of_not_ne (fun hu => cl146 p13 p14 hu)
    let p16 := fun hu => cl377 hu p15
    let p17 := of_not_ne (fun hu => cl110 hu p9 p16)
    cl264 p8 p17
  have cl459 : col 13 ≠ 1 → col 38 = 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl416 hu
    let p1 := of_not_ne (fun hu => cl452 hu a1 a2)
    let p2 := fun hu => cl246 hu p1
    let p3 := of_not_ne (fun hu => cl456 hu a1 a2)
    let p4 := fun hu => cl322 hu p3
    let p5 := fun hu => cl262 hu p3
    let p6 := fun hu => cl439 hu a1 a2
    let p7 := fun hu => cl430 hu a1 a2
    let p8 := fun hu => cl458 hu a0 p4 p5 p6 p7
    let p9 := fun hu => cl455 hu a0 p1
    let p10 := fun hu => cl437 hu p2 p8 p9 a1 a2
    let p11 := of_not_ne (fun hu => cl102 p10 p7 hu)
    let p12 := fun hu => cl272 hu p11
    let p13 := of_not_ne (fun hu => cl42 hu p0 p12)
    let p14 := fun hu => cl273 p13 hu
    let p15 := fun hu => cl326 hu p11
    let p16 := of_not_ne (fun hu => cl66 hu p4 p15)
    let p17 := fun hu => cl291 hu p16
    let p18 := of_not_ne (fun hu => cl54 p17 a0 hu)
    let p19 := fun hu => cl260 hu p18
    let p20 := of_not_ne (fun hu => cl38 hu p5 p19)
    let p21 := fun hu => cl267 p20 hu
    let p22 := of_not_ne (fun hu => cl150 p21 hu p6)
    let p23 := fun hu => cl385 hu p22
    let p24 := fun hu => cl264 p20 hu
    let p25 := fun hu => cl417 hu
    let p26 := of_not_ne (fun hu => cl110 p24 p25 hu)
    let p27 := fun hu => cl377 p26 hu
    cl146 p14 p23 p27
  have cl460 : col 38 = 1 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl459 hu a0 a1)
    let p1 := fun hu => cl295 p0 hu
    let p2 := of_not_ne (fun hu => cl452 hu a0 a1)
    let p3 := fun hu => cl246 hu p2
    let p4 := fun hu => cl259 hu p0
    let p5 := fun hu => cl235 hu p0
    let p6 := fun hu => cl318 p2 hu
    let p7 := fun hu => cl401 hu
    let p8 := of_not_ne (fun hu => cl126 p6 p7 hu)
    let p9 := fun hu => cl242 hu p8
    let p10 := of_not_ne (fun hu => cl26 hu p5 p9)
    let p11 := fun hu => cl237 p10 hu
    let p12 := fun hu => cl417 hu
    let p13 := of_not_ne (fun hu => cl110 p11 p12 hu)
    let p14 := fun hu => cl266 hu p13
    let p15 := of_not_ne (fun hu => cl38 hu p4 p14)
    let p16 := fun hu => cl267 p15 hu
    let p17 := fun hu => cl439 hu a0 a1
    let p18 := of_not_ne (fun hu => cl150 p16 hu p17)
    let p19 := fun hu => cl385 hu p18
    let p20 := fun hu => cl377 p13 hu
    let p21 := of_not_ne (fun hu => cl146 hu p19 p20)
    let p22 := fun hu => cl288 hu p21
    let p23 := fun hu => cl306 p2 hu
    let p24 := fun hu => cl364 hu p18
    let p25 := of_not_ne (fun hu => cl94 p23 p24 hu)
    let p26 := fun hu => cl284 hu p25
    let p27 := of_not_ne (fun hu => cl50 p22 hu p26)
    let p28 := fun hu => cl244 hu p27
    let p29 := of_not_ne (fun hu => cl30 p3 p28 hu)
    let p30 := fun hu => cl251 p29 hu
    let p31 := of_not_ne (fun hu => cl134 hu p1 p30)
    let p32 := fun hu => cl192 hu p31
    let p33 := fun hu => cl196 hu a0
    let p34 := of_not_ne (fun hu => cl10 p32 p33 hu)
    let p35 := fun hu => cl430 hu a0 a1
    let p36 := fun hu => cl273 hu p21
    let p37 := fun hu => cl416 hu
    let p38 := of_not_ne (fun hu => cl42 p36 p37 hu)
    let p39 := fun hu => cl272 p38 hu
    let p40 := of_not_ne (fun hu => cl102 hu p35 p39)
    let p41 := fun hu => cl225 hu p40
    let p42 := fun hu => cl379 hu a0
    let p43 := fun hu => cl257 hu a1
    let p44 := fun hu => cl440 hu p41 p42 p43
    let p45 := fun hu => cl333 hu p40
    let p46 := fun hu => cl338 hu a1
    let p47 := of_not_ne (fun hu => cl74 p45 hu p46)
    let p48 := fun hu => cl328 hu p47
    let p49 := of_not_ne (fun hu => cl70 p44 p48 hu)
    cl188 p34 p49
  have cl461 : col 25 = 0 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl225 hu a0
    let p1 := fun hu => cl460 hu a1
    let p2 := fun hu => cl389 hu a1
    let p3 := of_not_ne (fun hu => cl154 hu p1 p2)
    let p4 := fun hu => cl204 hu p3
    let p5 := fun hu => cl333 hu a0
    let p6 := fun hu => cl338 hu a1
    let p7 := of_not_ne (fun hu => cl74 p5 hu p6)
    let p8 := fun hu => cl202 hu p7
    let p9 := of_not_ne (fun hu => cl14 p4 p8 hu)
    let p10 := fun hu => cl200 p9 hu
    let p11 := of_not_ne (fun hu => cl22 p0 hu p10)
    let p12 := fun hu => cl229 p11 hu
    let p13 := fun hu => cl257 hu a1
    let p14 := fun hu => cl440 hu p0 p12 p13
    let p15 := fun hu => cl328 hu p7
    let p16 := of_not_ne (fun hu => cl70 p14 p15 hu)
    let p17 := fun hu => cl378 hu p3
    let p18 := of_not_ne (fun hu => cl122 p17 p12 hu)
    cl332 p16 p18
  have cl462 : col 33 ≠ 2 → col 19 ≠ 2 → col 6 ≠ 0 → col 16 ≠ 2 → col 23 ≠ 1 → col 12 ≠ 2 → col 13 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl401 hu
    let p1 := fun hu => cl235 hu a6
    let p2 := of_not_ne (fun hu => cl26 a2 p1 hu)
    let p3 := fun hu => cl242 p2 hu
    let p4 := of_not_ne (fun hu => cl126 hu p0 p3)
    let p5 := fun hu => cl318 hu p4
    let p6 := of_not_ne (fun hu => cl448 a6 hu a2 a0)
    let p7 := fun hu => cl277 p6 hu
    let p8 := fun hu => cl57 a6 hu
    let p9 := fun hu => cl292 a6 hu
    let p10 := of_not_ne (fun hu => cl66 hu p9 a3)
    let p11 := fun hu => cl321 p10 hu
    let p12 := of_not_ne (fun hu => cl78 p11 hu a1)
    let p13 := fun hu => cl340 p12 hu
    let p14 := fun hu => cl447 hu a1 p8 p13 a4 a0 a3 a5
    cl62 p5 p7 p14
  have cl463 : col 12 = 1 → col 13 = 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl460 hu a2
    let p1 := fun hu => cl389 hu a2
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl195 hu p2
    let p4 := fun hu => cl417 hu
    let p5 := fun hu => cl416 hu
    let p6 := fun hu => cl461 hu a2
    let p7 := fun hu => cl286 a0 hu
    let p8 := of_not_ne (fun hu => cl102 p6 p7 hu)
    let p9 := fun hu => cl272 hu p8
    let p10 := of_not_ne (fun hu => cl42 hu p5 p9)
    let p11 := fun hu => cl273 p10 hu
    let p12 := fun hu => cl289 a0 hu
    let p13 := of_not_ne (fun hu => cl146 p11 p12 hu)
    let p14 := fun hu => cl377 hu p13
    let p15 := of_not_ne (fun hu => cl110 hu p4 p14)
    let p16 := fun hu => cl264 hu p15
    let p17 := fun hu => cl259 hu a1
    let p18 := of_not_ne (fun hu => cl38 p16 p17 hu)
    let p19 := fun hu => cl263 p18 hu
    let p20 := fun hu => cl237 hu p15
    let p21 := fun hu => cl326 hu p8
    let p22 := fun hu => cl283 a0 hu
    let p23 := fun hu => cl53 a0 hu
    let p24 := of_not_ne (fun hu => cl462 hu p19 p20 p21 p22 p23 a1)
    let p25 := fun hu => cl194 hu p24
    let p26 := of_not_ne (fun hu => cl10 p3 hu p25)
    let p27 := fun hu => cl190 p26 hu
    let p28 := fun hu => cl362 hu a2
    let p29 := of_not_ne (fun hu => cl90 hu p27 p28)
    let p30 := fun hu => cl222 hu p29
    let p31 := fun hu => cl227 hu p8
    let p32 := of_not_ne (fun hu => cl22 p30 hu p31)
    let p33 := fun hu => cl229 p32 hu
    let p34 := fun hu => cl257 hu a2
    let p35 := fun hu => cl440 hu p30 p33 p34
    let p36 := fun hu => cl187 p26 hu
    let p37 := of_not_ne (fun hu => cl70 p35 p36 hu)
    let p38 := fun hu => cl378 hu p2
    let p39 := of_not_ne (fun hu => cl122 p38 p33 hu)
    cl332 p37 p39
  have cl464 : col 15 = 2 → col 26 ≠ 1 → col 37 ≠ 2 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl311 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu a1 p0)
    let p2 := fun hu => cl372 p1 hu
    let p3 := fun hu => cl308 a0 hu
    let p4 := of_not_ne (fun hu => cl94 a3 hu p3)
    let p5 := fun hu => cl364 p4 hu
    cl150 p2 p5 a2
  have cl465 : col 9 = 2 → col 19 ≠ 0 → col 23 ≠ 0 → col 7 ≠ 0 → col 13 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl401 hu
    let p1 := fun hu => cl417 hu
    let p2 := fun hu => cl266 a0 hu
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl237 hu p3
    let p5 := fun hu => cl235 hu a4
    let p6 := of_not_ne (fun hu => cl26 p4 p5 hu)
    let p7 := fun hu => cl242 p6 hu
    let p8 := of_not_ne (fun hu => cl126 hu p0 p7)
    let p9 := fun hu => cl318 hu p8
    let p10 := fun hu => cl263 a0 hu
    let p11 := of_not_ne (fun hu => cl78 a1 hu p10)
    let p12 := fun hu => cl340 p11 hu
    let p13 := fun hu => cl269 a0 hu
    let p14 := fun hu => cl464 hu p12 p13 a2
    let p15 := of_not_ne (fun hu => cl62 p9 hu p14)
    let p16 := fun hu => cl247 hu p15
    let p17 := of_not_ne (fun hu => cl30 a3 p16 hu)
    let p18 := fun hu => cl277 hu p15
    let p19 := of_not_ne (fun hu => cl448 a4 p18 p4 hu)
    cl251 p17 p19
  have cl466 : col 25 = 2 → col 12 ≠ 1 → col 13 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl292 a2 hu
    let p1 := fun hu => cl326 hu a0
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl287 hu a0
    let p4 := of_not_ne (fun hu => cl50 hu a1 p3)
    let p5 := fun hu => cl282 p4 hu
    let p6 := fun hu => cl259 hu a2
    let p7 := fun hu => cl321 p2 hu
    let p8 := fun hu => cl243 hu p4
    let p9 := fun hu => cl465 hu p7 p5 p8 a2
    let p10 := of_not_ne (fun hu => cl38 hu p6 p9)
    let p11 := fun hu => cl267 p10 hu
    let p12 := fun hu => cl416 hu
    let p13 := fun hu => cl272 hu a0
    let p14 := of_not_ne (fun hu => cl42 hu p12 p13)
    let p15 := fun hu => cl273 p14 hu
    let p16 := fun hu => cl264 p10 hu
    let p17 := fun hu => cl417 hu
    let p18 := of_not_ne (fun hu => cl110 p16 p17 hu)
    let p19 := fun hu => cl377 p18 hu
    let p20 := of_not_ne (fun hu => cl146 p15 hu p19)
    let p21 := fun hu => cl385 p20 hu
    let p22 := of_not_ne (fun hu => cl150 p11 p21 hu)
    let p23 := fun hu => cl365 hu p22
    let p24 := of_not_ne (fun hu => cl94 p5 hu p23)
    let p25 := fun hu => cl307 hu p24
    let p26 := fun hu => cl57 a2 hu
    let p27 := of_not_ne (fun hu => cl424 p10 hu p26)
    let p28 := fun hu => cl240 p27 hu
    let p29 := fun hu => cl401 hu
    let p30 := of_not_ne (fun hu => cl126 p28 p29 hu)
    let p31 := fun hu => cl320 hu p30
    let p32 := of_not_ne (fun hu => cl62 hu p25 p31)
    let p33 := of_not_ne (fun hu => cl454 p2 hu p32)
    let p34 := fun hu => cl309 p32 hu
    let p35 := fun hu => cl374 hu p22
    let p36 := of_not_ne (fun hu => cl106 p34 hu p35)
    cl340 p33 p36
  have cl467 : col 19 ≠ 1 → col 15 = 0 → col 19 ≠ 0 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl454 hu a0 a1
    let p1 := of_not_ne (fun hu => cl78 a2 a0 hu)
    let p2 := fun hu => cl323 hu p1
    cl66 p0 a3 p2
  have cl468 : col 15 = 0 → col 9 = 0 → col 12 ≠ 1 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl267 a1 hu
    let p1 := fun hu => cl309 a0 hu
    let p2 := fun hu => cl261 a1 hu
    let p3 := of_not_ne (fun hu => cl467 hu a0 p2 a3)
    let p4 := fun hu => cl340 p3 hu
    let p5 := of_not_ne (fun hu => cl106 p1 p4 hu)
    let p6 := fun hu => cl374 p5 hu
    let p7 := of_not_ne (fun hu => cl150 p0 hu p6)
    let p8 := fun hu => cl385 hu p7
    let p9 := fun hu => cl264 a1 hu
    let p10 := fun hu => cl417 hu
    let p11 := of_not_ne (fun hu => cl110 p9 p10 hu)
    let p12 := fun hu => cl377 p11 hu
    let p13 := of_not_ne (fun hu => cl146 hu p8 p12)
    let p14 := fun hu => cl288 hu p13
    let p15 := fun hu => cl306 a0 hu
    let p16 := fun hu => cl364 hu p7
    let p17 := of_not_ne (fun hu => cl94 p15 p16 hu)
    let p18 := fun hu => cl284 hu p17
    cl50 p14 a2 p18
  have cl469 : col 9 = 0 → col 12 ≠ 1 → col 33 ≠ 1 → col 16 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl267 a0 hu
    let p1 := of_not_ne (fun hu => cl424 a0 hu a4)
    let p2 := fun hu => cl231 p1 hu
    let p3 := fun hu => cl468 hu a0 a1 a3
    let p4 := fun hu => cl240 p1 hu
    let p5 := fun hu => cl401 hu
    let p6 := of_not_ne (fun hu => cl126 p4 p5 hu)
    let p7 := fun hu => cl320 hu p6
    let p8 := of_not_ne (fun hu => cl62 p3 hu p7)
    let p9 := fun hu => cl277 hu p8
    let p10 := of_not_ne (fun hu => cl46 p2 p9 hu)
    let p11 := fun hu => cl281 p10 hu
    let p12 := of_not_ne (fun hu => cl134 hu a2 p11)
    let p13 := fun hu => cl249 hu p12
    let p14 := fun hu => cl247 hu p8
    let p15 := of_not_ne (fun hu => cl30 p13 p14 hu)
    let p16 := fun hu => cl245 p15 hu
    let p17 := of_not_ne (fun hu => cl50 hu a1 p16)
    let p18 := fun hu => cl288 p17 hu
    let p19 := fun hu => cl264 a0 hu
    let p20 := fun hu => cl417 hu
    let p21 := of_not_ne (fun hu => cl110 p19 p20 hu)
    let p22 := fun hu => cl377 p21 hu
    let p23 := of_not_ne (fun hu => cl146 p18 hu p22)
    let p24 := fun hu => cl385 p23 hu
    let p25 := fun hu => cl282 p17 hu
    let p26 := fun hu => cl307 p8 hu
    let p27 := of_not_ne (fun hu => cl94 p25 p26 hu)
    let p28 := fun hu => cl365 p27 hu
    cl150 p0 p24 p28
  have cl470 : col 7 ≠ 0 → col 23 ≠ 0 → col 9 = 2 → col 13 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl401 hu
    let p1 := fun hu => cl417 hu
    let p2 := fun hu => cl266 a2 hu
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl237 hu p3
    let p5 := fun hu => cl235 hu a3
    let p6 := of_not_ne (fun hu => cl26 p4 p5 hu)
    let p7 := fun hu => cl242 p6 hu
    let p8 := of_not_ne (fun hu => cl126 hu p0 p7)
    let p9 := fun hu => cl318 hu p8
    let p10 := of_not_ne (fun hu => cl465 a2 hu a1 a0 a3)
    let p11 := fun hu => cl79 p10 hu
    let p12 := fun hu => cl321 hu p10
    let p13 := fun hu => cl292 a3 hu
    let p14 := of_not_ne (fun hu => cl66 p12 p13 hu)
    let p15 := fun hu => cl212 hu p14
    let p16 := of_not_ne (fun hu => cl425 hu p11 p9 p15 p12)
    let p17 := of_not_ne (fun hu => cl427 p16 p11 p9 hu)
    let p18 := fun hu => cl311 hu p17
    let p19 := of_not_ne (fun hu => cl62 p9 hu p18)
    let p20 := fun hu => cl247 hu p19
    let p21 := of_not_ne (fun hu => cl30 a0 p20 hu)
    let p22 := fun hu => cl277 hu p19
    let p23 := of_not_ne (fun hu => cl448 a3 p22 p4 hu)
    cl251 p21 p23
  have cl471 : col 23 ≠ 0 → col 12 ≠ 1 → col 13 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl295 a2 hu
    let p1 := fun hu => cl292 a2 hu
    let p2 := fun hu => cl57 a2 hu
    let p3 := fun hu => cl469 hu a1 p0 p1 p2
    let p4 := fun hu => cl259 hu a2
    let p5 := of_not_ne (fun hu => cl38 p3 p4 hu)
    let p6 := of_not_ne (fun hu => cl470 hu a0 p5 a2)
    let p7 := fun hu => cl246 p6 hu
    let p8 := fun hu => cl243 p6 hu
    let p9 := of_not_ne (fun hu => cl50 p8 a1 hu)
    let p10 := fun hu => cl284 p9 hu
    let p11 := of_not_ne (fun hu => cl94 a0 hu p10)
    let p12 := fun hu => cl307 hu p11
    let p13 := of_not_ne (fun hu => cl62 p7 p12 hu)
    let p14 := fun hu => cl317 p13 hu
    let p15 := fun hu => cl269 p5 hu
    let p16 := of_not_ne (fun hu => cl464 p13 hu p15 a0)
    let p17 := fun hu => cl340 hu p16
    let p18 := fun hu => cl263 p5 hu
    let p19 := of_not_ne (fun hu => cl78 hu p17 p18)
    let p20 := fun hu => cl321 hu p19
    let p21 := of_not_ne (fun hu => cl425 p14 p17 p7 hu p20)
    let p22 := of_not_ne (fun hu => cl66 p20 p1 hu)
    cl212 p21 p22
  have cl472 : col 13 = 1 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl463 hu a0 a1
    let p1 := of_not_ne (fun hu => cl471 hu p0 a0)
    let p2 := fun hu => cl363 p1 hu
    let p3 := fun hu => cl295 a0 hu
    let p4 := fun hu => cl292 a0 hu
    let p5 := fun hu => cl57 a0 hu
    let p6 := fun hu => cl469 hu p0 p3 p4 p5
    let p7 := fun hu => cl259 hu a0
    let p8 := of_not_ne (fun hu => cl38 p6 p7 hu)
    let p9 := fun hu => cl269 p8 hu
    let p10 := of_not_ne (fun hu => cl150 p2 hu p9)
    let p11 := fun hu => cl282 hu p1
    let p12 := of_not_ne (fun hu => cl50 p11 p0 hu)
    let p13 := fun hu => cl290 p12 hu
    cl443 p10 p6 p13
  have cl473 : col 23 = 0 → col 12 ≠ 1 → col 37 ≠ 2 → col 9 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl363 a0 hu
    let p1 := of_not_ne (fun hu => cl150 p0 hu a2)
    let p2 := fun hu => cl282 hu a0
    let p3 := of_not_ne (fun hu => cl50 p2 a1 hu)
    let p4 := fun hu => cl290 p3 hu
    cl443 p1 a3 p4
  have cl474 : col 15 = 2 → col 23 ≠ 0 → col 15 ≠ 0 → col 4 ≠ 2 → col 16 ≠ 0 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl317 a0 hu
    let p1 := of_not_ne (fun hu => cl425 p0 hu a2 a3 a4)
    let p2 := of_not_ne (fun hu => cl464 a0 hu a5 a1)
    cl340 p1 p2
  have cl475 : col 9 = 2 → col 16 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl472 hu a2
    let p1 := fun hu => cl260 a0 hu
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl294 p2 hu
    let p4 := fun hu => cl460 hu a2
    let p5 := fun hu => cl389 hu a2
    let p6 := of_not_ne (fun hu => cl154 hu p4 p5)
    let p7 := fun hu => cl195 hu p6
    let p8 := fun hu => cl461 hu a2
    let p9 := fun hu => cl291 p2 hu
    let p10 := of_not_ne (fun hu => cl66 p9 a1 hu)
    let p11 := fun hu => cl326 p10 hu
    let p12 := of_not_ne (fun hu => cl102 p8 hu p11)
    let p13 := fun hu => cl334 hu p12
    let p14 := fun hu => cl338 hu a2
    let p15 := of_not_ne (fun hu => cl74 hu p13 p14)
    let p16 := fun hu => cl327 hu p15
    let p17 := fun hu => cl378 hu p6
    let p18 := fun hu => cl226 hu p12
    let p19 := fun hu => cl257 hu a2
    let p20 := fun hu => cl419 hu p18 p16 p19
    let p21 := of_not_ne (fun hu => cl122 p17 hu p20)
    let p22 := fun hu => cl331 hu p21
    let p23 := of_not_ne (fun hu => cl70 p16 p22 hu)
    let p24 := fun hu => cl188 hu p23
    let p25 := of_not_ne (fun hu => cl10 p7 hu p24)
    let p26 := fun hu => cl193 p25 hu
    let p27 := of_not_ne (fun hu => cl134 p3 p26 hu)
    let p28 := fun hu => cl455 p27 p0 hu
    let p29 := fun hu => cl286 hu p12
    let p30 := fun hu => cl269 a0 hu
    let p31 := fun hu => cl40 hu a0
    let p32 := fun hu => cl473 hu p29 p30 p31
    let p33 := fun hu => cl212 hu p10
    let p34 := fun hu => cl474 hu p32 p28 p33 p9 p30
    let p35 := of_not_ne (fun hu => cl62 p28 hu p34)
    let p36 := fun hu => cl247 hu p35
    let p37 := fun hu => cl251 hu p27
    let p38 := of_not_ne (fun hu => cl30 hu p36 p37)
    let p39 := fun hu => cl243 p38 hu
    let p40 := fun hu => cl307 p35 hu
    let p41 := of_not_ne (fun hu => cl94 p32 p40 hu)
    let p42 := fun hu => cl284 hu p41
    cl50 p39 p29 p42
  have cl476 : col 15 = 1 → col 26 ≠ 0 → col 19 ≠ 1 → col 12 ≠ 1 → col 23 ≠ 0 → col 16 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl461 hu a6
    let p1 := fun hu => cl310 a0 hu
    let p2 := of_not_ne (fun hu => cl106 a1 p1 hu)
    let p3 := fun hu => cl341 hu p2
    let p4 := of_not_ne (fun hu => cl78 hu a2 p3)
    let p5 := fun hu => cl321 hu p4
    let p6 := of_not_ne (fun hu => cl66 p5 a5 hu)
    let p7 := fun hu => cl326 p6 hu
    let p8 := of_not_ne (fun hu => cl102 p0 hu p7)
    let p9 := fun hu => cl334 hu p8
    let p10 := fun hu => cl338 hu a6
    let p11 := of_not_ne (fun hu => cl74 hu p9 p10)
    let p12 := fun hu => cl327 hu p11
    let p13 := fun hu => cl460 hu a6
    let p14 := fun hu => cl389 hu a6
    let p15 := of_not_ne (fun hu => cl154 hu p13 p14)
    let p16 := fun hu => cl378 hu p15
    let p17 := fun hu => cl226 hu p8
    let p18 := fun hu => cl257 hu a6
    let p19 := fun hu => cl419 hu p17 p12 p18
    let p20 := of_not_ne (fun hu => cl122 p16 hu p19)
    let p21 := fun hu => cl331 hu p20
    let p22 := fun hu => cl195 hu p15
    let p23 := fun hu => cl471 a4 a3 hu
    let p24 := fun hu => cl293 hu p6
    let p25 := of_not_ne (fun hu => cl54 hu p23 p24)
    let p26 := fun hu => cl294 p25 hu
    let p27 := fun hu => cl307 a0 hu
    let p28 := of_not_ne (fun hu => cl94 a4 p27 hu)
    let p29 := fun hu => cl284 hu p28
    let p30 := of_not_ne (fun hu => cl50 hu a3 p29)
    let p31 := fun hu => cl243 hu p30
    let p32 := fun hu => cl247 hu a0
    let p33 := of_not_ne (fun hu => cl30 p31 p32 hu)
    let p34 := fun hu => cl251 p33 hu
    let p35 := of_not_ne (fun hu => cl134 p26 hu p34)
    let p36 := fun hu => cl193 hu p35
    let p37 := of_not_ne (fun hu => cl10 p22 p36 hu)
    let p38 := fun hu => cl188 p37 hu
    cl70 p12 p21 p38
  have cl477 : col 16 ≠ 0 → col 15 = 2 → col 15 ≠ 0 → col 37 ≠ 2 → col 23 ≠ 0 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl66 a0 a5 hu)
    let p1 := fun hu => cl212 hu p0
    cl474 a1 a4 a2 p1 a0 a3
  have cl478 : col 15 ≠ 0 → col 15 ≠ 1 → col 12 ≠ 1 → col 37 ≠ 2 → col 23 ≠ 0 → col 16 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl401 hu
    let p1 := of_not_ne (fun hu => cl62 a0 a1 hu)
    let p2 := fun hu => cl320 p1 hu
    let p3 := of_not_ne (fun hu => cl126 hu p0 p2)
    let p4 := of_not_ne (fun hu => cl477 hu p1 a0 a3 a4 a5)
    let p5 := fun hu => cl291 hu p4
    let p6 := fun hu => cl471 a4 a2 hu
    let p7 := of_not_ne (fun hu => cl54 p5 p6 hu)
    let p8 := fun hu => cl296 p7 hu
    let p9 := fun hu => cl311 p1 hu
    let p10 := fun hu => cl308 p1 hu
    let p11 := fun hu => cl475 hu a5 a6
    let p12 := of_not_ne (fun hu => cl434 p3 a2 p8 p9 p10 p11 hu)
    let p13 := fun hu => cl334 hu p12
    let p14 := fun hu => cl338 hu a6
    let p15 := of_not_ne (fun hu => cl74 hu p13 p14)
    let p16 := fun hu => cl327 hu p15
    let p17 := fun hu => cl460 hu a6
    let p18 := fun hu => cl389 hu a6
    let p19 := of_not_ne (fun hu => cl154 hu p17 p18)
    let p20 := fun hu => cl195 hu p19
    let p21 := fun hu => cl278 hu p1
    let p22 := fun hu => cl240 hu p3
    let p23 := fun hu => cl429 hu p21 p6 p22
    let p24 := of_not_ne (fun hu => cl134 p23 hu p8)
    let p25 := fun hu => cl193 hu p24
    let p26 := of_not_ne (fun hu => cl10 p20 p25 hu)
    let p27 := fun hu => cl188 p26 hu
    let p28 := of_not_ne (fun hu => cl70 p16 hu p27)
    let p29 := fun hu => cl378 hu p19
    let p30 := fun hu => cl226 hu p12
    let p31 := fun hu => cl257 hu a6
    let p32 := fun hu => cl419 hu p30 p16 p31
    let p33 := of_not_ne (fun hu => cl122 p29 hu p32)
    cl331 p28 p33
  have cl479 : col 9 = 1 → col 12 ≠ 1 → col 37 ≠ 2 → col 23 ≠ 0 → col 16 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl461 hu a5
    let p1 := fun hu => cl262 a0 hu
    let p2 := fun hu => cl268 a0 hu
    let p3 := of_not_ne (fun hu => cl150 hu p2 a2)
    let p4 := fun hu => cl372 hu p3
    let p5 := fun hu => cl476 hu p4 p1 a1 a3 a4 a5
    let p6 := of_not_ne (fun hu => cl478 hu p5 a1 a2 a3 a4 a5)
    let p7 := fun hu => cl454 hu p1 p6
    let p8 := of_not_ne (fun hu => cl66 p7 a4 hu)
    let p9 := fun hu => cl326 p8 hu
    let p10 := of_not_ne (fun hu => cl102 p0 hu p9)
    let p11 := fun hu => cl334 hu p10
    let p12 := fun hu => cl338 hu a5
    let p13 := of_not_ne (fun hu => cl74 hu p11 p12)
    let p14 := fun hu => cl327 hu p13
    let p15 := fun hu => cl460 hu a5
    let p16 := fun hu => cl389 hu a5
    let p17 := of_not_ne (fun hu => cl154 hu p15 p16)
    let p18 := fun hu => cl378 hu p17
    let p19 := fun hu => cl226 hu p10
    let p20 := fun hu => cl257 hu a5
    let p21 := fun hu => cl419 hu p19 p14 p20
    let p22 := of_not_ne (fun hu => cl122 p18 hu p21)
    let p23 := fun hu => cl331 hu p22
    let p24 := fun hu => cl195 hu p17
    let p25 := fun hu => cl259 a0 hu
    let p26 := fun hu => cl293 hu p8
    let p27 := of_not_ne (fun hu => cl54 hu p25 p26)
    let p28 := fun hu => cl294 p27 hu
    let p29 := fun hu => cl455 hu p25 p6
    let p30 := of_not_ne (fun hu => cl134 p28 hu p29)
    let p31 := fun hu => cl193 hu p30
    let p32 := of_not_ne (fun hu => cl10 p24 p31 hu)
    let p33 := fun hu => cl188 p32 hu
    cl70 p14 p23 p33
  have cl480 : col 12 ≠ 1 → col 37 ≠ 2 → col 23 ≠ 0 → col 16 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl479 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl475 hu a3 a4
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl267 p2 hu
    let p4 := of_not_ne (fun hu => cl150 p3 hu a1)
    let p5 := fun hu => cl385 hu p4
    let p6 := fun hu => cl264 p2 hu
    let p7 := fun hu => cl417 hu
    let p8 := of_not_ne (fun hu => cl110 p6 p7 hu)
    let p9 := fun hu => cl377 p8 hu
    let p10 := of_not_ne (fun hu => cl146 hu p5 p9)
    let p11 := fun hu => cl288 hu p10
    let p12 := fun hu => cl468 hu p2 a0 a3
    let p13 := of_not_ne (fun hu => cl478 p12 hu a0 a1 a2 a3 a4)
    let p14 := fun hu => cl307 p13 hu
    let p15 := of_not_ne (fun hu => cl94 a2 p14 hu)
    let p16 := fun hu => cl284 hu p15
    cl50 p11 a0 p16
  have cl481 : col 37 ≠ 2 → col 23 ≠ 0 → col 16 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl461 hu a3
    let p1 := of_not_ne (fun hu => cl480 hu a0 a1 a2 a3)
    let p2 := fun hu => cl286 p1 hu
    let p3 := of_not_ne (fun hu => cl102 p0 p2 hu)
    let p4 := fun hu => cl326 hu p3
    let p5 := of_not_ne (fun hu => cl66 hu a2 p4)
    let p6 := fun hu => cl472 hu a3
    let p7 := of_not_ne (fun hu => cl458 p1 p6 a2 hu a0 p2)
    let p8 := fun hu => cl262 p7 hu
    let p9 := fun hu => cl454 p5 p8 hu
    let p10 := fun hu => cl283 p1 hu
    let p11 := of_not_ne (fun hu => cl94 a1 p10 hu)
    let p12 := fun hu => cl308 hu p11
    let p13 := of_not_ne (fun hu => cl62 p9 hu p12)
    let p14 := fun hu => cl268 p7 hu
    let p15 := of_not_ne (fun hu => cl150 hu p14 a0)
    let p16 := fun hu => cl372 hu p15
    let p17 := fun hu => cl39 hu p7
    let p18 := fun hu => cl291 hu p5
    let p19 := of_not_ne (fun hu => cl54 p18 p6 hu)
    let p20 := fun hu => cl296 p19 hu
    let p21 := fun hu => cl416 hu
    let p22 := fun hu => cl272 hu p3
    let p23 := of_not_ne (fun hu => cl42 hu p21 p22)
    let p24 := fun hu => cl207 hu p23
    cl451 p13 p16 p17 p20 p24 p4
  have cl482 : col 16 = 0 → col 19 ≠ 1 → col 15 ≠ 1 → col 12 ≠ 1 → col 26 ≠ 2 → col 23 ≠ 2 → col 9 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl454 a0 a1 hu
    let p1 := fun hu => cl291 hu a0
    let p2 := fun hu => cl472 hu a7
    let p3 := of_not_ne (fun hu => cl54 p1 p2 hu)
    let p4 := fun hu => cl296 p3 hu
    let p5 := of_not_ne (fun hu => cl436 p0 a3 p4 a4 a5 a6 hu)
    let p6 := fun hu => cl334 hu p5
    let p7 := fun hu => cl338 hu a7
    let p8 := of_not_ne (fun hu => cl74 hu p6 p7)
    let p9 := fun hu => cl327 hu p8
    let p10 := fun hu => cl460 hu a7
    let p11 := fun hu => cl389 hu a7
    let p12 := of_not_ne (fun hu => cl154 hu p10 p11)
    let p13 := fun hu => cl378 hu p12
    let p14 := fun hu => cl226 hu p5
    let p15 := fun hu => cl257 hu a7
    let p16 := fun hu => cl419 hu p14 p9 p15
    let p17 := of_not_ne (fun hu => cl122 p13 hu p16)
    let p18 := fun hu => cl331 hu p17
    let p19 := fun hu => cl195 hu p12
    let p20 := of_not_ne (fun hu => cl62 p0 a2 hu)
    let p21 := fun hu => cl278 hu p20
    let p22 := fun hu => cl401 hu
    let p23 := fun hu => cl320 p20 hu
    let p24 := of_not_ne (fun hu => cl126 hu p22 p23)
    let p25 := fun hu => cl240 hu p24
    let p26 := fun hu => cl429 hu p21 p2 p25
    let p27 := of_not_ne (fun hu => cl134 p26 hu p4)
    let p28 := fun hu => cl193 hu p27
    let p29 := of_not_ne (fun hu => cl10 p19 p28 hu)
    let p30 := fun hu => cl188 p29 hu
    cl70 p9 p18 p30
  have cl483 : col 19 ≠ 1 → col 23 ≠ 0 → col 16 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl472 hu a3
    let p1 := of_not_ne (fun hu => cl481 hu a1 a2 a3)
    let p2 := fun hu => cl365 hu p1
    let p3 := of_not_ne (fun hu => cl94 a1 hu p2)
    let p4 := fun hu => cl307 hu p3
    let p5 := fun hu => cl283 hu p3
    let p6 := fun hu => cl374 hu p1
    let p7 := fun hu => cl475 hu a2 a3
    let p8 := fun hu => cl482 hu a0 p4 p5 p6 p2 p7 a3
    let p9 := of_not_ne (fun hu => cl66 p8 a2 hu)
    let p10 := fun hu => cl293 hu p9
    let p11 := of_not_ne (fun hu => cl54 hu p0 p10)
    let p12 := fun hu => cl294 p11 hu
    let p13 := fun hu => cl460 hu a3
    let p14 := fun hu => cl389 hu a3
    let p15 := of_not_ne (fun hu => cl154 hu p13 p14)
    let p16 := fun hu => cl195 hu p15
    let p17 := fun hu => cl461 hu a3
    let p18 := fun hu => cl326 p9 hu
    let p19 := of_not_ne (fun hu => cl102 p17 hu p18)
    let p20 := fun hu => cl334 hu p19
    let p21 := fun hu => cl338 hu a3
    let p22 := of_not_ne (fun hu => cl74 hu p20 p21)
    let p23 := fun hu => cl327 hu p22
    let p24 := fun hu => cl378 hu p15
    let p25 := fun hu => cl226 hu p19
    let p26 := fun hu => cl257 hu a3
    let p27 := fun hu => cl419 hu p25 p23 p26
    let p28 := of_not_ne (fun hu => cl122 p24 hu p27)
    let p29 := fun hu => cl331 hu p28
    let p30 := of_not_ne (fun hu => cl70 p23 p29 hu)
    let p31 := fun hu => cl188 hu p30
    let p32 := of_not_ne (fun hu => cl10 p16 hu p31)
    let p33 := fun hu => cl193 p32 hu
    let p34 := of_not_ne (fun hu => cl134 p12 p33 hu)
    let p35 := fun hu => cl455 p34 p0 hu
    let p36 := of_not_ne (fun hu => cl62 p35 p4 hu)
    let p37 := fun hu => cl317 p36 hu
    let p38 := fun hu => cl212 hu p9
    cl425 p37 a0 p35 p38 p8
  have cl484 : col 23 ≠ 0 → col 16 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl483 hu a0 a1 a2)
    let p1 := fun hu => cl340 p0 hu
    let p2 := of_not_ne (fun hu => cl481 hu a0 a1 a2)
    let p3 := fun hu => cl374 hu p2
    let p4 := of_not_ne (fun hu => cl106 hu p1 p3)
    let p5 := fun hu => cl309 hu p4
    let p6 := fun hu => cl365 hu p2
    let p7 := of_not_ne (fun hu => cl94 a0 hu p6)
    let p8 := fun hu => cl283 hu p7
    let p9 := fun hu => cl262 hu p0
    let p10 := fun hu => cl475 hu a1 a2
    let p11 := of_not_ne (fun hu => cl38 hu p9 p10)
    let p12 := fun hu => cl258 p11 hu
    let p13 := fun hu => cl472 hu a2
    let p14 := of_not_ne (fun hu => cl54 p12 p13 hu)
    let p15 := fun hu => cl296 p14 hu
    let p16 := of_not_ne (fun hu => cl436 p5 p8 p15 p3 p6 p10 hu)
    let p17 := fun hu => cl334 hu p16
    let p18 := fun hu => cl338 hu a2
    let p19 := of_not_ne (fun hu => cl74 hu p17 p18)
    let p20 := fun hu => cl327 hu p19
    let p21 := fun hu => cl460 hu a2
    let p22 := fun hu => cl389 hu a2
    let p23 := of_not_ne (fun hu => cl154 hu p21 p22)
    let p24 := fun hu => cl378 hu p23
    let p25 := fun hu => cl226 hu p16
    let p26 := fun hu => cl257 hu a2
    let p27 := fun hu => cl419 hu p25 p20 p26
    let p28 := of_not_ne (fun hu => cl122 p24 hu p27)
    let p29 := fun hu => cl331 hu p28
    let p30 := fun hu => cl195 hu p23
    let p31 := fun hu => cl307 hu p7
    let p32 := of_not_ne (fun hu => cl62 p5 p31 hu)
    let p33 := fun hu => cl278 hu p32
    let p34 := fun hu => cl401 hu
    let p35 := fun hu => cl320 p32 hu
    let p36 := of_not_ne (fun hu => cl126 hu p34 p35)
    let p37 := fun hu => cl240 hu p36
    let p38 := fun hu => cl429 hu p33 p13 p37
    let p39 := of_not_ne (fun hu => cl134 p38 hu p15)
    let p40 := fun hu => cl193 hu p39
    let p41 := of_not_ne (fun hu => cl10 p30 p40 hu)
    let p42 := fun hu => cl188 p41 hu
    cl70 p20 p29 p42
  have cl485 : col 33 = 0 → col 7 ≠ 2 → col 15 ≠ 0 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl249 hu a0
    let p1 := of_not_ne (fun hu => cl30 p0 hu a1)
    let p2 := fun hu => cl247 p1 hu
    let p3 := of_not_ne (fun hu => cl62 a2 p2 hu)
    let p4 := fun hu => cl278 hu p3
    let p5 := of_not_ne (fun hu => cl429 a0 p4 a3 hu)
    let p6 := fun hu => cl401 hu
    let p7 := fun hu => cl320 p3 hu
    let p8 := of_not_ne (fun hu => cl126 hu p6 p7)
    cl240 p5 p8
  have cl486 : col 12 ≠ 1 → col 16 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl460 hu a2
    let p1 := fun hu => cl389 hu a2
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl195 hu p2
    let p4 := fun hu => cl461 hu a2
    let p5 := of_not_ne (fun hu => cl484 hu a1 a2)
    let p6 := fun hu => cl282 hu p5
    let p7 := of_not_ne (fun hu => cl50 p6 a0 hu)
    let p8 := fun hu => cl287 p7 hu
    let p9 := of_not_ne (fun hu => cl102 p4 hu p8)
    let p10 := fun hu => cl334 hu p9
    let p11 := fun hu => cl338 hu a2
    let p12 := of_not_ne (fun hu => cl74 hu p10 p11)
    let p13 := fun hu => cl327 hu p12
    let p14 := fun hu => cl378 hu p2
    let p15 := fun hu => cl226 hu p9
    let p16 := fun hu => cl257 hu a2
    let p17 := fun hu => cl419 hu p15 p13 p16
    let p18 := of_not_ne (fun hu => cl122 p14 hu p17)
    let p19 := fun hu => cl331 hu p18
    let p20 := of_not_ne (fun hu => cl70 p13 p19 hu)
    let p21 := fun hu => cl188 hu p20
    let p22 := of_not_ne (fun hu => cl10 p3 hu p21)
    let p23 := fun hu => cl193 p22 hu
    let p24 := fun hu => cl245 hu p7
    let p25 := fun hu => cl306 hu p5
    let p26 := fun hu => cl472 hu a2
    let p27 := fun hu => cl485 hu p24 p25 p26
    let p28 := of_not_ne (fun hu => cl134 p27 p23 hu)
    let p29 := fun hu => cl296 hu p28
    let p30 := fun hu => cl469 hu a0 p23 a1 p29
    let p31 := fun hu => cl475 hu a1 a2
    let p32 := of_not_ne (fun hu => cl38 p30 hu p31)
    let p33 := fun hu => cl262 p32 hu
    let p34 := of_not_ne (fun hu => cl473 p5 a0 hu p30)
    let p35 := fun hu => cl374 hu p34
    let p36 := fun hu => cl427 hu p33 p25 p35
    let p37 := of_not_ne (fun hu => cl54 hu p26 p29)
    let p38 := fun hu => cl291 p37 hu
    let p39 := of_not_ne (fun hu => cl66 p38 a1 hu)
    let p40 := fun hu => cl212 hu p39
    cl425 p36 p33 p25 p40 p38
  have cl487 : col 16 ≠ 1 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl484 hu a0 a1)
    let p1 := fun hu => cl363 p0 hu
    let p2 := fun hu => cl461 hu a1
    let p3 := of_not_ne (fun hu => cl486 hu a0 a1)
    let p4 := fun hu => cl286 p3 hu
    let p5 := of_not_ne (fun hu => cl102 p2 p4 hu)
    let p6 := fun hu => cl326 hu p5
    let p7 := of_not_ne (fun hu => cl66 hu a0 p6)
    let p8 := fun hu => cl291 hu p7
    let p9 := fun hu => cl472 hu a1
    let p10 := of_not_ne (fun hu => cl54 p8 p9 hu)
    let p11 := fun hu => cl296 p10 hu
    let p12 := fun hu => cl416 hu
    let p13 := fun hu => cl272 hu p5
    let p14 := of_not_ne (fun hu => cl42 hu p12 p13)
    let p15 := fun hu => cl273 p14 hu
    let p16 := fun hu => cl207 hu p14
    let p17 := fun hu => cl53 p3 hu
    let p18 := fun hu => cl306 hu p0
    let p19 := fun hu => cl449 hu p11 p15 p16 p6 p17 p18
    let p20 := fun hu => cl289 p3 hu
    let p21 := of_not_ne (fun hu => cl146 p15 p20 hu)
    let p22 := fun hu => cl386 p21 hu
    cl150 p1 p19 p22
  have cl488 : col 23 = 0 → col 37 ≠ 1 → col 25 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl416 hu
    let p1 := fun hu => cl272 hu a2
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl273 p2 hu
    let p4 := fun hu => cl282 hu a0
    let p5 := fun hu => cl287 hu a2
    let p6 := of_not_ne (fun hu => cl50 p4 hu p5)
    let p7 := fun hu => cl289 p6 hu
    let p8 := fun hu => cl363 a0 hu
    let p9 := of_not_ne (fun hu => cl150 p8 a1 hu)
    let p10 := fun hu => cl386 hu p9
    cl146 p3 p7 p10
  have cl489 : col 23 = 2 → col 33 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl416 hu
    let p2 := fun hu => cl461 hu a2
    let p3 := of_not_ne (fun hu => cl487 hu a2)
    let p4 := fun hu => cl325 p3 hu
    let p5 := of_not_ne (fun hu => cl102 p2 p4 hu)
    let p6 := fun hu => cl272 hu p5
    let p7 := of_not_ne (fun hu => cl42 hu p1 p6)
    let p8 := fun hu => cl207 hu p7
    let p9 := fun hu => cl211 hu p3
    let p10 := of_not_ne (fun hu => cl18 p8 p9 hu)
    let p11 := fun hu => cl215 p10 hu
    let p12 := of_not_ne (fun hu => cl114 hu p0 p11)
    let p13 := fun hu => cl312 hu p12
    let p14 := fun hu => cl308 hu a0
    let p15 := of_not_ne (fun hu => cl62 p13 hu p14)
    let p16 := fun hu => cl273 p7 hu
    let p17 := fun hu => cl69 p3 hu
    let p18 := fun hu => cl284 hu a0
    let p19 := fun hu => cl449 hu a1 p16 p8 p17 p18 p13
    let p20 := fun hu => cl365 a0 hu
    let p21 := of_not_ne (fun hu => cl150 hu p19 p20)
    let p22 := fun hu => cl372 hu p21
    let p23 := fun hu => cl267 hu p21
    cl451 p15 p22 p23 a1 p8 p17
  have cl490 : col 33 ≠ 2 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl416 hu
    let p1 := fun hu => cl461 hu a1
    let p2 := of_not_ne (fun hu => cl487 hu a1)
    let p3 := fun hu => cl325 p2 hu
    let p4 := of_not_ne (fun hu => cl102 p1 p3 hu)
    let p5 := fun hu => cl272 hu p4
    let p6 := of_not_ne (fun hu => cl42 hu p0 p5)
    let p7 := fun hu => cl273 p6 hu
    let p8 := fun hu => cl207 hu p6
    let p9 := fun hu => cl69 p2 hu
    let p10 := fun hu => cl287 hu p4
    let p11 := fun hu => cl418 hu
    let p12 := fun hu => cl211 hu p2
    let p13 := of_not_ne (fun hu => cl18 p8 p12 hu)
    let p14 := fun hu => cl215 p13 hu
    let p15 := of_not_ne (fun hu => cl114 hu p11 p14)
    let p16 := fun hu => cl312 hu p15
    let p17 := fun hu => cl449 hu a0 p7 p8 p9 p10 p16
    let p18 := fun hu => cl488 hu p17 p4
    let p19 := fun hu => cl489 hu a0 a1
    let p20 := of_not_ne (fun hu => cl94 p18 hu p19)
    let p21 := fun hu => cl283 hu p20
    let p22 := of_not_ne (fun hu => cl50 hu p21 p10)
    let p23 := fun hu => cl472 hu a1
    let p24 := of_not_ne (fun hu => cl433 p22 p23 p16 hu a0 p19)
    let p25 := fun hu => cl401 hu
    let p26 := fun hu => cl307 hu p20
    let p27 := of_not_ne (fun hu => cl62 p16 p26 hu)
    let p28 := fun hu => cl320 p27 hu
    let p29 := of_not_ne (fun hu => cl126 hu p25 p28)
    cl240 p24 p29
  have cl491 : col 39 = 2 → False := fun a0 =>
    let p0 := fun hu => cl460 hu a0
    let p1 := fun hu => cl389 hu a0
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl195 hu p2
    let p4 := of_not_ne (fun hu => cl490 hu a0)
    let p5 := fun hu => cl194 hu p4
    let p6 := of_not_ne (fun hu => cl10 p3 hu p5)
    let p7 := fun hu => cl190 p6 hu
    let p8 := fun hu => cl362 hu a0
    let p9 := of_not_ne (fun hu => cl90 hu p7 p8)
    let p10 := fun hu => cl222 hu p9
    let p11 := fun hu => cl461 hu a0
    let p12 := of_not_ne (fun hu => cl487 hu a0)
    let p13 := fun hu => cl325 p12 hu
    let p14 := of_not_ne (fun hu => cl102 p11 p13 hu)
    let p15 := fun hu => cl227 hu p14
    let p16 := of_not_ne (fun hu => cl22 p10 hu p15)
    let p17 := fun hu => cl229 p16 hu
    let p18 := fun hu => cl257 hu a0
    let p19 := fun hu => cl440 hu p10 p17 p18
    let p20 := fun hu => cl187 p6 hu
    let p21 := of_not_ne (fun hu => cl70 p19 p20 hu)
    let p22 := fun hu => cl378 hu p2
    let p23 := of_not_ne (fun hu => cl122 p22 p17 hu)
    cl332 p21 p23
  have cl492 : col 17 = 1 → col 8 ≠ 2 → col 25 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl328 a0 hu
    let p1 := fun hu => cl335 hu a2
    let p2 := of_not_ne (fun hu => cl74 hu p0 p1)
    let p3 := fun hu => cl201 hu p2
    let p4 := fun hu => cl253 hu a0
    let p5 := of_not_ne (fun hu => cl34 hu p4 a1)
    let p6 := fun hu => cl219 hu p5
    let p7 := fun hu => cl227 hu a2
    let p8 := of_not_ne (fun hu => cl22 p6 hu p7)
    let p9 := fun hu => cl199 hu p8
    let p10 := of_not_ne (fun hu => cl14 p3 p9 hu)
    let p11 := fun hu => cl187 hu a0
    let p12 := of_not_ne (fun hu => cl10 hu p11 a3)
    let p13 := fun hu => cl195 p12 hu
    let p14 := fun hu => cl255 p5 hu
    let p15 := fun hu => cl491 hu
    let p16 := of_not_ne (fun hu => cl158 p14 hu p15)
    let p17 := fun hu => cl388 hu p16
    let p18 := of_not_ne (fun hu => cl154 p13 p17 hu)
    cl206 p10 p18
  have cl493 : col 8 ≠ 2 → col 17 ≠ 0 → col 30 ≠ 1 → col 25 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl492 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl70 a1 p0 hu)
    let p2 := fun hu => cl332 p1 hu
    let p3 := of_not_ne (fun hu => cl122 hu a2 p2)
    let p4 := fun hu => cl228 hu p3
    let p5 := fun hu => cl227 hu a3
    let p6 := of_not_ne (fun hu => cl22 p4 hu p5)
    let p7 := fun hu => cl220 p6 hu
    let p8 := of_not_ne (fun hu => cl34 hu p7 a0)
    let p9 := fun hu => cl255 p8 hu
    let p10 := fun hu => cl491 hu
    let p11 := of_not_ne (fun hu => cl158 p9 hu p10)
    let p12 := fun hu => cl337 hu p11
    let p13 := fun hu => cl335 hu a3
    let p14 := of_not_ne (fun hu => cl74 hu p12 p13)
    let p15 := fun hu => cl201 hu p14
    let p16 := fun hu => cl199 hu p6
    let p17 := fun hu => cl378 p3 hu
    let p18 := fun hu => cl388 hu p11
    let p19 := of_not_ne (fun hu => cl154 p17 p18 hu)
    let p20 := fun hu => cl206 hu p19
    cl14 p15 p16 p20
  have cl494 : col 17 = 1 → col 30 ≠ 1 → col 25 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl187 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a3)
    let p2 := fun hu => cl195 p1 hu
    let p3 := fun hu => cl328 a0 hu
    let p4 := fun hu => cl335 hu a2
    let p5 := of_not_ne (fun hu => cl74 hu p3 p4)
    let p6 := fun hu => cl336 p5 hu
    let p7 := fun hu => cl491 hu
    let p8 := of_not_ne (fun hu => cl158 p6 hu p7)
    let p9 := fun hu => cl388 hu p8
    let p10 := of_not_ne (fun hu => cl154 p2 p9 hu)
    let p11 := fun hu => cl380 hu p10
    let p12 := of_not_ne (fun hu => cl122 hu a1 p11)
    let p13 := fun hu => cl228 hu p12
    let p14 := fun hu => cl201 hu p5
    let p15 := fun hu => cl206 hu p10
    let p16 := of_not_ne (fun hu => cl14 p14 hu p15)
    let p17 := fun hu => cl199 p16 hu
    let p18 := fun hu => cl227 hu a2
    cl22 p13 p17 p18
  have cl495 : col 17 ≠ 0 → col 30 ≠ 1 → col 25 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl493 hu a0 a1 a2 a3)
    let p1 := fun hu => cl494 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => cl70 a0 p1 hu)
    cl254 p0 p2
  have cl496 : col 30 ≠ 1 → col 25 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl495 hu a0 a1 a2)
    let p1 := fun hu => cl186 hu p0
    let p2 := of_not_ne (fun hu => cl10 p1 hu a2)
    let p3 := fun hu => cl196 p2 hu
    let p4 := fun hu => cl330 p0 hu
    let p5 := of_not_ne (fun hu => cl122 p4 a0 hu)
    let p6 := fun hu => cl380 p5 hu
    let p7 := of_not_ne (fun hu => cl154 hu p3 p6)
    let p8 := fun hu => cl327 p0 hu
    let p9 := fun hu => cl335 hu a1
    let p10 := of_not_ne (fun hu => cl74 p8 hu p9)
    let p11 := fun hu => cl337 p10 hu
    let p12 := fun hu => cl491 hu
    let p13 := of_not_ne (fun hu => cl158 hu p11 p12)
    cl387 p7 p13
  have cl497 : col 18 = 1 → col 3 ≠ 0 → col 38 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl337 a0 hu
    let p1 := fun hu => cl491 hu
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl387 hu p2
    let p4 := fun hu => cl202 hu a0
    let p5 := of_not_ne (fun hu => cl14 a1 p4 hu)
    let p6 := fun hu => cl206 p5 hu
    cl154 p3 a2 p6
  have cl498 : col 25 = 2 → col 2 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl496 hu a0 a1)
    let p1 := fun hu => cl229 hu p0
    let p2 := fun hu => cl227 hu a0
    let p3 := of_not_ne (fun hu => cl22 hu p1 p2)
    let p4 := fun hu => cl219 p3 hu
    let p5 := fun hu => cl198 hu p3
    let p6 := fun hu => cl379 p0 hu
    let p7 := fun hu => cl497 hu p5 p6
    let p8 := fun hu => cl335 hu a0
    let p9 := of_not_ne (fun hu => cl74 hu p7 p8)
    let p10 := fun hu => cl336 p9 hu
    let p11 := fun hu => cl491 hu
    let p12 := of_not_ne (fun hu => cl158 p10 hu p11)
    let p13 := fun hu => cl256 hu p12
    let p14 := fun hu => cl327 hu p9
    let p15 := fun hu => cl331 hu p0
    let p16 := of_not_ne (fun hu => cl70 p14 p15 hu)
    let p17 := fun hu => cl254 hu p16
    cl34 p4 p13 p17
  have cl499 : col 25 = 1 → col 16 ≠ 2 → col 23 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl286 hu a0
    let p1 := fun hu => cl471 a2 p0 hu
    let p2 := of_not_ne (fun hu => cl54 hu p1 a3)
    let p3 := fun hu => cl325 hu a0
    let p4 := of_not_ne (fun hu => cl66 hu p3 a1)
    cl291 p2 p4
  have cl500 : col 16 ≠ 2 → col 23 ≠ 0 → col 33 = 2 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl296 hu a2
    let p1 := fun hu => cl499 hu a0 a1 p0
    let p2 := fun hu => cl194 hu a2
    let p3 := fun hu => cl498 hu p2
    let p4 := of_not_ne (fun hu => cl102 hu p1 p3)
    let p5 := fun hu => cl324 hu p4
    let p6 := of_not_ne (fun hu => cl66 p5 hu a0)
    let p7 := fun hu => cl322 p6 hu
    let p8 := fun hu => cl270 hu p4
    let p9 := fun hu => cl416 hu
    let p10 := of_not_ne (fun hu => cl42 p8 p9 hu)
    let p11 := fun hu => cl209 hu p10
    let p12 := of_not_ne (fun hu => cl425 hu p7 a3 p11 p5)
    let p13 := of_not_ne (fun hu => cl427 p12 p7 a3 hu)
    let p14 := fun hu => cl444 hu p4 a3
    let p15 := fun hu => cl292 hu p6
    let p16 := fun hu => cl441 hu p15 p4 a3
    let p17 := fun hu => cl275 p10 hu
    let p18 := fun hu => cl443 hu p16 p17
    let p19 := of_not_ne (fun hu => cl150 p14 p18 hu)
    cl374 p13 p19
  have cl501 : col 9 ≠ 0 → col 25 = 0 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl444 hu a1 a2
    let p1 := fun hu => cl270 hu a1
    let p2 := fun hu => cl416 hu
    let p3 := of_not_ne (fun hu => cl42 p1 p2 hu)
    let p4 := fun hu => cl275 p3 hu
    let p5 := fun hu => cl443 hu a0 p4
    let p6 := of_not_ne (fun hu => cl150 p0 p5 hu)
    let p7 := fun hu => cl269 hu p6
    let p8 := of_not_ne (fun hu => cl38 a0 hu p7)
    let p9 := fun hu => cl374 hu p6
    let p10 := of_not_ne (fun hu => cl435 hu a1 a2 p9)
    cl262 p8 p10
  have cl502 : col 9 = 0 → col 23 ≠ 0 → col 33 = 2 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl296 hu a2
    let p1 := of_not_ne (fun hu => cl424 a0 hu p0)
    let p2 := fun hu => cl231 p1 hu
    let p3 := fun hu => cl281 hu a2
    let p4 := of_not_ne (fun hu => cl46 p2 hu p3)
    let p5 := fun hu => cl277 p4 hu
    let p6 := fun hu => cl240 p1 hu
    let p7 := fun hu => cl401 hu
    let p8 := of_not_ne (fun hu => cl126 p6 p7 hu)
    let p9 := fun hu => cl320 hu p8
    cl62 a3 p5 p9
  have cl503 : col 15 = 2 → col 9 ≠ 0 → col 4 ≠ 2 → col 16 ≠ 1 → col 16 ≠ 0 → col 23 ≠ 0 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl317 a0 hu
    let p1 := of_not_ne (fun hu => cl425 p0 hu a6 a2 a4)
    let p2 := fun hu => cl262 hu p1
    let p3 := of_not_ne (fun hu => cl474 a0 a5 a6 a2 a4 hu)
    let p4 := fun hu => cl269 hu p3
    cl38 a1 p2 p4
  have cl504 : col 23 ≠ 0 → col 33 = 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl502 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl500 hu a0 a1 a2)
    let p2 := fun hu => cl212 hu p1
    let p3 := fun hu => cl69 hu p1
    let p4 := fun hu => cl68 hu p1
    let p5 := fun hu => cl503 hu p0 p2 p3 p4 a0 a2
    let p6 := of_not_ne (fun hu => cl62 a2 hu p5)
    let p7 := fun hu => cl247 hu p6
    let p8 := fun hu => cl251 hu a1
    let p9 := of_not_ne (fun hu => cl30 hu p7 p8)
    let p10 := fun hu => cl243 p9 hu
    let p11 := fun hu => cl501 p0 hu a2
    let p12 := fun hu => cl194 hu a1
    let p13 := fun hu => cl498 hu p12
    let p14 := of_not_ne (fun hu => cl102 p11 hu p13)
    let p15 := fun hu => cl286 hu p14
    let p16 := fun hu => cl307 p6 hu
    let p17 := of_not_ne (fun hu => cl94 a0 p16 hu)
    let p18 := fun hu => cl284 hu p17
    cl50 p10 p15 p18
  have cl505 : col 9 ≠ 0 → col 33 = 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl504 hu a1 a2)
    let p1 := fun hu => cl501 a0 hu a2
    let p2 := fun hu => cl194 hu a1
    let p3 := fun hu => cl498 hu p2
    let p4 := of_not_ne (fun hu => cl102 p1 hu p3)
    let p5 := fun hu => cl286 hu p4
    let p6 := of_not_ne (fun hu => cl473 p0 p5 hu a0)
    let p7 := fun hu => cl269 hu p6
    let p8 := of_not_ne (fun hu => cl38 a0 hu p7)
    let p9 := fun hu => cl262 p8 hu
    let p10 := fun hu => cl374 hu p6
    let p11 := fun hu => cl427 hu p9 a2 p10
    let p12 := fun hu => cl259 p8 hu
    let p13 := fun hu => cl296 hu a1
    let p14 := of_not_ne (fun hu => cl54 hu p12 p13)
    let p15 := fun hu => cl291 p14 hu
    let p16 := of_not_ne (fun hu => cl425 p11 p9 a2 hu p15)
    let p17 := fun hu => cl325 hu p4
    let p18 := of_not_ne (fun hu => cl66 p15 p17 hu)
    cl212 p16 p18
  have cl506 : col 33 = 2 → col 15 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl505 hu a0 a1)
    let p1 := fun hu => cl296 hu a0
    let p2 := of_not_ne (fun hu => cl424 p0 hu p1)
    let p3 := fun hu => cl231 p2 hu
    let p4 := fun hu => cl281 hu a0
    let p5 := of_not_ne (fun hu => cl46 p3 hu p4)
    let p6 := fun hu => cl277 p5 hu
    let p7 := fun hu => cl240 p2 hu
    let p8 := fun hu => cl401 hu
    let p9 := of_not_ne (fun hu => cl126 p7 p8 hu)
    let p10 := fun hu => cl320 hu p9
    cl62 a1 p6 p10
  have cl507 : col 18 = 1 → col 22 ≠ 2 → col 38 ≠ 1 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl337 a0 hu
    let p1 := fun hu => cl491 hu
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl360 hu p2
    let p4 := of_not_ne (fun hu => cl90 p3 hu a1)
    let p5 := fun hu => cl190 hu p4
    let p6 := of_not_ne (fun hu => cl497 a0 hu a2)
    let p7 := fun hu => cl204 p6 hu
    let p8 := of_not_ne (fun hu => cl154 p7 a2 hu)
    let p9 := fun hu => cl197 hu p8
    cl10 a3 p5 p9
  have cl508 : col 30 = 1 → col 18 ≠ 0 → col 5 ≠ 0 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl331 hu a0
    let p1 := fun hu => cl229 hu a0
    let p2 := of_not_ne (fun hu => cl22 a2 p1 hu)
    let p3 := fun hu => cl224 p2 hu
    let p4 := fun hu => cl379 a0 hu
    let p5 := fun hu => cl507 hu p3 p4 a3
    let p6 := of_not_ne (fun hu => cl74 a1 p5 hu)
    let p7 := fun hu => cl329 hu p6
    let p8 := of_not_ne (fun hu => cl70 hu p0 p7)
    let p9 := fun hu => cl252 hu p8
    let p10 := fun hu => cl221 p2 hu
    let p11 := of_not_ne (fun hu => cl34 p9 hu p10)
    let p12 := fun hu => cl256 p11 hu
    let p13 := fun hu => cl491 hu
    let p14 := of_not_ne (fun hu => cl158 hu p12 p13)
    let p15 := fun hu => cl360 hu p14
    let p16 := of_not_ne (fun hu => cl90 p15 hu p3)
    let p17 := fun hu => cl190 hu p16
    let p18 := fun hu => cl387 hu p14
    let p19 := of_not_ne (fun hu => cl154 p18 p4 hu)
    let p20 := fun hu => cl197 hu p19
    cl10 a3 p17 p20
  have cl509 : col 38 = 2 → col 17 ≠ 2 → col 30 ≠ 1 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl380 hu a0
    let p1 := of_not_ne (fun hu => cl122 hu a2 p0)
    let p2 := fun hu => cl330 hu p1
    let p3 := fun hu => cl197 hu a0
    let p4 := of_not_ne (fun hu => cl10 a3 hu p3)
    let p5 := fun hu => cl187 p4 hu
    cl70 p2 p5 a1
  have cl510 : col 38 = 0 → col 3 ≠ 2 → col 30 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl204 hu a0
    let p1 := of_not_ne (fun hu => cl14 p0 hu a1)
    let p2 := fun hu => cl199 p1 hu
    let p3 := fun hu => cl378 hu a0
    let p4 := of_not_ne (fun hu => cl122 p3 a2 hu)
    let p5 := fun hu => cl230 hu p4
    cl22 a3 p2 p5
  have cl511 : col 18 = 2 → col 30 ≠ 1 → col 5 ≠ 0 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl203 hu a0
    let p1 := fun hu => cl510 hu p0 a1 a2
    let p2 := fun hu => cl329 hu a0
    let p3 := fun hu => cl509 hu p2 a1 a3
    let p4 := of_not_ne (fun hu => cl154 p1 hu p3)
    let p5 := fun hu => cl388 p4 hu
    let p6 := fun hu => cl338 a0 hu
    let p7 := of_not_ne (fun hu => cl158 hu p5 p6)
    let p8 := fun hu => cl255 hu p7
    let p9 := fun hu => cl360 hu p7
    let p10 := fun hu => cl196 hu p4
    let p11 := of_not_ne (fun hu => cl10 a3 p10 hu)
    let p12 := fun hu => cl191 p11 hu
    let p13 := of_not_ne (fun hu => cl90 p9 hu p12)
    let p14 := fun hu => cl223 hu p13
    let p15 := of_not_ne (fun hu => cl22 a2 p14 hu)
    let p16 := fun hu => cl221 p15 hu
    let p17 := of_not_ne (fun hu => cl34 p8 hu p16)
    let p18 := fun hu => cl440 hu a2 a1 p16
    let p19 := of_not_ne (fun hu => cl70 p18 hu p2)
    cl253 p17 p19
  have cl512 : col 2 = 2 → col 22 ≠ 0 → col 17 ≠ 1 → col 30 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl191 a0 hu
    let p1 := of_not_ne (fun hu => cl90 a1 hu p0)
    let p2 := fun hu => cl223 hu p1
    let p3 := of_not_ne (fun hu => cl22 a4 p2 hu)
    let p4 := fun hu => cl188 a0 hu
    let p5 := of_not_ne (fun hu => cl70 hu a2 p4)
    let p6 := of_not_ne (fun hu => cl440 p5 a4 a3 hu)
    cl221 p3 p6
  have cl513 : col 18 ≠ 0 → col 2 ≠ 0 → col 5 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl508 hu a0 a2 a1
    let p1 := fun hu => cl511 hu p0 a2 a1
    let p2 := of_not_ne (fun hu => cl74 a0 hu p1)
    let p3 := fun hu => cl337 p2 hu
    let p4 := fun hu => cl491 hu
    let p5 := of_not_ne (fun hu => cl158 hu p3 p4)
    let p6 := fun hu => cl255 hu p5
    let p7 := fun hu => cl360 hu p5
    let p8 := fun hu => cl328 hu p2
    let p9 := fun hu => cl512 hu p7 p8 p0 a2
    let p10 := of_not_ne (fun hu => cl10 a1 hu p9)
    let p11 := fun hu => cl196 p10 hu
    let p12 := of_not_ne (fun hu => cl507 p2 hu p11 a1)
    let p13 := fun hu => cl224 hu p12
    let p14 := of_not_ne (fun hu => cl22 a2 hu p13)
    let p15 := fun hu => cl220 p14 hu
    let p16 := fun hu => cl387 hu p5
    let p17 := of_not_ne (fun hu => cl154 p16 p11 hu)
    let p18 := of_not_ne (fun hu => cl509 p17 hu p0 a1)
    let p19 := fun hu => cl254 hu p18
    cl34 p6 p15 p19
  have cl514 : col 13 ≠ 2 → col 9 = 0 → col 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl258 a1 hu
    let p1 := of_not_ne (fun hu => cl54 p0 hu a0)
    let p2 := fun hu => cl295 p1 hu
    let p3 := fun hu => cl292 p1 hu
    let p4 := of_not_ne (fun hu => cl469 a1 hu p2 p3 a0)
    let p5 := fun hu => cl286 p4 hu
    let p6 := fun hu => cl289 p4 hu
    let p7 := fun hu => cl264 a1 hu
    let p8 := fun hu => cl417 hu
    let p9 := of_not_ne (fun hu => cl110 p7 p8 hu)
    let p10 := fun hu => cl377 p9 hu
    let p11 := of_not_ne (fun hu => cl146 hu p6 p10)
    let p12 := fun hu => cl273 hu p11
    let p13 := fun hu => cl416 hu
    let p14 := of_not_ne (fun hu => cl42 p12 p13 hu)
    let p15 := fun hu => cl272 p14 hu
    let p16 := of_not_ne (fun hu => cl102 hu p5 p15)
    let p17 := fun hu => cl333 hu p16
    let p18 := of_not_ne (fun hu => cl134 hu p2 a2)
    let p19 := fun hu => cl192 hu p18
    let p20 := fun hu => cl225 hu p16
    cl513 p17 p19 p20
  have cl515 : col 12 = 1 → col 25 ≠ 0 → col 36 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl289 a0 hu
    let p1 := of_not_ne (fun hu => cl146 hu p0 a2)
    let p2 := fun hu => cl273 hu p1
    let p3 := fun hu => cl416 hu
    let p4 := fun hu => cl286 a0 hu
    let p5 := of_not_ne (fun hu => cl102 a1 p4 hu)
    let p6 := fun hu => cl272 hu p5
    cl42 p2 p3 p6
  have cl516 : col 7 = 2 → col 9 = 0 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl267 a1 hu
    let p1 := fun hu => cl251 a0 hu
    let p2 := of_not_ne (fun hu => cl514 hu a1 p1)
    let p3 := fun hu => cl57 hu p2
    let p4 := fun hu => cl441 a1 p3 hu a2
    let p5 := fun hu => cl264 a1 hu
    let p6 := fun hu => cl417 hu
    let p7 := of_not_ne (fun hu => cl110 p5 p6 hu)
    let p8 := fun hu => cl377 p7 hu
    let p9 := fun hu => cl515 hu p4 p8
    let p10 := fun hu => cl245 a0 hu
    let p11 := of_not_ne (fun hu => cl50 hu p9 p10)
    let p12 := fun hu => cl288 p11 hu
    let p13 := of_not_ne (fun hu => cl146 p12 hu p8)
    let p14 := fun hu => cl385 p13 hu
    let p15 := fun hu => cl282 p11 hu
    let p16 := fun hu => cl248 a0 hu
    let p17 := of_not_ne (fun hu => cl62 a2 hu p16)
    let p18 := fun hu => cl307 p17 hu
    let p19 := of_not_ne (fun hu => cl94 p15 p18 hu)
    let p20 := fun hu => cl365 p19 hu
    cl150 p0 p14 p20
  have cl517 : col 2 ≠ 0 → col 3 ≠ 2 → col 18 ≠ 0 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl513 a2 a0 hu)
    let p1 := fun hu => cl198 hu p0
    let p2 := of_not_ne (fun hu => cl14 p1 hu a1)
    let p3 := fun hu => cl205 p2 hu
    let p4 := of_not_ne (fun hu => cl10 a0 a3 hu)
    let p5 := fun hu => cl197 p4 hu
    let p6 := of_not_ne (fun hu => cl154 hu p3 p5)
    let p7 := fun hu => cl222 p0 hu
    let p8 := fun hu => cl191 p4 hu
    let p9 := of_not_ne (fun hu => cl90 p7 hu p8)
    let p10 := fun hu => cl361 p9 hu
    let p11 := fun hu => cl194 p4 hu
    let p12 := fun hu => cl490 p11 hu
    let p13 := of_not_ne (fun hu => cl158 hu p10 p12)
    cl387 p6 p13
  have cl518 : col 5 = 0 → col 30 ≠ 1 → col 38 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl198 hu a0
    let p1 := of_not_ne (fun hu => cl14 p0 hu a3)
    let p2 := fun hu => cl205 p1 hu
    let p3 := fun hu => cl228 a0 hu
    let p4 := of_not_ne (fun hu => cl122 p3 a1 hu)
    let p5 := fun hu => cl380 p4 hu
    cl154 a2 p2 p5
  have cl519 : col 18 ≠ 0 → col 5 ≠ 1 → col 18 ≠ 1 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl74 a0 a2 hu)
    let p1 := fun hu => cl203 hu p0
    let p2 := of_not_ne (fun hu => cl517 hu p1 a0 a3)
    let p3 := fun hu => cl186 p2 hu
    let p4 := fun hu => cl329 hu p0
    let p5 := of_not_ne (fun hu => cl70 p3 hu p4)
    let p6 := fun hu => cl253 hu p5
    let p7 := fun hu => cl331 p5 hu
    let p8 := fun hu => cl195 p2 hu
    let p9 := fun hu => cl518 hu p7 p8 p1
    let p10 := of_not_ne (fun hu => cl22 p9 a1 hu)
    let p11 := fun hu => cl221 p10 hu
    let p12 := of_not_ne (fun hu => cl34 hu p6 p11)
    let p13 := fun hu => cl255 p12 hu
    let p14 := fun hu => cl189 p2 hu
    let p15 := fun hu => cl224 p10 hu
    let p16 := of_not_ne (fun hu => cl90 p14 hu p15)
    let p17 := fun hu => cl361 p16 hu
    let p18 := fun hu => cl338 p0 hu
    cl158 p13 p17 p18
  have cl520 : col 2 = 0 → col 38 ≠ 1 → col 22 ≠ 1 → col 8 ≠ 1 → col 17 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl189 a0 hu
    let p1 := of_not_ne (fun hu => cl90 p0 a2 hu)
    let p2 := fun hu => cl224 hu p1
    let p3 := of_not_ne (fun hu => cl22 hu a5 p2)
    let p4 := fun hu => cl195 a0 hu
    let p5 := of_not_ne (fun hu => cl154 p4 a1 hu)
    let p6 := fun hu => cl206 hu p5
    let p7 := of_not_ne (fun hu => cl518 p3 hu p4 p6)
    let p8 := fun hu => cl331 hu p7
    let p9 := fun hu => cl219 p3 hu
    let p10 := of_not_ne (fun hu => cl34 p9 a3 hu)
    let p11 := fun hu => cl254 p10 hu
    cl70 a4 p8 p11
  have cl521 : col 5 ≠ 1 → col 2 ≠ 1 → col 18 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl519 hu a0 a2 a1)
    let p1 := fun hu => cl336 p0 hu
    let p2 := fun hu => cl491 hu
    let p3 := of_not_ne (fun hu => cl158 p1 hu p2)
    let p4 := fun hu => cl388 hu p3
    let p5 := fun hu => cl361 hu p3
    let p6 := fun hu => cl256 hu p3
    let p7 := fun hu => cl327 hu p0
    let p8 := fun hu => cl520 hu p4 p5 p6 p7 a0
    let p9 := of_not_ne (fun hu => cl10 p8 a1 hu)
    let p10 := fun hu => cl197 p9 hu
    let p11 := of_not_ne (fun hu => cl154 hu p4 p10)
    let p12 := fun hu => cl188 p9 hu
    let p13 := of_not_ne (fun hu => cl70 p7 hu p12)
    let p14 := fun hu => cl331 p13 hu
    let p15 := fun hu => cl191 p9 hu
    let p16 := of_not_ne (fun hu => cl90 hu p5 p15)
    let p17 := fun hu => cl222 hu p16
    let p18 := of_not_ne (fun hu => cl510 p11 hu p14 p17)
    let p19 := of_not_ne (fun hu => cl22 p17 a0 hu)
    cl200 p18 p19
  have cl522 : col 9 = 0 → col 15 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl506 hu a1
    let p1 := of_not_ne (fun hu => cl514 hu a0 p0)
    let p2 := fun hu => cl57 hu p1
    let p3 := fun hu => cl441 a0 p2 hu a1
    let p4 := fun hu => cl516 hu a0 a1
    let p5 := fun hu => cl485 hu p4 a1 p2
    let p6 := of_not_ne (fun hu => cl134 p5 hu p0)
    let p7 := fun hu => cl250 hu p6
    let p8 := of_not_ne (fun hu => cl30 hu p7 p4)
    let p9 := fun hu => cl243 p8 hu
    let p10 := fun hu => cl264 a0 hu
    let p11 := fun hu => cl417 hu
    let p12 := of_not_ne (fun hu => cl110 p10 p11 hu)
    let p13 := fun hu => cl377 p12 hu
    let p14 := fun hu => cl515 hu p3 p13
    let p15 := of_not_ne (fun hu => cl50 p9 p14 hu)
    let p16 := fun hu => cl287 p15 hu
    let p17 := of_not_ne (fun hu => cl102 p3 hu p16)
    let p18 := fun hu => cl226 hu p17
    let p19 := fun hu => cl193 hu p6
    let p20 := fun hu => cl334 hu p17
    cl521 p18 p19 p20
  have cl523 : col 15 = 1 → col 25 = 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl522 hu a2
    let p1 := fun hu => cl506 hu a2
    let p2 := fun hu => cl416 hu
    let p3 := fun hu => cl272 hu a1
    let p4 := of_not_ne (fun hu => cl42 hu p2 p3)
    let p5 := fun hu => cl207 hu p4
    let p6 := fun hu => cl326 hu a1
    let p7 := of_not_ne (fun hu => cl451 a0 hu p0 p1 p5 p6)
    let p8 := fun hu => cl372 p7 hu
    let p9 := fun hu => cl273 p4 hu
    let p10 := fun hu => cl287 hu a1
    let p11 := fun hu => cl449 hu p1 p9 p5 p6 p10 a2
    let p12 := fun hu => cl488 hu p11 a1
    let p13 := fun hu => cl307 a0 hu
    let p14 := of_not_ne (fun hu => cl94 p12 p13 hu)
    let p15 := fun hu => cl365 p14 hu
    cl150 p8 p11 p15
  have cl524 : col 25 = 2 → col 15 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl506 hu a1
    let p1 := fun hu => cl416 hu
    let p2 := fun hu => cl272 hu a0
    let p3 := of_not_ne (fun hu => cl42 hu p1 p2)
    let p4 := fun hu => cl273 p3 hu
    let p5 := fun hu => cl207 hu p3
    let p6 := fun hu => cl326 hu a0
    let p7 := fun hu => cl287 hu a0
    let p8 := fun hu => cl449 hu p0 p4 p5 p6 p7 a1
    let p9 := fun hu => cl488 hu p8 a0
    let p10 := fun hu => cl523 hu a0 a1
    let p11 := of_not_ne (fun hu => cl62 a1 p10 hu)
    let p12 := fun hu => cl308 p11 hu
    let p13 := of_not_ne (fun hu => cl94 p9 hu p12)
    let p14 := fun hu => cl283 hu p13
    let p15 := of_not_ne (fun hu => cl50 hu p14 p7)
    let p16 := fun hu => cl466 a0 p14 hu
    let p17 := fun hu => cl401 hu
    let p18 := fun hu => cl320 p11 hu
    let p19 := of_not_ne (fun hu => cl126 hu p17 p18)
    let p20 := fun hu => cl240 hu p19
    cl433 p15 p16 a1 p20 p0 p12
  have cl525 : col 13 = 1 → col 15 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl295 a0 hu
    let p1 := fun hu => cl506 hu a1
    let p2 := of_not_ne (fun hu => cl134 hu p0 p1)
    let p3 := fun hu => cl249 hu p2
    let p4 := fun hu => cl57 a0 hu
    let p5 := fun hu => cl514 p4 hu p1
    let p6 := fun hu => cl259 hu a0
    let p7 := of_not_ne (fun hu => cl38 p5 p6 hu)
    let p8 := of_not_ne (fun hu => cl470 p3 hu p7 a0)
    let p9 := fun hu => cl269 p7 hu
    let p10 := of_not_ne (fun hu => cl473 p8 hu p9 p5)
    let p11 := fun hu => cl501 p5 hu a1
    let p12 := fun hu => cl524 hu a1
    let p13 := of_not_ne (fun hu => cl102 p11 hu p12)
    cl286 p10 p13
  have cl526 : col 33 = 0 → col 15 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl525 hu a1
    let p1 := of_not_ne (fun hu => cl485 a0 hu a1 p0)
    let p2 := fun hu => cl248 p1 hu
    let p3 := of_not_ne (fun hu => cl62 a1 hu p2)
    let p4 := fun hu => cl522 hu a1
    let p5 := fun hu => cl136 a0 hu
    let p6 := fun hu => cl501 p4 hu a1
    let p7 := fun hu => cl524 hu a1
    let p8 := of_not_ne (fun hu => cl102 p6 hu p7)
    let p9 := fun hu => cl325 hu p8
    let p10 := fun hu => cl294 hu a0
    let p11 := of_not_ne (fun hu => cl54 p10 p0 hu)
    let p12 := fun hu => cl293 p11 hu
    let p13 := of_not_ne (fun hu => cl66 hu p9 p12)
    let p14 := fun hu => cl210 hu p13
    let p15 := of_not_ne (fun hu => cl451 p3 hu p4 p5 p14 p12)
    let p16 := fun hu => cl372 p15 hu
    let p17 := fun hu => cl260 hu p11
    let p18 := of_not_ne (fun hu => cl38 p4 hu p17)
    let p19 := fun hu => cl268 p18 hu
    let p20 := fun hu => cl286 hu p8
    let p21 := fun hu => cl245 p1 hu
    let p22 := of_not_ne (fun hu => cl50 hu p20 p21)
    let p23 := fun hu => cl282 p22 hu
    let p24 := fun hu => cl307 p3 hu
    let p25 := of_not_ne (fun hu => cl94 p23 p24 hu)
    let p26 := fun hu => cl365 p25 hu
    cl150 p16 p19 p26
  have cl527 : col 15 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl522 hu a0
    let p1 := fun hu => cl501 p0 hu a0
    let p2 := fun hu => cl524 hu a0
    let p3 := of_not_ne (fun hu => cl102 p1 hu p2)
    let p4 := fun hu => cl226 hu p3
    let p5 := fun hu => cl526 hu a0
    let p6 := fun hu => cl506 hu a0
    let p7 := of_not_ne (fun hu => cl134 p5 hu p6)
    let p8 := fun hu => cl193 hu p7
    let p9 := fun hu => cl334 hu p3
    cl521 p4 p8 p9
  have cl530 : col 7 = 0 → False := fun a0 =>
    let p0 := fun hu => cl246 a0 hu
    cl527 p0
  have cl532 : col 23 = 0 → False := fun a0 =>
    let p0 := fun hu => cl306 hu a0
    cl527 p0
  have cl533 : col 26 = 0 → False := fun a0 =>
    let p0 := fun hu => cl309 hu a0
    cl527 p0
  have cl534 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl312 hu a0
    cl527 p0
  have cl537 : col 28 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl534 hu
    let p1 := fun hu => cl418 hu
    cl114 p0 p1 a0
  have cl539 : col 4 = 2 → False := fun a0 =>
    let p0 := fun hu => cl215 a0 hu
    cl537 p0
  have cl541 : col 16 = 1 → col 25 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl211 hu a0
    let p1 := fun hu => cl539 hu
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl207 p2 hu
    let p4 := fun hu => cl416 hu
    let p5 := fun hu => cl325 a0 hu
    let p6 := of_not_ne (fun hu => cl102 a1 p5 hu)
    let p7 := fun hu => cl272 hu p6
    cl42 p3 p4 p7
  have cl543 : col 16 = 0 → col 9 ≠ 0 → col 13 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl291 hu a0
    let p1 := of_not_ne (fun hu => cl54 p0 a2 hu)
    let p2 := fun hu => cl260 hu p1
    let p3 := of_not_ne (fun hu => cl38 a1 hu p2)
    let p4 := of_not_ne (fun hu => cl527 hu)
    let p5 := of_not_ne (fun hu => cl454 a0 hu p4)
    cl262 p3 p5
  have cl544 : col 25 = 0 → col 12 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl333 hu a0
    let p1 := fun hu => cl225 hu a0
    let p2 := of_not_ne (fun hu => cl513 p0 hu p1)
    let p3 := fun hu => cl192 p2 hu
    let p4 := fun hu => cl530 hu
    let p5 := fun hu => cl285 hu a0
    let p6 := of_not_ne (fun hu => cl50 p5 a1 hu)
    let p7 := fun hu => cl245 hu p6
    let p8 := of_not_ne (fun hu => cl30 p4 hu p7)
    let p9 := fun hu => cl250 p8 hu
    let p10 := fun hu => cl532 hu
    let p11 := fun hu => cl471 p10 a1 hu
    let p12 := of_not_ne (fun hu => cl527 hu)
    let p13 := fun hu => cl455 hu p11 p12
    cl134 p3 p9 p13
  have cl545 : col 16 = 2 → col 12 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl532 hu
    let p1 := fun hu => cl471 p0 a1 hu
    let p2 := fun hu => cl293 hu a0
    let p3 := of_not_ne (fun hu => cl54 hu p1 p2)
    let p4 := fun hu => cl294 p3 hu
    let p5 := fun hu => cl544 hu a1
    let p6 := fun hu => cl326 a0 hu
    let p7 := of_not_ne (fun hu => cl102 p5 hu p6)
    let p8 := fun hu => cl226 hu p7
    let p9 := fun hu => cl334 hu p7
    let p10 := of_not_ne (fun hu => cl521 p8 hu p9)
    let p11 := fun hu => cl193 p10 hu
    let p12 := of_not_ne (fun hu => cl527 hu)
    let p13 := fun hu => cl455 hu p1 p12
    cl134 p4 p11 p13
  have cl546 : col 12 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl544 hu a0
    let p1 := fun hu => cl541 hu p0
    let p2 := fun hu => cl545 hu a0
    let p3 := of_not_ne (fun hu => cl66 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl527 hu)
    let p5 := fun hu => cl468 p4 hu a0 p1
    let p6 := fun hu => cl532 hu
    let p7 := fun hu => cl471 p6 a0 hu
    cl543 p3 p5 p7
  have cl548 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl53 hu a0
    cl546 p0
  have cl549 : col 7 = 1 → False := fun a0 =>
    let p0 := fun hu => cl244 a0 hu
    cl546 p0
  have cl550 : col 23 = 1 → False := fun a0 =>
    let p0 := fun hu => cl283 hu a0
    cl546 p0
  have cl551 : col 25 = 1 → False := fun a0 =>
    let p0 := fun hu => cl286 hu a0
    cl546 p0
  have cl552 : col 36 = 1 → False := fun a0 =>
    let p0 := fun hu => cl289 hu a0
    cl546 p0
  have cl553 : col 7 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl530 hu
    let p1 := fun hu => cl549 hu
    cl30 p0 p1 a0
  have cl554 : col 23 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl532 hu
    let p1 := fun hu => cl550 hu
    cl94 p0 p1 a0
  have cl555 : col 33 = 2 → False := fun a0 =>
    let p0 := fun hu => cl251 hu a0
    cl553 p0
  have cl556 : col 37 = 2 → False := fun a0 =>
    let p0 := fun hu => cl365 hu a0
    cl554 p0
  have cl557 : col 25 ≠ 0 → col 16 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl551 hu
    let p2 := of_not_ne (fun hu => cl102 a0 p1 hu)
    let p3 := fun hu => cl326 hu p2
    let p4 := of_not_ne (fun hu => cl66 hu a1 p3)
    let p5 := of_not_ne (fun hu => cl527 hu)
    let p6 := of_not_ne (fun hu => cl454 p4 hu p5)
    let p7 := fun hu => cl81 p6 hu
    let p8 := fun hu => cl417 hu
    let p9 := of_not_ne (fun hu => cl546 hu)
    let p10 := of_not_ne (fun hu => cl515 p9 a0 hu)
    let p11 := fun hu => cl377 hu p10
    let p12 := of_not_ne (fun hu => cl110 hu p8 p11)
    let p13 := fun hu => cl237 hu p12
    let p14 := fun hu => cl550 hu
    let p15 := fun hu => cl548 hu
    let p16 := fun hu => cl262 hu p6
    let p17 := fun hu => cl556 hu
    let p18 := of_not_ne (fun hu => cl458 p9 hu a1 p16 p17 p1)
    cl462 p0 p7 p13 p3 p14 p15 p18
  have cl558 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl292 a0 hu
    let p1 := of_not_ne (fun hu => cl557 hu p0)
    let p2 := fun hu => cl333 hu p1
    let p3 := fun hu => cl295 a0 hu
    let p4 := fun hu => cl555 hu
    let p5 := of_not_ne (fun hu => cl134 hu p3 p4)
    let p6 := fun hu => cl192 hu p5
    let p7 := fun hu => cl225 hu p1
    cl513 p2 p6 p7
  have cl559 : col 16 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl557 hu a0)
    let p1 := fun hu => cl550 hu
    let p2 := fun hu => cl558 hu
    let p3 := fun hu => cl556 hu
    cl457 p0 p1 p2 a0 p3
  have cl563 : col 19 = 1 → False := fun a0 =>
    let p0 := fun hu => cl322 hu a0
    cl559 p0
  have cl568 : col 10 = 0 → False := fun a0 =>
    let p0 := fun hu => cl270 a0 hu
    let p1 := fun hu => cl541 hu p0
    cl557 p0 p1
  have cl570 : col 37 = 0 → False := fun a0 =>
    let p0 := fun hu => cl568 hu
    let p1 := fun hu => cl416 hu
    let p2 := of_not_ne (fun hu => cl42 p0 p1 hu)
    let p3 := fun hu => cl384 hu a0
    let p4 := fun hu => cl552 hu
    let p5 := of_not_ne (fun hu => cl146 p3 p4 hu)
    cl275 p2 p5
  have cl571 : col 10 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl568 hu
    let p1 := fun hu => cl416 hu
    cl42 p0 p1 a0
  have cl573 : col 37 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl570 hu
    let p1 := fun hu => cl556 hu
    cl150 p0 a0 p1
  have cl574 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl275 hu a0
    cl571 p0
  have cl582 : col 26 = 1 → False := fun a0 =>
    let p0 := fun hu => cl373 a0 hu
    cl573 p0
  have cl583 : col 9 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl573 hu)
    let p1 := fun hu => cl574 hu
    cl443 p0 a0 p1
  have cl586 : col 26 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl533 hu
    let p1 := fun hu => cl582 hu
    cl106 p0 p1 a0
  have cl589 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl261 hu a0
    cl583 p0
  have cl593 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl341 a0 hu
    cl586 p0
  have cl594 : False := 
    let p0 := fun hu => cl589 hu
    let p1 := fun hu => cl563 hu
    let p2 := fun hu => cl593 hu
    cl78 p0 p1 p2
  exact cl594
