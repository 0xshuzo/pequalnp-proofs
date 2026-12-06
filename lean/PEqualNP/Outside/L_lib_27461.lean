import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27461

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

end PEqualNP.Outside.L_lib_27461

open PEqualNP.Outside.L_lib_27461 in
theorem PEqualNP.Outside.L_lib_27461 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 25), (0, 27), (1, 5), (1, 13), (1, 18), (1, 29), (1, 33), (2, 20), (2, 30), (2, 32), (2, 35), (3, 6), (3, 8), (3, 19), (4, 10), (4, 22), (4, 25), (5, 17), (5, 26), (5, 31), (6, 24), (6, 30), (6, 35), (7, 9), (7, 12), (7, 21), (7, 32), (8, 24), (8, 25), (9, 25), (9, 33), (9, 34), (10, 20), (10, 21), (10, 32), (11, 22), (11, 25), (11, 29), (12, 17), (12, 26), (12, 34), (13, 14), (13, 23), (13, 31), (14, 25), (14, 29), (15, 16), (15, 18), (15, 22), (15, 29), (16, 20), (16, 35), (16, 36), (17, 18), (17, 37), (18, 36), (19, 27), (19, 35), (19, 36), (20, 22), (21, 25), (23, 24), (23, 25), (24, 31), (25, 28), (26, 30), (26, 32), (27, 28), (27, 37), (28, 34), (30, 31), (30, 33), (34, 37), (36, 37)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 9) (col0 25) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 25), (0, 27), (1, 5), (1, 13), (1, 18), (1, 29), (1, 33), (2, 20), (2, 30), (2, 32), (2, 35), (3, 6), (3, 8), (3, 19), (4, 10), (4, 22), (4, 25), (5, 17), (5, 26), (5, 31), (6, 24), (6, 30), (6, 35), (7, 9), (7, 12), (7, 21), (7, 32), (8, 24), (8, 25), (9, 25), (9, 33), (9, 34), (10, 20), (10, 21), (10, 32), (11, 22), (11, 25), (11, 29), (12, 17), (12, 26), (12, 34), (13, 14), (13, 23), (13, 31), (14, 25), (14, 29), (15, 16), (15, 18), (15, 22), (15, 29), (16, 20), (16, 35), (16, 36), (17, 18), (17, 37), (18, 36), (19, 27), (19, 35), (19, 36), (20, 22), (21, 25), (23, 24), (23, 25), (24, 31), (25, 28), (26, 30), (26, 32), (27, 28), (27, 37), (28, 34), (30, 31), (30, 33), (34, 37), (36, 37)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 9) (col0 25) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 9 = 0 := perm_left (col0 9) (col0 25)
  have cv0 : col 25 = 1 := perm_right (col0 9) (col0 25) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e74 := (peel h).1
  have cl0 : col 9 ≠ 0 → False := fun h => h cu0
  have cl1 : col 25 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl8 : col 1 = 0 → col 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl11 : col 2 = 0 → col 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl13 : col 2 = 1 → col 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl27 : col 6 = 0 → col 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl28 : col 6 = 0 → col 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl53 : col 12 = 1 → col 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl63 : col 15 = 0 → col 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl64 : col 15 = 0 → col 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl65 : col 15 = 1 → col 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl67 : col 16 = 0 → col 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl72 : col 17 = 0 → col 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl76 : col 18 = 0 → col 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl83 : col 20 = 0 → col 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl84 : col 20 = 0 → col 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl92 : col 22 = 0 → col 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl100 : col 24 = 0 → col 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl125 : col 30 = 1 → col 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl127 : col 31 = 0 → col 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl145 : col 35 = 1 → col 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 0 = 0 → col 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl156 : col 0 = 2 → col 3 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl158 : col 0 = 1 → col 25 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl160 : col 0 = 0 → col 27 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl162 : col 0 = 2 → col 27 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl163 : col 1 = 0 → col 5 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl164 : col 1 = 1 → col 5 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl165 : col 1 = 2 → col 5 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl166 : col 1 = 0 → col 13 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl167 : col 1 = 1 → col 13 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl168 : col 1 = 2 → col 13 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl169 : col 1 = 0 → col 18 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl170 : col 1 = 1 → col 18 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl171 : col 1 = 2 → col 18 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl172 : col 1 = 0 → col 29 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl173 : col 1 = 1 → col 29 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl174 : col 1 = 2 → col 29 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl176 : col 1 = 1 → col 33 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl177 : col 1 = 2 → col 33 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl178 : col 2 = 0 → col 20 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl179 : col 2 = 1 → col 20 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl180 : col 2 = 2 → col 20 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl181 : col 2 = 0 → col 30 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl182 : col 2 = 1 → col 30 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl183 : col 2 = 2 → col 30 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl184 : col 2 = 0 → col 32 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl185 : col 2 = 1 → col 32 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl186 : col 2 = 2 → col 32 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl187 : col 2 = 0 → col 35 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl188 : col 2 = 1 → col 35 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl189 : col 2 = 2 → col 35 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl190 : col 3 = 0 → col 6 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl191 : col 3 = 1 → col 6 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl192 : col 3 = 2 → col 6 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl193 : col 3 = 0 → col 8 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl195 : col 3 = 2 → col 8 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl196 : col 3 = 0 → col 19 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl197 : col 3 = 1 → col 19 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl198 : col 3 = 2 → col 19 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl199 : col 4 = 0 → col 10 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl201 : col 4 = 2 → col 10 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl202 : col 4 = 0 → col 22 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl204 : col 4 = 2 → col 22 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl206 : col 4 = 1 → col 25 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl208 : col 5 = 0 → col 17 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl209 : col 5 = 1 → col 17 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl210 : col 5 = 2 → col 17 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl211 : col 5 = 0 → col 26 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl212 : col 5 = 1 → col 26 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl213 : col 5 = 2 → col 26 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl214 : col 5 = 0 → col 31 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl215 : col 5 = 1 → col 31 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl216 : col 5 = 2 → col 31 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl217 : col 6 = 0 → col 24 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl218 : col 6 = 1 → col 24 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl219 : col 6 = 2 → col 24 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl220 : col 6 = 0 → col 30 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl221 : col 6 = 1 → col 30 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl222 : col 6 = 2 → col 30 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl223 : col 6 = 0 → col 35 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl224 : col 6 = 1 → col 35 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl225 : col 6 = 2 → col 35 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl226 : col 7 = 0 → col 9 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl230 : col 7 = 1 → col 12 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl231 : col 7 = 2 → col 12 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl234 : col 7 = 2 → col 21 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl236 : col 7 = 1 → col 32 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl237 : col 7 = 2 → col 32 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl238 : col 8 = 0 → col 24 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl240 : col 8 = 2 → col 24 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl242 : col 8 = 1 → col 25 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl247 : col 9 = 0 → col 33 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl250 : col 9 = 0 → col 34 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl254 : col 10 = 1 → col 20 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl255 : col 10 = 2 → col 20 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl256 : col 10 = 0 → col 21 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl259 : col 10 = 0 → col 32 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl260 : col 10 = 1 → col 32 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl261 : col 10 = 2 → col 32 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl262 : col 11 = 0 → col 22 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl264 : col 11 = 2 → col 22 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl266 : col 11 = 1 → col 25 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl268 : col 11 = 0 → col 29 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl270 : col 11 = 2 → col 29 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl271 : col 12 = 0 → col 17 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl272 : col 12 = 1 → col 17 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl273 : col 12 = 2 → col 17 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl274 : col 12 = 0 → col 26 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl275 : col 12 = 1 → col 26 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl276 : col 12 = 2 → col 26 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl278 : col 12 = 1 → col 34 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl279 : col 12 = 2 → col 34 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl280 : col 13 = 0 → col 14 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl282 : col 13 = 2 → col 14 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl283 : col 13 = 0 → col 23 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl285 : col 13 = 2 → col 23 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl286 : col 13 = 0 → col 31 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl287 : col 13 = 1 → col 31 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl288 : col 13 = 2 → col 31 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl290 : col 14 = 1 → col 25 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl292 : col 14 = 0 → col 29 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl294 : col 14 = 2 → col 29 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl295 : col 15 = 0 → col 16 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl296 : col 15 = 1 → col 16 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl297 : col 15 = 2 → col 16 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl298 : col 15 = 0 → col 18 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl299 : col 15 = 1 → col 18 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl300 : col 15 = 2 → col 18 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl301 : col 15 = 0 → col 22 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl302 : col 15 = 1 → col 22 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl303 : col 15 = 2 → col 22 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl304 : col 15 = 0 → col 29 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl305 : col 15 = 1 → col 29 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl306 : col 15 = 2 → col 29 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl307 : col 16 = 0 → col 20 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl308 : col 16 = 1 → col 20 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl309 : col 16 = 2 → col 20 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl310 : col 16 = 0 → col 35 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl311 : col 16 = 1 → col 35 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl312 : col 16 = 2 → col 35 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl313 : col 16 = 0 → col 36 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl314 : col 16 = 1 → col 36 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl315 : col 16 = 2 → col 36 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl316 : col 17 = 0 → col 18 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl317 : col 17 = 1 → col 18 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl318 : col 17 = 2 → col 18 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl319 : col 17 = 0 → col 37 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl320 : col 17 = 1 → col 37 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl321 : col 17 = 2 → col 37 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl322 : col 18 = 0 → col 36 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl323 : col 18 = 1 → col 36 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl324 : col 18 = 2 → col 36 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl326 : col 19 = 1 → col 27 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl327 : col 19 = 2 → col 27 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl328 : col 19 = 0 → col 35 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl329 : col 19 = 1 → col 35 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl330 : col 19 = 2 → col 35 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl331 : col 19 = 0 → col 36 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl332 : col 19 = 1 → col 36 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl333 : col 19 = 2 → col 36 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl334 : col 20 = 0 → col 22 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl335 : col 20 = 1 → col 22 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl336 : col 20 = 2 → col 22 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl338 : col 21 = 1 → col 25 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl340 : col 23 = 0 → col 24 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl342 : col 23 = 2 → col 24 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl344 : col 23 = 1 → col 25 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl346 : col 24 = 0 → col 31 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl347 : col 24 = 1 → col 31 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl348 : col 24 = 2 → col 31 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl350 : col 25 = 1 → col 28 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl352 : col 26 = 0 → col 30 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl353 : col 26 = 1 → col 30 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl354 : col 26 = 2 → col 30 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl355 : col 26 = 0 → col 32 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl356 : col 26 = 1 → col 32 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl357 : col 26 = 2 → col 32 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl358 : col 27 = 0 → col 28 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl361 : col 27 = 0 → col 37 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl362 : col 27 = 1 → col 37 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl363 : col 27 = 2 → col 37 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl366 : col 28 = 2 → col 34 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl367 : col 30 = 0 → col 31 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl368 : col 30 = 1 → col 31 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl369 : col 30 = 2 → col 31 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl371 : col 30 = 1 → col 33 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl372 : col 30 = 2 → col 33 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl374 : col 34 = 1 → col 37 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl375 : col 34 = 2 → col 37 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl376 : col 36 = 0 → col 37 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl377 : col 36 = 1 → col 37 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl378 : col 36 = 2 → col 37 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl383 : col 0 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl158 a0 p0
  have cl384 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl206 a0 p0
  have cl385 : col 7 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl226 a0 p0
  have cl386 : col 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl242 a0 p0
  have cl387 : col 33 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl247 p0 a0
  have cl388 : col 34 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl250 p0 a0
  have cl389 : col 11 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl266 a0 p0
  have cl390 : col 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl290 a0 p0
  have cl391 : col 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl338 a0 p0
  have cl392 : col 23 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl344 a0 p0
  have cl393 : col 28 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl350 p0 a0
  have cl394 : col 22 = 2 → col 10 ≠ 2 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl384 hu
    let p1 := fun hu => cl204 hu a0
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl199 p2 hu
    let p4 := fun hu => cl336 hu a0
    let p5 := of_not_ne (fun hu => cl82 a2 hu p4)
    let p6 := fun hu => cl254 hu p5
    cl42 p3 p6 a1
  have cl395 : col 1 = 0 → col 29 ≠ 2 → col 15 ≠ 0 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl172 a0 hu
    let p1 := of_not_ne (fun hu => cl118 p0 hu a1)
    let p2 := fun hu => cl305 hu p1
    let p3 := fun hu => cl169 a0 hu
    let p4 := of_not_ne (fun hu => cl74 p3 a3 hu)
    let p5 := fun hu => cl300 hu p4
    cl62 a2 p2 p5
  have cl396 : col 6 = 1 → col 24 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl218 a0 hu
    let p1 := of_not_ne (fun hu => cl98 hu p0 a1)
    let p2 := fun hu => cl238 hu p1
    let p3 := fun hu => cl386 hu
    let p4 := fun hu => cl191 hu a0
    let p5 := of_not_ne (fun hu => cl14 a2 p4 hu)
    let p6 := fun hu => cl195 p5 hu
    cl34 p2 p3 p6
  have cl397 : col 29 = 2 → col 22 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl389 hu
    let p1 := fun hu => cl270 hu a0
    let p2 := of_not_ne (fun hu => cl46 hu p0 p1)
    let p3 := fun hu => cl262 p2 hu
    let p4 := fun hu => cl306 hu a0
    let p5 := of_not_ne (fun hu => cl62 a2 hu p4)
    let p6 := fun hu => cl302 p5 hu
    cl90 p3 p6 a1
  have cl398 : col 32 = 2 → col 33 = 2 → col 3 ≠ 0 → col 20 ≠ 0 → col 15 ≠ 0 → col 6 ≠ 2 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl261 hu a0
    let p1 := fun hu => cl394 hu p0 a3
    let p2 := fun hu => cl397 hu p1 a4
    let p3 := fun hu => cl395 hu p2 a4 a6
    let p4 := fun hu => cl177 hu a1
    let p5 := of_not_ne (fun hu => cl6 p3 hu p4)
    let p6 := fun hu => cl167 p5 hu
    let p7 := fun hu => cl173 p5 hu
    let p8 := of_not_ne (fun hu => cl118 hu p7 p2)
    let p9 := fun hu => cl292 hu p8
    let p10 := fun hu => cl390 hu
    let p11 := of_not_ne (fun hu => cl58 p9 p10 hu)
    let p12 := fun hu => cl282 hu p11
    let p13 := of_not_ne (fun hu => cl54 hu p6 p12)
    let p14 := fun hu => cl283 p13 hu
    let p15 := fun hu => cl392 hu
    let p16 := of_not_ne (fun hu => cl94 p14 p15 hu)
    let p17 := fun hu => cl342 p16 hu
    let p18 := fun hu => cl396 hu p17 a2
    let p19 := of_not_ne (fun hu => cl26 hu p18 a5)
    let p20 := fun hu => cl220 p19 hu
    let p21 := fun hu => cl372 hu a1
    let p22 := of_not_ne (fun hu => cl122 p20 hu p21)
    let p23 := fun hu => cl353 hu p22
    let p24 := fun hu => cl357 hu a0
    let p25 := of_not_ne (fun hu => cl106 hu p23 p24)
    let p26 := fun hu => cl211 hu p25
    let p27 := fun hu => cl164 p5 hu
    let p28 := fun hu => cl286 p13 hu
    let p29 := fun hu => cl217 p19 hu
    let p30 := of_not_ne (fun hu => cl98 p29 hu p17)
    let p31 := fun hu => cl347 p30 hu
    let p32 := of_not_ne (fun hu => cl126 p28 p31 hu)
    let p33 := fun hu => cl216 hu p32
    cl22 p26 p27 p33
  have cl399 : col 29 ≠ 2 → col 33 = 2 → col 3 ≠ 0 → col 20 ≠ 0 → col 15 ≠ 0 → col 6 ≠ 2 → col 2 ≠ 2 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl384 hu
    let p1 := fun hu => cl391 hu
    let p2 := fun hu => cl385 hu
    let p3 := fun hu => cl395 hu a0 a4 a7
    let p4 := fun hu => cl177 hu a1
    let p5 := of_not_ne (fun hu => cl6 p3 hu p4)
    let p6 := fun hu => cl167 p5 hu
    let p7 := fun hu => cl173 p5 hu
    let p8 := of_not_ne (fun hu => cl118 hu p7 a0)
    let p9 := fun hu => cl292 hu p8
    let p10 := fun hu => cl390 hu
    let p11 := of_not_ne (fun hu => cl58 p9 p10 hu)
    let p12 := fun hu => cl282 hu p11
    let p13 := of_not_ne (fun hu => cl54 hu p6 p12)
    let p14 := fun hu => cl283 p13 hu
    let p15 := fun hu => cl392 hu
    let p16 := of_not_ne (fun hu => cl94 p14 p15 hu)
    let p17 := fun hu => cl342 p16 hu
    let p18 := fun hu => cl396 hu p17 a2
    let p19 := of_not_ne (fun hu => cl26 hu p18 a5)
    let p20 := fun hu => cl220 p19 hu
    let p21 := fun hu => cl372 hu a1
    let p22 := of_not_ne (fun hu => cl122 p20 hu p21)
    let p23 := fun hu => cl182 hu p22
    let p24 := of_not_ne (fun hu => cl10 hu p23 a6)
    let p25 := fun hu => cl184 p24 hu
    let p26 := fun hu => cl398 hu a1 a2 a3 a4 a5 a7
    let p27 := of_not_ne (fun hu => cl130 p25 hu p26)
    let p28 := fun hu => cl236 hu p27
    let p29 := of_not_ne (fun hu => cl30 p2 p28 hu)
    let p30 := fun hu => cl234 p29 hu
    let p31 := of_not_ne (fun hu => cl86 hu p1 p30)
    let p32 := fun hu => cl256 hu p31
    let p33 := fun hu => cl260 hu p27
    let p34 := of_not_ne (fun hu => cl42 p32 p33 hu)
    let p35 := fun hu => cl201 hu p34
    let p36 := of_not_ne (fun hu => cl18 hu p0 p35)
    let p37 := fun hu => cl202 p36 hu
    let p38 := fun hu => cl255 p34 hu
    let p39 := of_not_ne (fun hu => cl82 a3 hu p38)
    let p40 := fun hu => cl335 p39 hu
    let p41 := fun hu => cl268 hu p8
    let p42 := fun hu => cl389 hu
    let p43 := of_not_ne (fun hu => cl46 p41 p42 hu)
    let p44 := fun hu => cl264 p43 hu
    cl90 p37 p40 p44
  have cl400 : col 33 = 2 → col 3 ≠ 0 → col 20 ≠ 0 → col 15 ≠ 0 → col 6 ≠ 2 → col 2 ≠ 2 → col 18 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl390 hu
    let p1 := of_not_ne (fun hu => cl399 hu a0 a1 a2 a3 a4 a5 a6)
    let p2 := fun hu => cl294 hu p1
    let p3 := of_not_ne (fun hu => cl58 hu p0 p2)
    let p4 := fun hu => cl280 hu p3
    let p5 := fun hu => cl388 hu
    let p6 := fun hu => cl375 hu a7
    let p7 := of_not_ne (fun hu => cl138 p5 hu p6)
    let p8 := fun hu => cl278 hu p7
    let p9 := fun hu => cl385 hu
    let p10 := of_not_ne (fun hu => cl397 p1 hu a3)
    let p11 := fun hu => cl336 hu p10
    let p12 := of_not_ne (fun hu => cl82 a2 hu p11)
    let p13 := fun hu => cl179 hu p12
    let p14 := of_not_ne (fun hu => cl10 hu p13 a5)
    let p15 := fun hu => cl184 p14 hu
    let p16 := fun hu => cl398 hu a0 a1 a2 a3 a4 a6
    let p17 := of_not_ne (fun hu => cl130 p15 hu p16)
    let p18 := fun hu => cl236 hu p17
    let p19 := of_not_ne (fun hu => cl30 p9 p18 hu)
    let p20 := fun hu => cl231 p19 hu
    let p21 := of_not_ne (fun hu => cl50 hu p8 p20)
    let p22 := fun hu => cl271 p21 hu
    let p23 := fun hu => cl321 hu a7
    let p24 := of_not_ne (fun hu => cl70 p22 hu p23)
    let p25 := fun hu => cl209 hu p24
    let p26 := fun hu => cl274 p21 hu
    let p27 := fun hu => cl181 p14 hu
    let p28 := fun hu => cl372 hu a0
    let p29 := of_not_ne (fun hu => cl122 p27 hu p28)
    let p30 := fun hu => cl353 hu p29
    let p31 := of_not_ne (fun hu => cl106 p26 p30 hu)
    let p32 := fun hu => cl213 hu p31
    let p33 := of_not_ne (fun hu => cl22 hu p25 p32)
    let p34 := fun hu => cl163 hu p33
    let p35 := fun hu => cl177 hu a0
    let p36 := of_not_ne (fun hu => cl6 p34 hu p35)
    let p37 := fun hu => cl167 p36 hu
    let p38 := fun hu => cl214 p33 hu
    let p39 := fun hu => cl368 p29 hu
    let p40 := of_not_ne (fun hu => cl126 p38 p39 hu)
    let p41 := fun hu => cl288 hu p40
    cl54 p4 p37 p41
  have cl401 : col 22 = 2 → col 30 ≠ 1 → col 20 ≠ 0 → col 2 ≠ 2 → col 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl336 hu a0
    let p1 := of_not_ne (fun hu => cl82 a2 hu p0)
    let p2 := fun hu => cl179 hu p1
    let p3 := of_not_ne (fun hu => cl10 hu p2 a3)
    let p4 := fun hu => cl184 p3 hu
    let p5 := of_not_ne (fun hu => cl394 a0 hu a2)
    let p6 := fun hu => cl261 p5 hu
    let p7 := of_not_ne (fun hu => cl130 p4 hu p6)
    let p8 := fun hu => cl356 hu p7
    let p9 := fun hu => cl181 p3 hu
    let p10 := of_not_ne (fun hu => cl122 p9 a1 hu)
    let p11 := fun hu => cl354 hu p10
    let p12 := of_not_ne (fun hu => cl106 hu p8 p11)
    let p13 := fun hu => cl274 hu p12
    let p14 := fun hu => cl385 hu
    let p15 := fun hu => cl236 hu p7
    let p16 := of_not_ne (fun hu => cl30 p14 p15 hu)
    let p17 := fun hu => cl231 p16 hu
    cl50 p13 a4 p17
  have cl402 : col 31 = 1 → col 13 ≠ 2 → col 3 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl287 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a1)
    let p2 := fun hu => cl283 p1 hu
    let p3 := fun hu => cl392 hu
    let p4 := of_not_ne (fun hu => cl94 p2 p3 hu)
    let p5 := fun hu => cl342 p4 hu
    let p6 := fun hu => cl396 hu p5 a2
    let p7 := of_not_ne (fun hu => cl26 hu p6 a3)
    let p8 := fun hu => cl347 hu a0
    let p9 := of_not_ne (fun hu => cl98 hu p8 p5)
    cl217 p7 p9
  have cl403 : col 35 = 2 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl323 hu a1
    let p1 := fun hu => cl387 hu
    let p2 := fun hu => cl332 hu a1
    let p3 := fun hu => cl330 hu a0
    let p4 := of_not_ne (fun hu => cl78 hu p2 p3)
    let p5 := fun hu => cl196 hu p4
    let p6 := fun hu => cl314 hu a1
    let p7 := fun hu => cl312 hu a0
    let p8 := of_not_ne (fun hu => cl66 hu p6 p7)
    let p9 := fun hu => cl307 p8 hu
    let p10 := fun hu => cl295 hu p8
    let p11 := fun hu => cl225 hu a0
    let p12 := fun hu => cl189 hu a0
    let p13 := fun hu => cl400 hu p5 p9 p10 p11 p12 p0 a2
    let p14 := of_not_ne (fun hu => cl134 p1 hu p13)
    let p15 := fun hu => cl371 hu p14
    let p16 := fun hu => cl388 hu
    let p17 := fun hu => cl375 hu a2
    let p18 := of_not_ne (fun hu => cl138 p16 hu p17)
    let p19 := fun hu => cl278 hu p18
    let p20 := fun hu => cl401 hu p15 p9 p12 p19
    let p21 := fun hu => cl397 hu p20 p10
    let p22 := fun hu => cl395 hu p21 p10 p0
    let p23 := fun hu => cl176 hu p14
    let p24 := of_not_ne (fun hu => cl6 p22 p23 hu)
    let p25 := fun hu => cl171 p24 hu
    let p26 := of_not_ne (fun hu => cl74 hu p0 p25)
    let p27 := fun hu => cl316 hu p26
    let p28 := fun hu => cl321 hu a2
    let p29 := of_not_ne (fun hu => cl70 p27 hu p28)
    let p30 := fun hu => cl209 hu p29
    let p31 := fun hu => cl165 p24 hu
    let p32 := of_not_ne (fun hu => cl22 hu p30 p31)
    let p33 := fun hu => cl214 p32 hu
    let p34 := fun hu => cl168 p24 hu
    let p35 := fun hu => cl402 hu p34 p5 p11
    let p36 := of_not_ne (fun hu => cl126 p33 p35 hu)
    let p37 := fun hu => cl348 hu p36
    let p38 := fun hu => cl396 hu p37 p5
    let p39 := of_not_ne (fun hu => cl26 hu p38 p11)
    let p40 := fun hu => cl369 hu p36
    let p41 := of_not_ne (fun hu => cl122 hu p15 p40)
    cl220 p39 p41
  have cl404 : col 1 = 2 → col 30 ≠ 0 → col 6 ≠ 2 → col 3 ≠ 0 → col 18 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl171 a0 hu
    let p1 := of_not_ne (fun hu => cl74 hu a4 p0)
    let p2 := fun hu => cl316 hu p1
    let p3 := of_not_ne (fun hu => cl70 p2 hu a5)
    let p4 := fun hu => cl209 hu p3
    let p5 := fun hu => cl165 a0 hu
    let p6 := of_not_ne (fun hu => cl22 hu p4 p5)
    let p7 := fun hu => cl168 a0 hu
    let p8 := fun hu => cl402 hu p7 a3 a2
    let p9 := fun hu => cl387 hu
    let p10 := fun hu => cl177 a0 hu
    let p11 := of_not_ne (fun hu => cl134 p9 hu p10)
    let p12 := fun hu => cl371 hu p11
    let p13 := of_not_ne (fun hu => cl122 a1 p12 hu)
    let p14 := fun hu => cl369 p13 hu
    let p15 := of_not_ne (fun hu => cl126 hu p8 p14)
    cl214 p6 p15
  have cl405 : col 15 ≠ 0 → col 22 ≠ 2 → col 1 = 0 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl395 a2 hu a0 a3)
    cl397 p0 a1 a0
  have cl406 : col 30 = 2 → col 1 = 0 → col 2 ≠ 1 → col 36 = 1 → col 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl183 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a2 p0)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl125 hu a0
    let p4 := fun hu => cl401 hu p3 p2 p0 a4
    let p5 := fun hu => cl323 hu a3
    let p6 := of_not_ne (fun hu => cl405 hu p4 a1 p5)
    let p7 := fun hu => cl301 p6 hu
    let p8 := of_not_ne (fun hu => cl90 p7 hu p4)
    let p9 := fun hu => cl335 hu p8
    let p10 := fun hu => cl295 p6 hu
    let p11 := fun hu => cl314 hu a3
    let p12 := of_not_ne (fun hu => cl66 p10 p11 hu)
    let p13 := fun hu => cl309 p12 hu
    cl82 p2 p9 p13
  have cl407 : col 12 = 2 → col 32 ≠ 2 → col 26 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl276 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu a2 p0)
    let p2 := fun hu => cl355 p1 hu
    let p3 := fun hu => cl385 hu
    let p4 := fun hu => cl231 hu a0
    let p5 := of_not_ne (fun hu => cl30 p3 hu p4)
    let p6 := fun hu => cl236 p5 hu
    cl130 p2 p6 a1
  have cl408 : col 12 = 0 → col 26 ≠ 1 → col 5 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl271 a0 hu
    let p1 := of_not_ne (fun hu => cl70 p0 hu a3)
    let p2 := fun hu => cl209 hu p1
    let p3 := fun hu => cl274 a0 hu
    let p4 := of_not_ne (fun hu => cl106 p3 a1 hu)
    let p5 := fun hu => cl213 hu p4
    cl22 a2 p2 p5
  have cl409 : col 31 = 0 → col 13 ≠ 2 → col 6 ≠ 2 → col 19 = 0 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl328 a3 hu
    let p1 := fun hu => cl403 hu a4 a5
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl188 hu p2
    let p4 := fun hu => cl367 hu a0
    let p5 := fun hu => cl286 hu a0
    let p6 := of_not_ne (fun hu => cl54 p5 hu a1)
    let p7 := fun hu => cl167 hu p6
    let p8 := fun hu => cl196 hu a3
    let p9 := fun hu => cl323 hu a4
    let p10 := fun hu => cl321 hu a5
    let p11 := fun hu => cl404 hu p4 a2 p8 p9 p10
    let p12 := of_not_ne (fun hu => cl6 hu p7 p11)
    let p13 := fun hu => cl388 hu
    let p14 := fun hu => cl375 hu a5
    let p15 := of_not_ne (fun hu => cl138 p13 hu p14)
    let p16 := fun hu => cl278 hu p15
    let p17 := fun hu => cl406 hu p12 p3 a4 p16
    let p18 := of_not_ne (fun hu => cl122 p4 hu p17)
    let p19 := fun hu => cl353 hu p18
    let p20 := fun hu => cl214 hu a0
    let p21 := fun hu => cl408 hu p19 p20 p10
    let p22 := of_not_ne (fun hu => cl50 p21 p16 hu)
    let p23 := of_not_ne (fun hu => cl407 p22 hu p19)
    let p24 := fun hu => cl186 hu p23
    let p25 := of_not_ne (fun hu => cl10 hu p3 p24)
    let p26 := fun hu => cl178 p25 hu
    let p27 := fun hu => cl387 hu
    let p28 := fun hu => cl371 p18 hu
    let p29 := of_not_ne (fun hu => cl134 p27 p28 hu)
    let p30 := of_not_ne (fun hu => cl398 p23 p29 p8 p26 hu a2 p9)
    let p31 := fun hu => cl301 p30 hu
    let p32 := fun hu => cl261 hu p23
    let p33 := fun hu => cl394 hu p32 p26
    let p34 := of_not_ne (fun hu => cl90 p31 hu p33)
    let p35 := fun hu => cl335 hu p34
    let p36 := fun hu => cl295 p30 hu
    let p37 := fun hu => cl314 hu a4
    let p38 := of_not_ne (fun hu => cl66 p36 p37 hu)
    let p39 := fun hu => cl309 p38 hu
    cl82 p26 p35 p39
  have cl410 : col 32 = 2 → col 33 = 2 → col 6 ≠ 2 → col 19 = 0 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl328 a3 hu
    let p1 := fun hu => cl403 hu a4 a5
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl188 hu p2
    let p4 := fun hu => cl186 hu a0
    let p5 := of_not_ne (fun hu => cl10 hu p3 p4)
    let p6 := fun hu => cl178 p5 hu
    let p7 := fun hu => cl196 hu a3
    let p8 := fun hu => cl323 hu a4
    let p9 := of_not_ne (fun hu => cl398 a0 a1 p7 p6 hu a2 p8)
    let p10 := fun hu => cl301 p9 hu
    let p11 := fun hu => cl261 hu a0
    let p12 := fun hu => cl394 hu p11 p6
    let p13 := of_not_ne (fun hu => cl90 p10 hu p12)
    let p14 := fun hu => cl335 hu p13
    let p15 := fun hu => cl295 p9 hu
    let p16 := fun hu => cl314 hu a4
    let p17 := of_not_ne (fun hu => cl66 p15 p16 hu)
    let p18 := fun hu => cl309 p17 hu
    cl82 p6 p14 p18
  have cl411 : col 2 ≠ 2 → col 15 ≠ 0 → col 33 = 2 → col 6 ≠ 2 → col 2 ≠ 1 → col 3 ≠ 0 → col 18 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl10 hu a4 a0)
    let p1 := fun hu => cl178 p0 hu
    cl400 a2 a5 p1 a1 a3 a0 a6 a7
  have cl412 : col 20 = 0 → col 29 = 0 → col 16 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl304 hu a1
    let p1 := fun hu => cl307 hu a0
    let p2 := of_not_ne (fun hu => cl66 p1 a2 hu)
    let p3 := fun hu => cl297 hu p2
    let p4 := of_not_ne (fun hu => cl62 p0 hu p3)
    let p5 := fun hu => cl334 a0 hu
    let p6 := fun hu => cl268 hu a1
    let p7 := fun hu => cl389 hu
    let p8 := of_not_ne (fun hu => cl46 p6 p7 hu)
    let p9 := fun hu => cl264 p8 hu
    let p10 := of_not_ne (fun hu => cl90 p5 hu p9)
    cl302 p4 p10
  have cl413 : col 13 ≠ 2 → col 6 ≠ 2 → col 19 = 0 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl385 hu
    let p1 := fun hu => cl388 hu
    let p2 := fun hu => cl375 hu a4
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl278 hu p3
    let p5 := fun hu => cl387 hu
    let p6 := fun hu => cl328 a2 hu
    let p7 := fun hu => cl403 hu a3 a4
    let p8 := of_not_ne (fun hu => cl142 p6 hu p7)
    let p9 := fun hu => cl224 hu p8
    let p10 := of_not_ne (fun hu => cl26 hu p9 a1)
    let p11 := fun hu => cl220 p10 hu
    let p12 := fun hu => cl409 hu a0 a1 a2 a3 a4
    let p13 := fun hu => cl196 hu a2
    let p14 := fun hu => cl402 hu a0 p13 a1
    let p15 := of_not_ne (fun hu => cl126 p12 p14 hu)
    let p16 := fun hu => cl369 hu p15
    let p17 := of_not_ne (fun hu => cl122 p11 hu p16)
    let p18 := fun hu => cl371 p17 hu
    let p19 := of_not_ne (fun hu => cl134 p5 p18 hu)
    let p20 := fun hu => cl410 hu p19 a1 a2 a3 a4
    let p21 := fun hu => cl353 hu p17
    let p22 := fun hu => cl407 hu p20 p21
    let p23 := of_not_ne (fun hu => cl50 hu p4 p22)
    let p24 := fun hu => cl321 hu a4
    let p25 := of_not_ne (fun hu => cl408 p23 p21 hu p24)
    let p26 := fun hu => cl163 hu p25
    let p27 := fun hu => cl323 hu a3
    let p28 := fun hu => cl404 hu p11 a1 p13 p27 p24
    let p29 := of_not_ne (fun hu => cl6 p26 hu p28)
    let p30 := fun hu => cl173 p29 hu
    let p31 := fun hu => cl167 p29 hu
    let p32 := of_not_ne (fun hu => cl54 hu p31 a0)
    let p33 := fun hu => cl280 p32 hu
    let p34 := fun hu => cl390 hu
    let p35 := of_not_ne (fun hu => cl58 p33 p34 hu)
    let p36 := fun hu => cl294 p35 hu
    let p37 := of_not_ne (fun hu => cl118 hu p30 p36)
    let p38 := fun hu => cl314 hu a3
    let p39 := fun hu => cl412 hu p37 p38
    let p40 := fun hu => cl304 hu p37
    let p41 := fun hu => cl188 hu p8
    let p42 := of_not_ne (fun hu => cl411 hu p40 p19 a1 p41 p13 p27 a4)
    let p43 := fun hu => cl180 p42 hu
    let p44 := of_not_ne (fun hu => cl82 p39 hu p43)
    let p45 := fun hu => cl254 hu p44
    let p46 := fun hu => cl335 p44 hu
    let p47 := fun hu => cl268 hu p37
    let p48 := fun hu => cl389 hu
    let p49 := of_not_ne (fun hu => cl46 p47 p48 hu)
    let p50 := fun hu => cl264 p49 hu
    let p51 := of_not_ne (fun hu => cl90 hu p46 p50)
    let p52 := fun hu => cl202 hu p51
    let p53 := fun hu => cl384 hu
    let p54 := of_not_ne (fun hu => cl18 p52 p53 hu)
    let p55 := fun hu => cl201 p54 hu
    let p56 := of_not_ne (fun hu => cl42 hu p45 p55)
    let p57 := fun hu => cl259 p56 hu
    let p58 := of_not_ne (fun hu => cl130 p57 hu p20)
    let p59 := fun hu => cl236 hu p58
    let p60 := fun hu => cl256 p56 hu
    let p61 := fun hu => cl391 hu
    let p62 := of_not_ne (fun hu => cl86 p60 p61 hu)
    let p63 := fun hu => cl234 hu p62
    cl30 p0 p59 p63
  have cl414 : col 22 ≠ 2 → col 15 ≠ 0 → col 29 ≠ 0 → col 1 ≠ 2 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl405 a1 a0 hu a4
    let p1 := of_not_ne (fun hu => cl6 p0 hu a3)
    let p2 := fun hu => cl397 hu a0 a1
    let p3 := of_not_ne (fun hu => cl118 a2 hu p2)
    cl173 p1 p3
  have cl415 : col 30 = 1 → col 32 ≠ 2 → col 31 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := fun hu => cl368 a0 hu
    let p2 := of_not_ne (fun hu => cl126 hu p1 a2)
    let p3 := fun hu => cl214 hu p2
    let p4 := fun hu => cl321 hu a3
    let p5 := fun hu => cl408 hu p0 p3 p4
    let p6 := fun hu => cl388 hu
    let p7 := fun hu => cl375 hu a3
    let p8 := of_not_ne (fun hu => cl138 p6 hu p7)
    let p9 := fun hu => cl278 hu p8
    let p10 := fun hu => cl407 hu a1 p0
    cl50 p5 p9 p10
  have cl416 : col 20 ≠ 0 → col 22 = 2 → col 31 ≠ 2 → col 30 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl394 a1 hu a0)
    let p1 := fun hu => cl261 p0 hu
    let p2 := fun hu => cl415 hu p1 a2 a4
    let p3 := of_not_ne (fun hu => cl122 a3 p2 hu)
    let p4 := fun hu => cl183 hu p3
    let p5 := fun hu => cl388 hu
    let p6 := fun hu => cl375 hu a4
    let p7 := of_not_ne (fun hu => cl138 p5 hu p6)
    let p8 := fun hu => cl278 hu p7
    cl401 a1 p2 a0 p4 p8
  have cl417 : col 2 = 2 → col 31 ≠ 2 → col 30 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl186 a0 hu
    let p1 := fun hu => cl415 hu p0 a1 a3
    let p2 := fun hu => cl183 a0 hu
    cl122 a2 p1 p2
  have cl418 : col 6 ≠ 2 → col 19 = 0 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl328 a1 hu
    let p1 := fun hu => cl403 hu a2 a3
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl188 hu p2
    let p4 := of_not_ne (fun hu => cl413 hu a0 a1 a2 a3)
    let p5 := fun hu => cl288 p4 hu
    let p6 := fun hu => cl224 hu p2
    let p7 := of_not_ne (fun hu => cl26 hu p6 a0)
    let p8 := fun hu => cl220 p7 hu
    let p9 := fun hu => cl417 hu p5 p8 a3
    let p10 := of_not_ne (fun hu => cl10 hu p3 p9)
    let p11 := fun hu => cl178 p10 hu
    let p12 := fun hu => cl416 p11 hu p5 p8 a3
    let p13 := fun hu => cl390 hu
    let p14 := fun hu => cl282 p4 hu
    let p15 := of_not_ne (fun hu => cl58 hu p13 p14)
    let p16 := fun hu => cl292 p15 hu
    let p17 := fun hu => cl168 hu p4
    let p18 := fun hu => cl323 hu a2
    let p19 := of_not_ne (fun hu => cl414 p12 hu p16 p17 p18)
    let p20 := fun hu => cl301 p19 hu
    let p21 := of_not_ne (fun hu => cl90 p20 hu p12)
    let p22 := fun hu => cl335 hu p21
    let p23 := fun hu => cl295 p19 hu
    let p24 := fun hu => cl314 hu a2
    let p25 := of_not_ne (fun hu => cl66 p23 p24 hu)
    let p26 := fun hu => cl309 p25 hu
    cl82 p11 p22 p26
  have cl419 : col 13 = 2 → col 30 = 1 → col 30 ≠ 0 → col 2 ≠ 1 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl288 a0 hu
    let p1 := fun hu => cl417 hu p0 a2 a5
    let p2 := of_not_ne (fun hu => cl10 hu a3 p1)
    let p3 := fun hu => cl178 p2 hu
    let p4 := of_not_ne (fun hu => cl415 a1 hu p0 a5)
    let p5 := fun hu => cl261 hu p4
    let p6 := fun hu => cl394 hu p5 p3
    let p7 := fun hu => cl390 hu
    let p8 := fun hu => cl282 a0 hu
    let p9 := of_not_ne (fun hu => cl58 hu p7 p8)
    let p10 := fun hu => cl292 p9 hu
    let p11 := fun hu => cl168 hu a0
    let p12 := fun hu => cl323 hu a4
    let p13 := of_not_ne (fun hu => cl414 p6 hu p10 p11 p12)
    let p14 := fun hu => cl301 p13 hu
    let p15 := of_not_ne (fun hu => cl90 p14 hu p6)
    let p16 := fun hu => cl335 hu p15
    let p17 := fun hu => cl295 p13 hu
    let p18 := fun hu => cl314 hu a4
    let p19 := of_not_ne (fun hu => cl66 p17 p18 hu)
    let p20 := fun hu => cl309 p19 hu
    cl82 p3 p16 p20
  have cl420 : col 31 ≠ 2 → col 30 = 1 → col 30 ≠ 0 → col 2 ≠ 1 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl417 hu a0 a2 a5
    let p1 := of_not_ne (fun hu => cl10 hu a3 p0)
    let p2 := fun hu => cl178 p1 hu
    let p3 := of_not_ne (fun hu => cl415 a1 hu a0 a5)
    let p4 := fun hu => cl261 hu p3
    let p5 := fun hu => cl394 hu p4 p2
    let p6 := fun hu => cl368 a1 hu
    let p7 := of_not_ne (fun hu => cl126 hu p6 a0)
    let p8 := fun hu => cl286 hu p7
    let p9 := fun hu => cl419 hu a1 a2 a3 a4 a5
    let p10 := of_not_ne (fun hu => cl54 p8 hu p9)
    let p11 := fun hu => cl167 hu p10
    let p12 := fun hu => cl387 hu
    let p13 := fun hu => cl371 a1 hu
    let p14 := of_not_ne (fun hu => cl134 p12 p13 hu)
    let p15 := fun hu => cl177 hu p14
    let p16 := of_not_ne (fun hu => cl6 hu p11 p15)
    let p17 := fun hu => cl323 hu a4
    let p18 := of_not_ne (fun hu => cl405 hu p5 p16 p17)
    let p19 := fun hu => cl301 p18 hu
    let p20 := of_not_ne (fun hu => cl90 p19 hu p5)
    let p21 := fun hu => cl335 hu p20
    let p22 := fun hu => cl295 p18 hu
    let p23 := fun hu => cl314 hu a4
    let p24 := of_not_ne (fun hu => cl66 p22 p23 hu)
    let p25 := fun hu => cl309 p24 hu
    cl82 p2 p21 p25
  have cl421 : col 15 = 0 → col 20 ≠ 0 → col 13 ≠ 2 → col 1 ≠ 2 → col 26 ≠ 1 → col 16 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl375 hu a6
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl278 hu p2
    let p4 := fun hu => cl301 a0 hu
    let p5 := fun hu => cl295 a0 hu
    let p6 := of_not_ne (fun hu => cl66 p5 a5 hu)
    let p7 := fun hu => cl309 p6 hu
    let p8 := of_not_ne (fun hu => cl82 a1 hu p7)
    let p9 := fun hu => cl335 p8 hu
    let p10 := of_not_ne (fun hu => cl90 p4 p9 hu)
    let p11 := of_not_ne (fun hu => cl394 p10 hu a1)
    let p12 := fun hu => cl261 p11 hu
    let p13 := fun hu => cl407 hu p12 a4
    let p14 := of_not_ne (fun hu => cl50 hu p3 p13)
    let p15 := fun hu => cl321 hu a6
    let p16 := of_not_ne (fun hu => cl408 p14 a4 hu p15)
    let p17 := fun hu => cl163 hu p16
    let p18 := of_not_ne (fun hu => cl6 p17 hu a3)
    let p19 := fun hu => cl167 p18 hu
    let p20 := of_not_ne (fun hu => cl54 hu p19 a2)
    let p21 := fun hu => cl280 p20 hu
    let p22 := fun hu => cl390 hu
    let p23 := fun hu => cl304 a0 hu
    let p24 := fun hu => cl173 p18 hu
    let p25 := of_not_ne (fun hu => cl118 p23 p24 hu)
    let p26 := fun hu => cl294 hu p25
    cl58 p21 p22 p26
  have cl422 : col 22 = 2 → col 15 ≠ 0 → col 20 ≠ 0 → col 13 ≠ 2 → col 1 ≠ 2 → col 26 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl375 hu a6
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl278 hu p2
    let p4 := of_not_ne (fun hu => cl394 a0 hu a2)
    let p5 := fun hu => cl261 p4 hu
    let p6 := fun hu => cl407 hu p5 a5
    let p7 := of_not_ne (fun hu => cl50 hu p3 p6)
    let p8 := fun hu => cl321 hu a6
    let p9 := of_not_ne (fun hu => cl408 p7 a5 hu p8)
    let p10 := fun hu => cl163 hu p9
    let p11 := of_not_ne (fun hu => cl6 p10 hu a4)
    let p12 := fun hu => cl390 hu
    let p13 := fun hu => cl389 hu
    let p14 := fun hu => cl264 hu a0
    let p15 := of_not_ne (fun hu => cl46 hu p13 p14)
    let p16 := fun hu => cl268 p15 hu
    let p17 := fun hu => cl303 hu a0
    let p18 := of_not_ne (fun hu => cl62 a1 hu p17)
    let p19 := fun hu => cl305 p18 hu
    let p20 := of_not_ne (fun hu => cl118 p16 p19 hu)
    let p21 := fun hu => cl294 hu p20
    let p22 := of_not_ne (fun hu => cl58 hu p12 p21)
    let p23 := fun hu => cl280 hu p22
    let p24 := of_not_ne (fun hu => cl54 p23 hu a3)
    cl167 p11 p24
  have cl423 : col 2 = 0 → col 5 ≠ 2 → col 13 ≠ 2 → col 1 ≠ 2 → col 26 ≠ 1 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl384 hu
    let p1 := fun hu => cl391 hu
    let p2 := fun hu => cl385 hu
    let p3 := fun hu => cl184 a0 hu
    let p4 := fun hu => cl178 a0 hu
    let p5 := fun hu => cl314 hu a5
    let p6 := fun hu => cl421 hu p4 a2 a3 a4 p5 a6
    let p7 := fun hu => cl422 hu p6 p4 a2 a3 a4 a6
    let p8 := fun hu => cl323 hu a5
    let p9 := fun hu => cl405 p6 p7 hu p8
    let p10 := of_not_ne (fun hu => cl6 p9 hu a3)
    let p11 := fun hu => cl164 p10 hu
    let p12 := of_not_ne (fun hu => cl22 hu p11 a1)
    let p13 := fun hu => cl211 p12 hu
    let p14 := of_not_ne (fun hu => cl106 p13 a4 hu)
    let p15 := fun hu => cl357 p14 hu
    let p16 := of_not_ne (fun hu => cl130 p3 hu p15)
    let p17 := fun hu => cl236 hu p16
    let p18 := of_not_ne (fun hu => cl30 p2 p17 hu)
    let p19 := fun hu => cl234 p18 hu
    let p20 := of_not_ne (fun hu => cl86 hu p1 p19)
    let p21 := fun hu => cl256 hu p20
    let p22 := fun hu => cl260 hu p16
    let p23 := of_not_ne (fun hu => cl42 p21 p22 hu)
    let p24 := fun hu => cl201 hu p23
    let p25 := of_not_ne (fun hu => cl18 hu p0 p24)
    let p26 := fun hu => cl202 p25 hu
    let p27 := fun hu => cl255 p23 hu
    let p28 := of_not_ne (fun hu => cl82 p4 hu p27)
    let p29 := fun hu => cl335 p28 hu
    cl90 p26 p29 p7
  have cl424 : col 30 ≠ 0 → col 19 = 0 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl385 hu
    let p1 := fun hu => cl388 hu
    let p2 := fun hu => cl375 hu a3
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl278 hu p3
    let p5 := of_not_ne (fun hu => cl418 hu a1 a2 a3)
    let p6 := fun hu => cl222 p5 hu
    let p7 := of_not_ne (fun hu => cl122 a0 hu p6)
    let p8 := fun hu => cl328 a1 hu
    let p9 := fun hu => cl403 hu a2 a3
    let p10 := of_not_ne (fun hu => cl142 p8 hu p9)
    let p11 := fun hu => cl188 hu p10
    let p12 := of_not_ne (fun hu => cl420 hu p7 a0 p11 a2 a3)
    let p13 := fun hu => cl216 hu p12
    let p14 := fun hu => cl419 hu p7 a0 p11 a2 a3
    let p15 := fun hu => cl387 hu
    let p16 := fun hu => cl371 p7 hu
    let p17 := of_not_ne (fun hu => cl134 p15 p16 hu)
    let p18 := fun hu => cl177 hu p17
    let p19 := fun hu => cl353 hu p7
    let p20 := fun hu => cl423 hu p13 p14 p18 p19 a2 a3
    let p21 := of_not_ne (fun hu => cl10 p20 p11 hu)
    let p22 := fun hu => cl186 p21 hu
    let p23 := fun hu => cl407 hu p22 p19
    let p24 := of_not_ne (fun hu => cl50 hu p4 p23)
    let p25 := fun hu => cl321 hu a3
    let p26 := of_not_ne (fun hu => cl408 p24 p19 hu p25)
    let p27 := fun hu => cl163 hu p26
    let p28 := of_not_ne (fun hu => cl6 p27 hu p18)
    let p29 := fun hu => cl173 p28 hu
    let p30 := fun hu => cl167 p28 hu
    let p31 := of_not_ne (fun hu => cl54 hu p30 p14)
    let p32 := fun hu => cl280 p31 hu
    let p33 := fun hu => cl390 hu
    let p34 := of_not_ne (fun hu => cl58 p32 p33 hu)
    let p35 := fun hu => cl294 p34 hu
    let p36 := of_not_ne (fun hu => cl118 hu p29 p35)
    let p37 := fun hu => cl314 hu a2
    let p38 := fun hu => cl412 hu p36 p37
    let p39 := fun hu => cl180 p21 hu
    let p40 := of_not_ne (fun hu => cl82 p38 hu p39)
    let p41 := fun hu => cl254 hu p40
    let p42 := fun hu => cl335 p40 hu
    let p43 := fun hu => cl304 hu p36
    let p44 := fun hu => cl422 hu p43 p38 p14 p18 p19 a3
    let p45 := of_not_ne (fun hu => cl90 hu p42 p44)
    let p46 := fun hu => cl202 hu p45
    let p47 := fun hu => cl384 hu
    let p48 := of_not_ne (fun hu => cl18 p46 p47 hu)
    let p49 := fun hu => cl201 p48 hu
    let p50 := of_not_ne (fun hu => cl42 hu p41 p49)
    let p51 := fun hu => cl259 p50 hu
    let p52 := of_not_ne (fun hu => cl130 p51 hu p22)
    let p53 := fun hu => cl236 hu p52
    let p54 := fun hu => cl256 p50 hu
    let p55 := fun hu => cl391 hu
    let p56 := of_not_ne (fun hu => cl86 p54 p55 hu)
    let p57 := fun hu => cl234 hu p56
    cl30 p0 p53 p57
  have cl425 : col 10 = 0 → col 32 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl385 hu
    let p1 := fun hu => cl259 a0 hu
    let p2 := of_not_ne (fun hu => cl130 p1 hu a1)
    let p3 := fun hu => cl236 hu p2
    let p4 := fun hu => cl256 a0 hu
    let p5 := fun hu => cl391 hu
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl234 hu p6
    cl30 p0 p3 p7
  have cl426 : col 20 = 0 → col 22 ≠ 2 → col 15 ≠ 0 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl334 a0 hu
    let p1 := of_not_ne (fun hu => cl90 p0 hu a1)
    let p2 := fun hu => cl302 hu p1
    let p3 := fun hu => cl307 hu a0
    let p4 := of_not_ne (fun hu => cl66 p3 a3 hu)
    let p5 := fun hu => cl297 hu p4
    cl62 a2 p2 p5
  have cl427 : col 22 ≠ 2 → col 15 ≠ 0 → col 2 = 2 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl426 hu a0 a1 a3
    let p1 := fun hu => cl180 a2 hu
    let p2 := of_not_ne (fun hu => cl82 p0 hu p1)
    let p3 := fun hu => cl335 p2 hu
    let p4 := of_not_ne (fun hu => cl90 hu p3 a0)
    let p5 := fun hu => cl202 hu p4
    let p6 := fun hu => cl384 hu
    let p7 := fun hu => cl186 a2 hu
    let p8 := fun hu => cl425 hu p7
    let p9 := fun hu => cl254 hu p2
    let p10 := of_not_ne (fun hu => cl42 p8 p9 hu)
    let p11 := fun hu => cl201 hu p10
    cl18 p5 p6 p11
  have cl428 : col 29 = 2 → col 13 ≠ 2 → col 32 ≠ 2 → col 31 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl294 hu a0
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl280 hu p2
    let p4 := of_not_ne (fun hu => cl54 p3 hu a1)
    let p5 := fun hu => cl167 hu p4
    let p6 := fun hu => cl174 hu a0
    let p7 := of_not_ne (fun hu => cl6 hu p5 p6)
    let p8 := fun hu => cl163 p7 hu
    let p9 := fun hu => cl287 p4 hu
    let p10 := of_not_ne (fun hu => cl126 a3 p9 hu)
    let p11 := fun hu => cl216 hu p10
    let p12 := of_not_ne (fun hu => cl22 p8 hu p11)
    let p13 := fun hu => cl212 p12 hu
    let p14 := fun hu => cl321 hu a4
    let p15 := fun hu => cl408 hu p13 p8 p14
    let p16 := fun hu => cl388 hu
    let p17 := fun hu => cl375 hu a4
    let p18 := of_not_ne (fun hu => cl138 p16 hu p17)
    let p19 := fun hu => cl278 hu p18
    let p20 := fun hu => cl407 hu a2 p13
    cl50 p15 p19 p20
  have cl429 : col 1 = 0 → col 13 ≠ 2 → col 32 ≠ 2 → col 31 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl163 a0 hu
    let p1 := fun hu => cl166 a0 hu
    let p2 := of_not_ne (fun hu => cl54 p1 hu a1)
    let p3 := fun hu => cl287 p2 hu
    let p4 := of_not_ne (fun hu => cl126 a3 p3 hu)
    let p5 := fun hu => cl216 hu p4
    let p6 := of_not_ne (fun hu => cl22 p0 hu p5)
    let p7 := fun hu => cl212 p6 hu
    let p8 := fun hu => cl321 hu a4
    let p9 := fun hu => cl408 hu p7 p0 p8
    let p10 := fun hu => cl388 hu
    let p11 := fun hu => cl375 hu a4
    let p12 := of_not_ne (fun hu => cl138 p10 hu p11)
    let p13 := fun hu => cl278 hu p12
    let p14 := fun hu => cl407 hu a2 p7
    cl50 p9 p13 p14
  have cl430 : col 29 = 0 → col 2 = 2 → col 16 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl268 hu a0
    let p1 := fun hu => cl389 hu
    let p2 := of_not_ne (fun hu => cl46 p0 p1 hu)
    let p3 := fun hu => cl304 hu a0
    let p4 := of_not_ne (fun hu => cl427 hu p3 a1 a2)
    cl264 p2 p4
  have cl431 : col 13 ≠ 2 → col 19 = 0 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl323 hu a2
    let p1 := of_not_ne (fun hu => cl424 hu a1 a2 a3)
    let p2 := fun hu => cl181 hu p1
    let p3 := fun hu => cl328 a1 hu
    let p4 := fun hu => cl403 hu a2 a3
    let p5 := of_not_ne (fun hu => cl142 p3 hu p4)
    let p6 := fun hu => cl188 hu p5
    let p7 := of_not_ne (fun hu => cl10 p2 p6 hu)
    let p8 := fun hu => cl186 p7 hu
    let p9 := fun hu => cl367 p1 hu
    let p10 := fun hu => cl429 hu a0 p8 p9 a3
    let p11 := fun hu => cl314 hu a2
    let p12 := fun hu => cl430 hu p7 p11
    let p13 := fun hu => cl428 hu a0 p8 p9 a3
    let p14 := of_not_ne (fun hu => cl118 p12 hu p13)
    let p15 := fun hu => cl173 hu p14
    let p16 := of_not_ne (fun hu => cl6 p10 p15 hu)
    let p17 := fun hu => cl171 p16 hu
    let p18 := of_not_ne (fun hu => cl74 hu p0 p17)
    let p19 := fun hu => cl298 hu p18
    let p20 := fun hu => cl305 hu p14
    let p21 := of_not_ne (fun hu => cl62 p19 p20 hu)
    let p22 := of_not_ne (fun hu => cl427 hu p19 p7 p11)
    cl303 p21 p22
  have cl432 : col 19 = 0 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl392 hu
    let p1 := of_not_ne (fun hu => cl431 hu a0 a1 a2)
    let p2 := fun hu => cl285 p1 hu
    let p3 := of_not_ne (fun hu => cl94 hu p0 p2)
    let p4 := fun hu => cl340 p3 hu
    let p5 := of_not_ne (fun hu => cl424 hu a0 a1 a2)
    let p6 := fun hu => cl367 p5 hu
    let p7 := fun hu => cl288 p1 hu
    let p8 := of_not_ne (fun hu => cl126 p6 hu p7)
    let p9 := fun hu => cl347 hu p8
    let p10 := of_not_ne (fun hu => cl418 hu a0 a1 a2)
    let p11 := fun hu => cl219 p10 hu
    cl98 p4 p9 p11
  have cl433 : col 31 = 1 → col 13 = 2 → col 3 ≠ 2 → col 35 ≠ 2 → col 36 = 1 → col 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl386 hu
    let p1 := fun hu => cl392 hu
    let p2 := fun hu => cl285 a1 hu
    let p3 := of_not_ne (fun hu => cl94 hu p1 p2)
    let p4 := fun hu => cl340 p3 hu
    let p5 := fun hu => cl347 hu a0
    let p6 := of_not_ne (fun hu => cl98 p4 p5 hu)
    let p7 := fun hu => cl240 hu p6
    let p8 := of_not_ne (fun hu => cl34 hu p0 p7)
    let p9 := fun hu => cl193 hu p8
    let p10 := of_not_ne (fun hu => cl14 p9 hu a2)
    let p11 := fun hu => cl191 p10 hu
    let p12 := fun hu => cl219 hu p6
    let p13 := of_not_ne (fun hu => cl26 hu p11 p12)
    let p14 := fun hu => cl220 p13 hu
    let p15 := fun hu => cl368 hu a0
    let p16 := of_not_ne (fun hu => cl122 p14 p15 hu)
    let p17 := fun hu => cl223 p13 hu
    let p18 := of_not_ne (fun hu => cl142 p17 hu a3)
    let p19 := fun hu => cl188 hu p18
    let p20 := fun hu => cl406 p16 hu p19 a4 a5
    let p21 := fun hu => cl168 hu a1
    let p22 := of_not_ne (fun hu => cl6 p20 hu p21)
    let p23 := fun hu => cl387 hu
    let p24 := fun hu => cl372 p16 hu
    let p25 := of_not_ne (fun hu => cl134 p23 hu p24)
    cl176 p22 p25
  have cl434 : col 2 ≠ 1 → col 13 = 2 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl432 hu a2 a3
    let p1 := fun hu => cl332 hu a2
    let p2 := of_not_ne (fun hu => cl78 p0 p1 hu)
    let p3 := fun hu => cl198 hu p2
    let p4 := fun hu => cl403 hu a2 a3
    let p5 := fun hu => cl388 hu
    let p6 := fun hu => cl375 hu a3
    let p7 := of_not_ne (fun hu => cl138 p5 hu p6)
    let p8 := fun hu => cl278 hu p7
    let p9 := fun hu => cl433 hu a1 p3 p4 a2 p8
    let p10 := fun hu => cl288 a1 hu
    let p11 := of_not_ne (fun hu => cl126 hu p9 p10)
    let p12 := fun hu => cl367 hu p11
    let p13 := fun hu => cl419 a1 hu p12 a0 a2 a3
    let p14 := of_not_ne (fun hu => cl122 p12 p13 hu)
    let p15 := fun hu => cl406 p14 hu a0 a2 p8
    let p16 := fun hu => cl168 hu a1
    let p17 := of_not_ne (fun hu => cl6 p15 hu p16)
    let p18 := fun hu => cl387 hu
    let p19 := fun hu => cl372 p14 hu
    let p20 := of_not_ne (fun hu => cl134 p18 hu p19)
    cl176 p17 p20
  have cl435 : col 6 = 1 → col 24 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl191 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu p0 a2)
    let p2 := fun hu => cl193 p1 hu
    let p3 := fun hu => cl386 hu
    let p4 := fun hu => cl218 a0 hu
    let p5 := of_not_ne (fun hu => cl98 a1 p4 hu)
    let p6 := fun hu => cl240 hu p5
    cl34 p2 p3 p6
  have cl436 : col 13 = 2 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl434 hu a0 a1 a2)
    let p1 := fun hu => cl188 p0 hu
    let p2 := fun hu => cl403 hu a1 a2
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl223 hu p3
    let p5 := fun hu => cl392 hu
    let p6 := fun hu => cl285 a0 hu
    let p7 := of_not_ne (fun hu => cl94 hu p5 p6)
    let p8 := fun hu => cl340 p7 hu
    let p9 := fun hu => cl432 hu a1 a2
    let p10 := fun hu => cl332 hu a1
    let p11 := of_not_ne (fun hu => cl78 p9 p10 hu)
    let p12 := fun hu => cl198 hu p11
    let p13 := fun hu => cl435 hu p8 p12
    let p14 := of_not_ne (fun hu => cl26 p4 p13 hu)
    let p15 := fun hu => cl388 hu
    let p16 := fun hu => cl375 hu a2
    let p17 := of_not_ne (fun hu => cl138 p15 hu p16)
    let p18 := fun hu => cl278 hu p17
    let p19 := fun hu => cl433 hu a0 p12 p2 a1 p18
    let p20 := fun hu => cl288 a0 hu
    let p21 := of_not_ne (fun hu => cl126 hu p19 p20)
    let p22 := fun hu => cl367 hu p21
    let p23 := fun hu => cl182 p0 hu
    let p24 := of_not_ne (fun hu => cl122 p22 p23 hu)
    cl222 p14 p24
  have cl437 : col 1 = 0 → col 2 ≠ 1 → col 1 ≠ 2 → col 30 ≠ 0 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl375 hu a5
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl278 hu p2
    let p4 := fun hu => cl406 hu a0 a1 a4 p3
    let p5 := of_not_ne (fun hu => cl122 a3 hu p4)
    let p6 := of_not_ne (fun hu => cl420 hu p5 a3 a1 a4 a5)
    let p7 := fun hu => cl216 hu p6
    let p8 := fun hu => cl436 hu a4 a5
    let p9 := fun hu => cl353 hu p5
    let p10 := fun hu => cl423 hu p7 p8 a2 p9 a4 a5
    let p11 := of_not_ne (fun hu => cl10 p10 a1 hu)
    let p12 := fun hu => cl163 a0 hu
    let p13 := fun hu => cl321 hu a5
    let p14 := fun hu => cl408 hu p9 p12 p13
    let p15 := of_not_ne (fun hu => cl50 p14 p3 hu)
    let p16 := of_not_ne (fun hu => cl407 p15 hu p9)
    cl186 p11 p16
  have cl438 : col 6 = 0 → col 6 ≠ 2 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl223 a0 hu
    let p1 := fun hu => cl403 hu a2 a3
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl188 hu p2
    let p4 := fun hu => cl220 a0 hu
    let p5 := fun hu => cl190 hu a0
    let p6 := fun hu => cl323 hu a2
    let p7 := fun hu => cl321 hu a3
    let p8 := fun hu => cl404 hu p4 a1 p5 p6 p7
    let p9 := fun hu => cl437 hu p3 p8 p4 a2 a3
    let p10 := of_not_ne (fun hu => cl6 p9 hu p8)
    let p11 := fun hu => cl173 p10 hu
    let p12 := fun hu => cl167 p10 hu
    let p13 := fun hu => cl436 hu a2 a3
    let p14 := of_not_ne (fun hu => cl54 hu p12 p13)
    let p15 := fun hu => cl280 p14 hu
    let p16 := fun hu => cl390 hu
    let p17 := of_not_ne (fun hu => cl58 p15 p16 hu)
    let p18 := fun hu => cl294 p17 hu
    let p19 := of_not_ne (fun hu => cl118 hu p11 p18)
    let p20 := fun hu => cl304 hu p19
    let p21 := fun hu => cl314 hu a2
    let p22 := fun hu => cl412 hu p19 p21
    let p23 := fun hu => cl387 hu
    let p24 := fun hu => cl176 p10 hu
    let p25 := of_not_ne (fun hu => cl134 p23 p24 hu)
    let p26 := fun hu => cl372 hu p25
    let p27 := of_not_ne (fun hu => cl122 p4 hu p26)
    let p28 := fun hu => cl353 hu p27
    let p29 := fun hu => cl422 hu p20 p22 p13 p8 p28 a3
    let p30 := fun hu => cl286 p14 hu
    let p31 := fun hu => cl402 hu p13 p5 a1
    let p32 := of_not_ne (fun hu => cl126 p30 p31 hu)
    let p33 := fun hu => cl216 hu p32
    let p34 := fun hu => cl423 hu p33 p13 p8 p28 a2 a3
    let p35 := of_not_ne (fun hu => cl10 p34 p3 hu)
    cl427 p29 p20 p35 p21
  have cl439 : col 30 = 2 → col 20 ≠ 2 → col 15 ≠ 2 → col 2 ≠ 0 → col 31 ≠ 0 → col 13 ≠ 2 → col 18 ≠ 1 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl369 a0 hu
    let p1 := of_not_ne (fun hu => cl126 a4 hu p0)
    let p2 := fun hu => cl287 hu p1
    let p3 := of_not_ne (fun hu => cl54 hu p2 a5)
    let p4 := fun hu => cl166 hu p3
    let p5 := fun hu => cl387 hu
    let p6 := fun hu => cl372 a0 hu
    let p7 := of_not_ne (fun hu => cl134 p5 hu p6)
    let p8 := fun hu => cl176 hu p7
    let p9 := of_not_ne (fun hu => cl6 p4 p8 hu)
    let p10 := fun hu => cl171 p9 hu
    let p11 := of_not_ne (fun hu => cl74 hu a6 p10)
    let p12 := fun hu => cl298 hu p11
    let p13 := fun hu => cl183 hu a0
    let p14 := of_not_ne (fun hu => cl10 a3 hu p13)
    let p15 := fun hu => cl179 p14 hu
    let p16 := of_not_ne (fun hu => cl82 hu p15 a1)
    let p17 := fun hu => cl412 p16 hu a7
    let p18 := fun hu => cl174 p9 hu
    let p19 := of_not_ne (fun hu => cl118 p17 hu p18)
    let p20 := fun hu => cl305 hu p19
    cl62 p12 p20 a2
  have cl440 : col 13 = 0 → col 29 ≠ 0 → col 15 ≠ 2 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := fun hu => cl390 hu
    let p2 := of_not_ne (fun hu => cl58 p0 p1 hu)
    let p3 := fun hu => cl294 p2 hu
    let p4 := of_not_ne (fun hu => cl118 a1 hu p3)
    let p5 := fun hu => cl305 hu p4
    let p6 := of_not_ne (fun hu => cl62 hu p5 a2)
    let p7 := fun hu => cl298 p6 hu
    let p8 := fun hu => cl166 hu a0
    let p9 := fun hu => cl173 hu p4
    let p10 := of_not_ne (fun hu => cl6 p8 p9 hu)
    let p11 := fun hu => cl171 p10 hu
    cl74 p7 a3 p11
  have cl441 : col 1 = 2 → col 29 ≠ 0 → col 15 ≠ 2 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl171 a0 hu
    let p1 := of_not_ne (fun hu => cl74 hu a3 p0)
    let p2 := fun hu => cl298 hu p1
    let p3 := fun hu => cl174 a0 hu
    let p4 := of_not_ne (fun hu => cl118 a1 hu p3)
    let p5 := fun hu => cl305 hu p4
    cl62 p2 p5 a2
  have cl442 : col 29 ≠ 0 → col 6 = 1 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl221 a1 hu
    let p1 := fun hu => cl224 a1 hu
    let p2 := fun hu => cl403 hu a2 a3
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl310 hu p3
    let p5 := fun hu => cl314 hu a2
    let p6 := of_not_ne (fun hu => cl66 p4 p5 hu)
    let p7 := fun hu => cl309 p6 hu
    let p8 := fun hu => cl297 hu p6
    let p9 := fun hu => cl187 hu p3
    let p10 := fun hu => cl432 hu a2 a3
    let p11 := fun hu => cl332 hu a2
    let p12 := of_not_ne (fun hu => cl78 p10 p11 hu)
    let p13 := fun hu => cl198 hu p12
    let p14 := of_not_ne (fun hu => cl435 a1 hu p13)
    let p15 := fun hu => cl346 p14 hu
    let p16 := fun hu => cl436 hu a2 a3
    let p17 := fun hu => cl323 hu a2
    let p18 := fun hu => cl439 hu p7 p8 p9 p15 p16 p17 p5
    let p19 := of_not_ne (fun hu => cl122 hu p0 p18)
    let p20 := fun hu => cl352 hu p19
    let p21 := fun hu => cl440 hu a0 p8 p17
    let p22 := of_not_ne (fun hu => cl54 p21 hu p16)
    let p23 := fun hu => cl167 hu p22
    let p24 := fun hu => cl441 hu a0 p8 p17
    let p25 := of_not_ne (fun hu => cl6 hu p23 p24)
    let p26 := fun hu => cl163 p25 hu
    let p27 := fun hu => cl287 p22 hu
    let p28 := of_not_ne (fun hu => cl126 p15 p27 hu)
    let p29 := fun hu => cl216 hu p28
    let p30 := of_not_ne (fun hu => cl22 p26 hu p29)
    let p31 := fun hu => cl212 p30 hu
    let p32 := of_not_ne (fun hu => cl429 p25 p16 hu p15 a3)
    let p33 := fun hu => cl357 hu p32
    cl106 p20 p31 p33
  have cl443 : col 6 = 1 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl442 hu a0 a1 a2)
    let p1 := fun hu => cl314 hu a1
    let p2 := fun hu => cl412 hu p0 p1
    let p3 := fun hu => cl224 a0 hu
    let p4 := fun hu => cl403 hu a1 a2
    let p5 := of_not_ne (fun hu => cl142 hu p3 p4)
    let p6 := fun hu => cl187 hu p5
    let p7 := fun hu => cl430 p0 hu p1
    let p8 := of_not_ne (fun hu => cl10 p6 hu p7)
    let p9 := fun hu => cl179 p8 hu
    let p10 := fun hu => cl310 hu p5
    let p11 := of_not_ne (fun hu => cl66 p10 p1 hu)
    let p12 := fun hu => cl309 p11 hu
    cl82 p2 p9 p12
  have cl444 : col 6 ≠ 2 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl438 hu a0 a1 a2
    let p1 := fun hu => cl443 hu a1 a2
    cl26 p0 p1 a0
  have cl445 : col 2 ≠ 1 → col 2 ≠ 2 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl10 hu a0 a1)
    let p1 := fun hu => cl181 p0 hu
    let p2 := of_not_ne (fun hu => cl444 hu a2 a3)
    let p3 := fun hu => cl222 p2 hu
    let p4 := of_not_ne (fun hu => cl122 p1 hu p3)
    let p5 := of_not_ne (fun hu => cl420 hu p4 p1 a0 a2 a3)
    let p6 := fun hu => cl216 hu p5
    let p7 := fun hu => cl436 hu a2 a3
    let p8 := fun hu => cl387 hu
    let p9 := fun hu => cl371 p4 hu
    let p10 := of_not_ne (fun hu => cl134 p8 p9 hu)
    let p11 := fun hu => cl177 hu p10
    let p12 := fun hu => cl353 hu p4
    cl423 p0 p6 p7 p11 p12 a2 a3
  have cl446 : col 29 = 0 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl314 hu a1
    let p1 := fun hu => cl430 a0 hu p0
    let p2 := of_not_ne (fun hu => cl445 hu p1 a1 a2)
    let p3 := fun hu => cl188 p2 hu
    let p4 := fun hu => cl403 hu a1 a2
    let p5 := of_not_ne (fun hu => cl142 hu p3 p4)
    let p6 := fun hu => cl310 hu p5
    let p7 := fun hu => cl412 hu a0 p0
    let p8 := fun hu => cl179 p2 hu
    let p9 := of_not_ne (fun hu => cl82 p7 p8 hu)
    let p10 := fun hu => cl309 hu p9
    cl66 p6 p0 p10
  have cl447 : col 2 = 1 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl182 a0 hu
    let p1 := of_not_ne (fun hu => cl444 hu a1 a2)
    let p2 := fun hu => cl222 p1 hu
    let p3 := of_not_ne (fun hu => cl122 hu p0 p2)
    let p4 := fun hu => cl352 hu p3
    let p5 := fun hu => cl446 hu a1 a2
    let p6 := fun hu => cl188 a0 hu
    let p7 := fun hu => cl403 hu a1 a2
    let p8 := of_not_ne (fun hu => cl142 hu p6 p7)
    let p9 := fun hu => cl310 hu p8
    let p10 := fun hu => cl314 hu a1
    let p11 := of_not_ne (fun hu => cl66 p9 p10 hu)
    let p12 := fun hu => cl297 hu p11
    let p13 := fun hu => cl323 hu a1
    let p14 := fun hu => cl440 hu p5 p12 p13
    let p15 := fun hu => cl436 hu a1 a2
    let p16 := of_not_ne (fun hu => cl54 p14 hu p15)
    let p17 := fun hu => cl167 hu p16
    let p18 := fun hu => cl441 hu p5 p12 p13
    let p19 := of_not_ne (fun hu => cl6 hu p17 p18)
    let p20 := fun hu => cl163 p19 hu
    let p21 := fun hu => cl367 p3 hu
    let p22 := fun hu => cl287 p16 hu
    let p23 := of_not_ne (fun hu => cl126 p21 p22 hu)
    let p24 := fun hu => cl216 hu p23
    let p25 := of_not_ne (fun hu => cl22 p20 hu p24)
    let p26 := fun hu => cl212 p25 hu
    let p27 := of_not_ne (fun hu => cl429 p19 p15 hu p21 a2)
    let p28 := fun hu => cl357 hu p27
    cl106 p4 p26 p28
  have cl448 : col 15 ≠ 2 → col 36 = 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl446 hu a1 a2
    let p1 := fun hu => cl323 hu a1
    let p2 := fun hu => cl440 hu p0 a0 p1
    let p3 := fun hu => cl436 hu a1 a2
    let p4 := of_not_ne (fun hu => cl54 p2 hu p3)
    let p5 := fun hu => cl167 hu p4
    let p6 := fun hu => cl441 hu p0 a0 p1
    let p7 := of_not_ne (fun hu => cl6 hu p5 p6)
    let p8 := fun hu => cl447 hu a1 a2
    let p9 := of_not_ne (fun hu => cl437 p7 p8 p6 hu a1 a2)
    let p10 := of_not_ne (fun hu => cl445 p8 hu a1 a2)
    let p11 := fun hu => cl186 p10 hu
    let p12 := of_not_ne (fun hu => cl429 p7 p3 p11 hu a2)
    cl367 p9 p12
  have cl449 : col 36 = 1 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl447 hu a0 a1
    let p1 := of_not_ne (fun hu => cl448 hu a0 a1)
    let p2 := fun hu => cl303 p1 hu
    let p3 := fun hu => cl64 hu p1
    let p4 := fun hu => cl314 hu a0
    let p5 := fun hu => cl427 p2 p3 hu p4
    cl445 p0 p5 a0 a1
  have cl450 : col 3 = 2 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl449 hu a1
    let p1 := fun hu => cl378 hu a1
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl331 hu p2
    let p4 := fun hu => cl198 a0 hu
    let p5 := of_not_ne (fun hu => cl78 p3 hu p4)
    let p6 := fun hu => cl383 hu
    let p7 := fun hu => cl156 hu a0
    let p8 := of_not_ne (fun hu => cl2 hu p6 p7)
    let p9 := fun hu => cl160 p8 hu
    let p10 := fun hu => cl363 hu a1
    let p11 := of_not_ne (fun hu => cl110 p9 hu p10)
    cl326 p5 p11
  have cl451 : col 32 ≠ 2 → col 24 = 0 → col 18 = 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl317 hu a2
    let p1 := fun hu => cl321 hu a3
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl208 hu p2
    let p4 := fun hu => cl340 hu a1
    let p5 := fun hu => cl392 hu
    let p6 := of_not_ne (fun hu => cl94 p4 p5 hu)
    let p7 := fun hu => cl285 hu p6
    let p8 := fun hu => cl346 a1 hu
    let p9 := fun hu => cl429 hu p7 a0 p8 a3
    let p10 := fun hu => cl170 hu a2
    let p11 := of_not_ne (fun hu => cl6 p9 p10 hu)
    let p12 := fun hu => cl165 p11 hu
    let p13 := of_not_ne (fun hu => cl22 p3 hu p12)
    let p14 := fun hu => cl271 hu p2
    let p15 := fun hu => cl388 hu
    let p16 := fun hu => cl375 hu a3
    let p17 := of_not_ne (fun hu => cl138 p15 hu p16)
    let p18 := fun hu => cl278 hu p17
    let p19 := of_not_ne (fun hu => cl50 p14 p18 hu)
    let p20 := of_not_ne (fun hu => cl407 p19 a0 hu)
    cl212 p13 p20
  have cl452 : col 6 = 1 → col 18 = 1 → col 2 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl450 hu a3
    let p1 := of_not_ne (fun hu => cl435 a0 hu p0)
    let p2 := fun hu => cl346 p1 hu
    let p3 := of_not_ne (fun hu => cl451 hu p1 a1 a3)
    let p4 := fun hu => cl186 hu p3
    let p5 := of_not_ne (fun hu => cl10 hu a2 p4)
    let p6 := fun hu => cl181 p5 hu
    let p7 := fun hu => cl221 a0 hu
    let p8 := of_not_ne (fun hu => cl122 p6 p7 hu)
    let p9 := fun hu => cl369 p8 hu
    let p10 := of_not_ne (fun hu => cl126 p2 hu p9)
    let p11 := fun hu => cl287 hu p10
    let p12 := fun hu => cl340 hu p1
    let p13 := fun hu => cl392 hu
    let p14 := of_not_ne (fun hu => cl94 p12 p13 hu)
    let p15 := fun hu => cl285 hu p14
    let p16 := of_not_ne (fun hu => cl54 hu p11 p15)
    let p17 := fun hu => cl166 hu p16
    let p18 := fun hu => cl170 hu a1
    let p19 := fun hu => cl317 hu a1
    let p20 := fun hu => cl321 hu a3
    let p21 := of_not_ne (fun hu => cl70 hu p19 p20)
    let p22 := fun hu => cl208 hu p21
    let p23 := fun hu => cl215 hu p10
    let p24 := of_not_ne (fun hu => cl22 p22 p23 hu)
    let p25 := fun hu => cl165 hu p24
    cl6 p17 p18 p25
  have cl453 : col 24 = 0 → col 15 = 2 → col 2 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl449 hu a3
    let p1 := fun hu => cl378 hu a3
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl322 hu p2
    let p4 := fun hu => cl300 a1 hu
    let p5 := of_not_ne (fun hu => cl74 p3 hu p4)
    let p6 := of_not_ne (fun hu => cl451 hu a0 p5 a3)
    let p7 := fun hu => cl186 hu p6
    let p8 := of_not_ne (fun hu => cl10 hu a2 p7)
    let p9 := fun hu => cl313 hu p2
    let p10 := fun hu => cl297 a1 hu
    let p11 := of_not_ne (fun hu => cl66 p9 hu p10)
    let p12 := fun hu => cl311 p11 hu
    let p13 := fun hu => cl217 hu a0
    let p14 := fun hu => cl452 hu p5 a2 a3
    let p15 := of_not_ne (fun hu => cl26 p13 p14 hu)
    let p16 := fun hu => cl225 p15 hu
    let p17 := of_not_ne (fun hu => cl142 hu p12 p16)
    cl187 p8 p17
  have cl454 : col 35 = 2 → col 6 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl225 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a1 p0)
    let p2 := fun hu => cl190 hu p1
    let p3 := fun hu => cl450 hu a2
    let p4 := of_not_ne (fun hu => cl14 p2 hu p3)
    let p5 := fun hu => cl403 a0 hu a2
    let p6 := fun hu => cl378 hu a2
    let p7 := of_not_ne (fun hu => cl146 hu p5 p6)
    let p8 := fun hu => cl331 hu p7
    let p9 := fun hu => cl330 hu a0
    let p10 := of_not_ne (fun hu => cl78 p8 hu p9)
    cl197 p4 p10
  have cl455 : col 15 = 2 → col 2 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl449 hu a2
    let p1 := fun hu => cl378 hu a2
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl322 hu p2
    let p4 := fun hu => cl300 a0 hu
    let p5 := of_not_ne (fun hu => cl74 p3 hu p4)
    let p6 := fun hu => cl317 hu p5
    let p7 := fun hu => cl321 hu a2
    let p8 := of_not_ne (fun hu => cl70 hu p6 p7)
    let p9 := fun hu => cl271 hu p8
    let p10 := fun hu => cl388 hu
    let p11 := fun hu => cl375 hu a2
    let p12 := of_not_ne (fun hu => cl138 p10 hu p11)
    let p13 := fun hu => cl278 hu p12
    let p14 := of_not_ne (fun hu => cl50 p9 p13 hu)
    let p15 := fun hu => cl313 hu p2
    let p16 := fun hu => cl297 a0 hu
    let p17 := of_not_ne (fun hu => cl66 p15 hu p16)
    let p18 := fun hu => cl311 p17 hu
    let p19 := fun hu => cl453 hu a0 a1 a2
    let p20 := fun hu => cl450 hu a2
    let p21 := fun hu => cl435 hu p19 p20
    let p22 := fun hu => cl454 hu p21 a2
    let p23 := of_not_ne (fun hu => cl142 hu p18 p22)
    let p24 := fun hu => cl187 hu p23
    let p25 := of_not_ne (fun hu => cl10 p24 a1 hu)
    let p26 := fun hu => cl186 p25 hu
    let p27 := of_not_ne (fun hu => cl407 p14 p26 hu)
    let p28 := fun hu => cl353 p27 hu
    let p29 := fun hu => cl183 p25 hu
    let p30 := of_not_ne (fun hu => cl122 hu p28 p29)
    let p31 := fun hu => cl367 p30 hu
    let p32 := fun hu => cl223 hu p23
    let p33 := of_not_ne (fun hu => cl26 p32 p21 hu)
    let p34 := fun hu => cl219 p33 hu
    let p35 := of_not_ne (fun hu => cl98 p19 hu p34)
    let p36 := fun hu => cl347 p35 hu
    let p37 := fun hu => cl208 hu p8
    let p38 := fun hu => cl212 hu p27
    let p39 := of_not_ne (fun hu => cl22 p37 p38 hu)
    let p40 := fun hu => cl216 p39 hu
    cl126 p31 p36 p40
  have cl456 : col 35 = 0 → col 18 = 1 → col 6 ≠ 1 → col 2 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl317 hu a1
    let p1 := fun hu => cl321 hu a4
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl271 hu p2
    let p4 := fun hu => cl388 hu
    let p5 := fun hu => cl375 hu a4
    let p6 := of_not_ne (fun hu => cl138 p4 hu p5)
    let p7 := fun hu => cl278 hu p6
    let p8 := of_not_ne (fun hu => cl50 p3 p7 hu)
    let p9 := fun hu => cl187 hu a0
    let p10 := of_not_ne (fun hu => cl10 p9 a3 hu)
    let p11 := fun hu => cl186 p10 hu
    let p12 := of_not_ne (fun hu => cl407 p8 p11 hu)
    let p13 := fun hu => cl353 p12 hu
    let p14 := fun hu => cl183 p10 hu
    let p15 := of_not_ne (fun hu => cl122 hu p13 p14)
    let p16 := fun hu => cl367 p15 hu
    let p17 := fun hu => cl451 p11 hu a1 a4
    let p18 := fun hu => cl223 hu a0
    let p19 := of_not_ne (fun hu => cl26 p18 a2 hu)
    let p20 := fun hu => cl219 p19 hu
    let p21 := of_not_ne (fun hu => cl98 p17 hu p20)
    let p22 := fun hu => cl347 p21 hu
    let p23 := fun hu => cl208 hu p2
    let p24 := fun hu => cl212 hu p12
    let p25 := of_not_ne (fun hu => cl22 p23 p24 hu)
    let p26 := fun hu => cl216 p25 hu
    cl126 p16 p22 p26
  have cl457 : col 26 = 1 → col 31 ≠ 1 → col 30 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl353 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a2)
    let p2 := fun hu => cl367 p1 hu
    let p3 := fun hu => cl212 hu a0
    let p4 := of_not_ne (fun hu => cl22 a3 p3 hu)
    let p5 := fun hu => cl216 p4 hu
    cl126 p2 a1 p5
  have cl458 : col 32 = 2 → col 20 ≠ 2 → col 22 ≠ 0 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl186 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a3 p0)
    let p2 := fun hu => cl178 p1 hu
    let p3 := of_not_ne (fun hu => cl82 p2 hu a1)
    let p4 := fun hu => cl261 hu a0
    let p5 := fun hu => cl394 hu p4 p2
    let p6 := of_not_ne (fun hu => cl90 a2 hu p5)
    cl335 p3 p6
  have cl459 : col 6 = 2 → col 24 ≠ 0 → col 26 = 1 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl219 a0 hu
    let p1 := of_not_ne (fun hu => cl98 a1 hu p0)
    let p2 := fun hu => cl222 a0 hu
    let p3 := of_not_ne (fun hu => cl457 a2 hu p2 a3)
    cl347 p1 p3
  have cl460 : col 18 = 1 → col 6 ≠ 1 → col 2 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl385 hu
    let p1 := fun hu => cl317 hu a0
    let p2 := fun hu => cl321 hu a3
    let p3 := of_not_ne (fun hu => cl70 hu p1 p2)
    let p4 := fun hu => cl271 hu p3
    let p5 := fun hu => cl388 hu
    let p6 := fun hu => cl375 hu a3
    let p7 := of_not_ne (fun hu => cl138 p5 hu p6)
    let p8 := fun hu => cl278 hu p7
    let p9 := of_not_ne (fun hu => cl50 p4 p8 hu)
    let p10 := fun hu => cl231 hu p9
    let p11 := of_not_ne (fun hu => cl30 p0 hu p10)
    let p12 := fun hu => cl236 p11 hu
    let p13 := fun hu => cl299 hu a0
    let p14 := fun hu => cl455 hu a2 a3
    let p15 := of_not_ne (fun hu => cl62 hu p13 p14)
    let p16 := fun hu => cl295 p15 hu
    let p17 := fun hu => cl456 hu a0 a1 a2 a3
    let p18 := fun hu => cl454 hu a1 a3
    let p19 := of_not_ne (fun hu => cl142 p17 hu p18)
    let p20 := fun hu => cl311 hu p19
    let p21 := of_not_ne (fun hu => cl66 p16 p20 hu)
    let p22 := fun hu => cl309 p21 hu
    let p23 := fun hu => cl301 p15 hu
    let p24 := fun hu => cl458 hu p22 p23 a2
    let p25 := of_not_ne (fun hu => cl130 hu p12 p24)
    let p26 := fun hu => cl184 hu p25
    let p27 := of_not_ne (fun hu => cl10 p26 a2 hu)
    let p28 := fun hu => cl451 p24 hu a0 a3
    let p29 := of_not_ne (fun hu => cl407 p9 p24 hu)
    let p30 := fun hu => cl208 hu p3
    let p31 := fun hu => cl459 hu p28 p29 p30
    let p32 := of_not_ne (fun hu => cl26 hu a1 p31)
    let p33 := fun hu => cl220 p32 hu
    let p34 := fun hu => cl353 p29 hu
    let p35 := of_not_ne (fun hu => cl122 p33 p34 hu)
    cl183 p27 p35
  have cl461 : col 29 = 0 → col 2 = 2 → col 15 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl304 hu a0
    let p1 := of_not_ne (fun hu => cl62 p0 hu a2)
    let p2 := of_not_ne (fun hu => cl430 a0 a1 hu)
    cl296 p1 p2
  have cl462 : col 13 = 2 → col 24 ≠ 2 → col 31 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl392 hu
    let p1 := fun hu => cl285 a0 hu
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl340 p2 hu
    let p4 := fun hu => cl288 a0 hu
    let p5 := of_not_ne (fun hu => cl126 a2 hu p4)
    let p6 := fun hu => cl347 hu p5
    cl98 p3 p6 a1
  have cl463 : col 26 = 1 → col 32 ≠ 2 → col 6 ≠ 1 → col 2 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl353 a0 hu
    let p1 := fun hu => cl356 a0 hu
    let p2 := of_not_ne (fun hu => cl130 hu p1 a1)
    let p3 := fun hu => cl184 hu p2
    let p4 := of_not_ne (fun hu => cl10 p3 a3 hu)
    let p5 := fun hu => cl183 p4 hu
    let p6 := of_not_ne (fun hu => cl122 hu p0 p5)
    let p7 := fun hu => cl220 hu p6
    let p8 := of_not_ne (fun hu => cl26 p7 a2 hu)
    let p9 := fun hu => cl219 p8 hu
    let p10 := fun hu => cl367 p6 hu
    let p11 := fun hu => cl462 hu p9 p10
    let p12 := fun hu => cl429 hu p11 a1 p10 a4
    let p13 := fun hu => cl455 hu a3 a4
    let p14 := fun hu => cl461 hu p4 p13
    let p15 := fun hu => cl460 hu a2 a3 a4
    let p16 := fun hu => cl440 hu p14 p13 p15
    let p17 := of_not_ne (fun hu => cl54 p16 hu p11)
    let p18 := fun hu => cl167 hu p17
    let p19 := fun hu => cl449 hu a4
    let p20 := fun hu => cl378 hu a4
    let p21 := of_not_ne (fun hu => cl146 hu p19 p20)
    let p22 := fun hu => cl322 hu p21
    let p23 := of_not_ne (fun hu => cl74 p22 p15 hu)
    let p24 := fun hu => cl171 hu p23
    cl6 p12 p18 p24
  have cl464 : col 29 = 0 → col 32 ≠ 2 → col 15 ≠ 2 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl304 hu a0
    let p1 := of_not_ne (fun hu => cl62 p0 hu a2)
    let p2 := fun hu => cl302 p1 hu
    let p3 := fun hu => cl268 hu a0
    let p4 := fun hu => cl389 hu
    let p5 := of_not_ne (fun hu => cl46 p3 p4 hu)
    let p6 := fun hu => cl264 p5 hu
    let p7 := of_not_ne (fun hu => cl90 hu p2 p6)
    let p8 := fun hu => cl202 hu p7
    let p9 := fun hu => cl384 hu
    let p10 := of_not_ne (fun hu => cl18 p8 p9 hu)
    let p11 := fun hu => cl425 hu a1
    let p12 := fun hu => cl461 a0 hu a2
    let p13 := of_not_ne (fun hu => cl10 hu a3 p12)
    let p14 := fun hu => cl184 p13 hu
    let p15 := of_not_ne (fun hu => cl130 p14 hu a1)
    let p16 := fun hu => cl260 hu p15
    let p17 := of_not_ne (fun hu => cl42 p11 p16 hu)
    cl201 p10 p17
  have cl465 : col 32 ≠ 2 → col 6 ≠ 1 → col 2 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl455 hu a2 a3
    let p1 := fun hu => cl464 hu a0 p0 a2
    let p2 := fun hu => cl460 hu a1 a2 a3
    let p3 := fun hu => cl440 hu p1 p0 p2
    let p4 := fun hu => cl388 hu
    let p5 := fun hu => cl375 hu a3
    let p6 := of_not_ne (fun hu => cl138 p4 hu p5)
    let p7 := fun hu => cl278 hu p6
    let p8 := fun hu => cl463 hu a0 a1 a2 a3
    let p9 := fun hu => cl407 hu a0 p8
    let p10 := of_not_ne (fun hu => cl50 hu p7 p9)
    let p11 := fun hu => cl321 hu a3
    let p12 := of_not_ne (fun hu => cl408 p10 p8 hu p11)
    let p13 := fun hu => cl163 hu p12
    let p14 := fun hu => cl441 hu p1 p0 p2
    let p15 := of_not_ne (fun hu => cl6 p13 hu p14)
    let p16 := fun hu => cl167 p15 hu
    let p17 := of_not_ne (fun hu => cl54 p3 p16 hu)
    let p18 := fun hu => cl288 p17 hu
    let p19 := fun hu => cl415 hu a0 p18 a3
    let p20 := fun hu => cl274 p10 hu
    let p21 := of_not_ne (fun hu => cl106 p20 p8 hu)
    let p22 := fun hu => cl354 p21 hu
    let p23 := of_not_ne (fun hu => cl122 hu p19 p22)
    let p24 := fun hu => cl220 hu p23
    let p25 := fun hu => cl214 p12 hu
    let p26 := of_not_ne (fun hu => cl462 p17 hu p25)
    let p27 := fun hu => cl219 hu p26
    cl26 p24 a1 p27
  have cl466 : col 6 ≠ 1 → col 2 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl465 hu a0 a1 a2)
    let p1 := fun hu => cl186 hu p0
    let p2 := of_not_ne (fun hu => cl10 hu a1 p1)
    let p3 := fun hu => cl181 p2 hu
    let p4 := fun hu => cl387 hu
    let p5 := fun hu => cl449 hu a2
    let p6 := fun hu => cl378 hu a2
    let p7 := of_not_ne (fun hu => cl146 hu p5 p6)
    let p8 := fun hu => cl313 hu p7
    let p9 := fun hu => cl187 p2 hu
    let p10 := fun hu => cl454 hu a0 a2
    let p11 := of_not_ne (fun hu => cl142 p9 hu p10)
    let p12 := fun hu => cl311 hu p11
    let p13 := of_not_ne (fun hu => cl66 p8 p12 hu)
    let p14 := fun hu => cl309 p13 hu
    let p15 := of_not_ne (fun hu => cl458 p0 p14 hu a1)
    let p16 := fun hu => cl301 hu p15
    let p17 := fun hu => cl261 hu p0
    let p18 := fun hu => cl178 p2 hu
    let p19 := fun hu => cl394 hu p17 p18
    let p20 := fun hu => cl460 hu a0 a1 a2
    let p21 := fun hu => cl405 p16 p19 hu p20
    let p22 := fun hu => cl322 hu p7
    let p23 := of_not_ne (fun hu => cl74 p22 p20 hu)
    let p24 := fun hu => cl171 hu p23
    let p25 := of_not_ne (fun hu => cl6 p21 hu p24)
    let p26 := fun hu => cl176 p25 hu
    let p27 := of_not_ne (fun hu => cl134 p4 p26 hu)
    let p28 := fun hu => cl372 hu p27
    let p29 := of_not_ne (fun hu => cl122 p3 hu p28)
    let p30 := fun hu => cl353 hu p29
    let p31 := fun hu => cl357 hu p0
    let p32 := of_not_ne (fun hu => cl106 hu p30 p31)
    let p33 := fun hu => cl211 hu p32
    let p34 := fun hu => cl164 p25 hu
    let p35 := fun hu => cl167 p25 hu
    let p36 := of_not_ne (fun hu => cl414 p19 p16 hu p24 p20)
    let p37 := fun hu => cl292 hu p36
    let p38 := fun hu => cl390 hu
    let p39 := of_not_ne (fun hu => cl58 p37 p38 hu)
    let p40 := fun hu => cl282 hu p39
    let p41 := of_not_ne (fun hu => cl54 hu p35 p40)
    let p42 := fun hu => cl286 p41 hu
    let p43 := fun hu => cl368 p29 hu
    let p44 := of_not_ne (fun hu => cl126 p42 p43 hu)
    let p45 := fun hu => cl216 hu p44
    cl22 p33 p34 p45
  have cl467 : col 30 = 2 → col 1 ≠ 2 → col 13 ≠ 2 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl372 a0 hu
    let p2 := of_not_ne (fun hu => cl134 p0 hu p1)
    let p3 := fun hu => cl176 hu p2
    let p4 := of_not_ne (fun hu => cl6 hu p3 a1)
    let p5 := fun hu => cl369 a0 hu
    let p6 := of_not_ne (fun hu => cl126 a3 hu p5)
    let p7 := fun hu => cl287 hu p6
    let p8 := of_not_ne (fun hu => cl54 hu p7 a2)
    cl166 p4 p8
  have cl468 : col 2 ≠ 1 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl466 hu a0 a1)
    let p1 := fun hu => cl450 hu a1
    let p2 := of_not_ne (fun hu => cl435 p0 hu p1)
    let p3 := fun hu => cl100 p2 hu
    let p4 := fun hu => cl346 p2 hu
    let p5 := fun hu => cl462 hu p3 p4
    let p6 := fun hu => cl221 p0 hu
    let p7 := fun hu => cl449 hu a1
    let p8 := fun hu => cl378 hu a1
    let p9 := of_not_ne (fun hu => cl146 hu p7 p8)
    let p10 := fun hu => cl322 hu p9
    let p11 := fun hu => cl452 p0 hu a0 a1
    let p12 := of_not_ne (fun hu => cl74 p10 p11 hu)
    let p13 := fun hu => cl171 hu p12
    let p14 := fun hu => cl467 hu p13 p5 p4
    let p15 := of_not_ne (fun hu => cl122 hu p6 p14)
    let p16 := fun hu => cl181 hu p15
    let p17 := of_not_ne (fun hu => cl10 p16 a0 hu)
    let p18 := fun hu => cl186 p17 hu
    let p19 := fun hu => cl429 hu p5 p18 p4 a1
    let p20 := of_not_ne (fun hu => cl6 p19 hu p13)
    let p21 := fun hu => cl455 hu a0 a1
    let p22 := fun hu => cl461 hu p17 p21
    let p23 := fun hu => cl428 hu p5 p18 p4 a1
    let p24 := of_not_ne (fun hu => cl118 p22 hu p23)
    cl173 p20 p24
  have cl469 : col 1 = 1 → col 13 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl449 hu a2
    let p1 := fun hu => cl378 hu a2
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl313 hu p2
    let p4 := fun hu => cl167 a0 hu
    let p5 := of_not_ne (fun hu => cl54 hu p4 a1)
    let p6 := fun hu => cl322 hu p2
    let p7 := fun hu => cl170 a0 hu
    let p8 := of_not_ne (fun hu => cl74 p6 p7 hu)
    let p9 := fun hu => cl300 hu p8
    let p10 := of_not_ne (fun hu => cl440 p5 hu p9 p7)
    let p11 := fun hu => cl304 hu p10
    let p12 := of_not_ne (fun hu => cl62 p11 hu p9)
    let p13 := fun hu => cl296 p12 hu
    let p14 := of_not_ne (fun hu => cl66 p3 p13 hu)
    let p15 := fun hu => cl412 hu p10 p13
    let p16 := of_not_ne (fun hu => cl468 hu a2)
    let p17 := fun hu => cl179 p16 hu
    let p18 := of_not_ne (fun hu => cl82 p15 p17 hu)
    cl309 p14 p18
  have cl470 : col 1 = 0 → col 13 ≠ 2 → col 30 = 0 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl352 hu a2
    let p1 := fun hu => cl166 a0 hu
    let p2 := of_not_ne (fun hu => cl54 p1 hu a1)
    let p3 := fun hu => cl287 p2 hu
    let p4 := fun hu => cl124 a2 hu
    let p5 := fun hu => cl163 a0 hu
    let p6 := fun hu => cl457 hu p3 p4 p5
    let p7 := fun hu => cl367 a2 hu
    let p8 := of_not_ne (fun hu => cl429 a0 a1 hu p7 a3)
    let p9 := fun hu => cl357 hu p8
    cl106 p0 p6 p9
  have cl471 : col 1 = 2 → col 26 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl449 hu a2
    let p1 := fun hu => cl378 hu a2
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl322 hu p2
    let p4 := fun hu => cl171 a0 hu
    let p5 := of_not_ne (fun hu => cl74 p3 hu p4)
    let p6 := fun hu => cl317 hu p5
    let p7 := fun hu => cl321 hu a2
    let p8 := of_not_ne (fun hu => cl70 hu p6 p7)
    let p9 := fun hu => cl208 hu p8
    let p10 := fun hu => cl165 a0 hu
    let p11 := of_not_ne (fun hu => cl22 p9 hu p10)
    let p12 := fun hu => cl212 p11 hu
    let p13 := fun hu => cl271 hu p8
    let p14 := fun hu => cl388 hu
    let p15 := fun hu => cl375 hu a2
    let p16 := of_not_ne (fun hu => cl138 p14 hu p15)
    let p17 := fun hu => cl278 hu p16
    let p18 := of_not_ne (fun hu => cl50 p13 p17 hu)
    let p19 := fun hu => cl276 p18 hu
    cl106 a1 p12 p19
  have cl472 : col 24 = 2 → col 6 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl100 hu a0
    let p1 := fun hu => cl435 hu p0 a2
    let p2 := fun hu => cl219 hu a0
    cl26 a1 p1 p2
  have cl473 : col 30 = 0 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl220 hu a0
    let p1 := fun hu => cl450 hu a1
    let p2 := fun hu => cl472 hu p0 p1
    let p3 := fun hu => cl367 a0 hu
    let p4 := fun hu => cl462 hu p2 p3
    let p5 := fun hu => cl470 hu p4 a0 a1
    let p6 := fun hu => cl469 hu p4 a1
    let p7 := fun hu => cl352 hu a0
    let p8 := fun hu => cl471 hu p7 a1
    cl6 p5 p6 p8
  have cl474 : col 31 ≠ 0 → col 13 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl473 hu a2
    let p1 := of_not_ne (fun hu => cl468 hu a2)
    let p2 := fun hu => cl182 p1 hu
    let p3 := of_not_ne (fun hu => cl122 p0 p2 hu)
    let p4 := of_not_ne (fun hu => cl467 p3 hu a1 a0)
    let p5 := of_not_ne (fun hu => cl471 p4 hu a2)
    let p6 := fun hu => cl211 hu p5
    let p7 := fun hu => cl369 p3 hu
    let p8 := of_not_ne (fun hu => cl126 a0 hu p7)
    let p9 := fun hu => cl215 hu p8
    let p10 := fun hu => cl165 p4 hu
    cl22 p6 p9 p10
  have cl475 : col 6 ≠ 1 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl468 hu a1)
    let p1 := fun hu => cl188 p0 hu
    let p2 := fun hu => cl454 hu a0 a1
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl223 hu p3
    let p5 := fun hu => cl473 hu a1
    let p6 := fun hu => cl182 p0 hu
    let p7 := of_not_ne (fun hu => cl122 p5 p6 hu)
    let p8 := fun hu => cl222 hu p7
    cl26 p4 a0 p8
  have cl476 : col 37 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl475 hu a0)
    let p1 := fun hu => cl450 hu a0
    let p2 := of_not_ne (fun hu => cl435 p0 hu p1)
    let p3 := fun hu => cl346 p2 hu
    let p4 := fun hu => cl27 hu p0
    let p5 := fun hu => cl472 hu p4 p1
    let p6 := fun hu => cl462 hu p5 p3
    cl474 p3 p6 a0
  have cl479 : col 27 = 1 → col 36 ≠ 1 → col 19 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl362 a0 hu
    let p1 := fun hu => cl476 hu
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl376 hu p2
    let p4 := fun hu => cl326 hu a0
    let p5 := of_not_ne (fun hu => cl78 a2 p4 hu)
    let p6 := fun hu => cl333 p5 hu
    cl146 p3 a1 p6
  have cl480 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl361 a0 hu
    let p2 := fun hu => cl476 hu
    let p3 := of_not_ne (fun hu => cl150 p1 hu p2)
    let p4 := fun hu => cl374 hu p3
    let p5 := fun hu => cl358 a0 hu
    let p6 := fun hu => cl393 hu
    let p7 := of_not_ne (fun hu => cl114 p5 p6 hu)
    let p8 := fun hu => cl366 p7 hu
    cl138 p0 p4 p8
  have cl481 : col 5 = 1 → col 26 ≠ 0 → col 20 ≠ 2 → col 15 ≠ 2 → col 17 ≠ 0 → col 18 ≠ 1 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl209 a0 hu
    let p1 := of_not_ne (fun hu => cl70 a4 p0 hu)
    let p2 := fun hu => cl318 p1 hu
    let p3 := of_not_ne (fun hu => cl74 hu a5 p2)
    let p4 := fun hu => cl169 hu p3
    let p5 := fun hu => cl164 hu a0
    let p6 := of_not_ne (fun hu => cl6 p4 p5 hu)
    let p7 := of_not_ne (fun hu => cl441 p6 hu a3 a5)
    let p8 := fun hu => cl412 hu p7 a6
    let p9 := fun hu => cl212 a0 hu
    let p10 := of_not_ne (fun hu => cl106 a1 p9 hu)
    let p11 := fun hu => cl357 p10 hu
    let p12 := of_not_ne (fun hu => cl464 p7 p11 a3 hu)
    let p13 := fun hu => cl179 p12 hu
    cl82 p8 p13 a2
  have cl482 : col 29 = 0 → col 20 ≠ 2 → col 15 ≠ 2 → col 2 ≠ 0 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl430 a0 hu a4
    let p1 := of_not_ne (fun hu => cl10 a3 hu p0)
    let p2 := fun hu => cl412 hu a0 a4
    let p3 := of_not_ne (fun hu => cl82 p2 hu a1)
    cl179 p1 p3
  have cl483 : col 6 = 1 → col 31 ≠ 0 → col 24 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl224 a0 hu
    let p1 := of_not_ne (fun hu => cl396 a0 a2 hu)
    let p2 := fun hu => cl196 p1 hu
    let p3 := fun hu => cl480 hu
    let p4 := fun hu => cl154 hu p1
    let p5 := fun hu => cl383 hu
    let p6 := of_not_ne (fun hu => cl2 p4 p5 hu)
    let p7 := fun hu => cl162 p6 hu
    let p8 := of_not_ne (fun hu => cl110 p3 hu p7)
    let p9 := fun hu => cl326 hu p8
    let p10 := of_not_ne (fun hu => cl78 p2 p9 hu)
    let p11 := fun hu => cl330 p10 hu
    let p12 := of_not_ne (fun hu => cl142 hu p0 p11)
    let p13 := fun hu => cl310 hu p12
    let p14 := of_not_ne (fun hu => cl479 p8 hu p2)
    let p15 := fun hu => cl314 hu p14
    let p16 := of_not_ne (fun hu => cl66 p13 p15 hu)
    let p17 := fun hu => cl309 p16 hu
    let p18 := fun hu => cl297 hu p16
    let p19 := fun hu => cl187 hu p12
    let p20 := fun hu => cl482 hu p17 p18 p19 p15
    let p21 := fun hu => cl323 hu p14
    let p22 := fun hu => cl440 hu p20 p18 p21
    let p23 := fun hu => cl462 hu a2 a1
    let p24 := of_not_ne (fun hu => cl54 p22 hu p23)
    let p25 := fun hu => cl167 hu p24
    let p26 := fun hu => cl441 hu p20 p18 p21
    let p27 := of_not_ne (fun hu => cl6 hu p25 p26)
    let p28 := fun hu => cl163 p27 hu
    let p29 := fun hu => cl221 a0 hu
    let p30 := fun hu => cl439 hu p17 p18 p19 a1 p23 p21 p15
    let p31 := of_not_ne (fun hu => cl122 hu p29 p30)
    let p32 := fun hu => cl352 hu p31
    let p33 := fun hu => cl362 p8 hu
    let p34 := fun hu => cl474 a1 p23 hu
    let p35 := of_not_ne (fun hu => cl150 hu p33 p34)
    let p36 := fun hu => cl319 hu p35
    let p37 := fun hu => cl481 hu p32 p17 p18 p36 p21 p15
    let p38 := fun hu => cl287 p24 hu
    let p39 := of_not_ne (fun hu => cl126 a1 p38 hu)
    let p40 := fun hu => cl216 hu p39
    cl22 p28 p37 p40
  have cl484 : col 15 ≠ 2 → col 29 ≠ 0 → col 17 ≠ 0 → col 18 ≠ 1 → col 13 ≠ 2 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl440 hu a1 a0 a3
    let p1 := of_not_ne (fun hu => cl54 p0 hu a4)
    let p2 := fun hu => cl167 hu p1
    let p3 := fun hu => cl441 hu a1 a0 a3
    let p4 := of_not_ne (fun hu => cl6 hu p2 p3)
    let p5 := fun hu => cl163 p4 hu
    let p6 := fun hu => cl287 p1 hu
    let p7 := of_not_ne (fun hu => cl126 a5 p6 hu)
    let p8 := fun hu => cl216 hu p7
    let p9 := of_not_ne (fun hu => cl22 p5 hu p8)
    let p10 := fun hu => cl209 p9 hu
    let p11 := fun hu => cl169 p4 hu
    let p12 := of_not_ne (fun hu => cl74 p11 a3 hu)
    let p13 := fun hu => cl318 hu p12
    cl70 a2 p10 p13
  have cl485 : col 29 ≠ 0 → col 36 = 1 → col 18 ≠ 1 → col 35 ≠ 2 → col 30 ≠ 2 → col 13 ≠ 2 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl314 hu a1
    let p1 := fun hu => cl377 a1 hu
    let p2 := fun hu => cl449 a1 hu
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := fun hu => cl319 hu p3
    let p5 := of_not_ne (fun hu => cl484 hu a0 p4 a2 a5 a6)
    let p6 := fun hu => cl297 p5 hu
    let p7 := of_not_ne (fun hu => cl66 hu p0 p6)
    let p8 := fun hu => cl310 p7 hu
    let p9 := of_not_ne (fun hu => cl142 p8 hu a3)
    let p10 := fun hu => cl188 hu p9
    let p11 := fun hu => cl303 p5 hu
    let p12 := fun hu => cl64 hu p5
    let p13 := fun hu => cl427 p11 p12 hu p0
    let p14 := of_not_ne (fun hu => cl10 hu p10 p13)
    let p15 := fun hu => cl387 hu
    let p16 := of_not_ne (fun hu => cl414 p11 p12 a0 hu a2)
    let p17 := fun hu => cl177 p16 hu
    let p18 := of_not_ne (fun hu => cl134 p15 hu p17)
    let p19 := fun hu => cl371 hu p18
    let p20 := of_not_ne (fun hu => cl122 hu p19 a4)
    cl181 p14 p20
  have cl486 : col 10 = 2 → col 22 ≠ 2 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl384 hu
    let p1 := fun hu => cl201 hu a0
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl202 p2 hu
    let p4 := fun hu => cl255 a0 hu
    let p5 := of_not_ne (fun hu => cl82 a2 hu p4)
    let p6 := fun hu => cl335 p5 hu
    cl90 p3 p6 a1
  have cl487 : col 20 = 1 → col 10 ≠ 2 → col 2 ≠ 2 → col 1 ≠ 0 → col 30 ≠ 2 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl179 hu a0
    let p2 := of_not_ne (fun hu => cl10 hu p1 a2)
    let p3 := fun hu => cl181 p2 hu
    let p4 := of_not_ne (fun hu => cl122 p3 hu a4)
    let p5 := fun hu => cl371 p4 hu
    let p6 := of_not_ne (fun hu => cl134 p0 p5 hu)
    let p7 := fun hu => cl177 hu p6
    let p8 := of_not_ne (fun hu => cl6 a3 hu p7)
    let p9 := fun hu => cl353 hu p4
    let p10 := fun hu => cl254 hu a0
    let p11 := of_not_ne (fun hu => cl42 hu p10 a1)
    let p12 := of_not_ne (fun hu => cl425 p11 hu)
    let p13 := fun hu => cl357 hu p12
    let p14 := of_not_ne (fun hu => cl106 hu p9 p13)
    let p15 := fun hu => cl211 hu p14
    let p16 := fun hu => cl368 p4 hu
    let p17 := of_not_ne (fun hu => cl126 a5 p16 hu)
    let p18 := fun hu => cl216 hu p17
    let p19 := of_not_ne (fun hu => cl22 p15 hu p18)
    cl164 p8 p19
  have cl488 : col 36 = 1 → col 18 ≠ 1 → col 35 ≠ 2 → col 30 ≠ 2 → col 13 ≠ 2 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl485 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl172 hu p0
    let p2 := fun hu => cl387 hu
    let p3 := fun hu => cl314 hu a0
    let p4 := fun hu => cl412 hu p0 p3
    let p5 := fun hu => cl268 hu p0
    let p6 := fun hu => cl389 hu
    let p7 := of_not_ne (fun hu => cl46 p5 p6 hu)
    let p8 := fun hu => cl264 p7 hu
    let p9 := fun hu => cl486 hu p8 p4
    let p10 := fun hu => cl430 p0 hu p3
    let p11 := fun hu => cl487 hu p9 p10 p1 a3 a5
    let p12 := of_not_ne (fun hu => cl82 p4 p11 hu)
    let p13 := fun hu => cl309 hu p12
    let p14 := of_not_ne (fun hu => cl66 hu p3 p13)
    let p15 := fun hu => cl310 p14 hu
    let p16 := of_not_ne (fun hu => cl142 p15 hu a2)
    let p17 := fun hu => cl188 hu p16
    let p18 := of_not_ne (fun hu => cl10 hu p17 p10)
    let p19 := fun hu => cl181 p18 hu
    let p20 := of_not_ne (fun hu => cl122 p19 hu a3)
    let p21 := fun hu => cl371 p20 hu
    let p22 := of_not_ne (fun hu => cl134 p2 p21 hu)
    let p23 := fun hu => cl177 hu p22
    let p24 := of_not_ne (fun hu => cl6 p1 hu p23)
    let p25 := fun hu => cl164 p24 hu
    let p26 := fun hu => cl368 p20 hu
    let p27 := of_not_ne (fun hu => cl126 a5 p26 hu)
    let p28 := fun hu => cl216 hu p27
    let p29 := of_not_ne (fun hu => cl22 hu p25 p28)
    let p30 := fun hu => cl211 p29 hu
    let p31 := fun hu => cl353 hu p20
    let p32 := of_not_ne (fun hu => cl106 p30 p31 hu)
    let p33 := fun hu => cl357 p32 hu
    let p34 := fun hu => cl425 hu p33
    let p35 := of_not_ne (fun hu => cl42 p34 hu p9)
    let p36 := fun hu => cl184 p18 hu
    let p37 := of_not_ne (fun hu => cl130 p36 hu p33)
    cl260 p35 p37
  have cl489 : col 16 ≠ 1 → col 29 = 0 → col 35 ≠ 2 → col 30 ≠ 2 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl172 hu a1
    let p1 := fun hu => cl387 hu
    let p2 := fun hu => cl412 hu a1 a0
    let p3 := fun hu => cl268 hu a1
    let p4 := fun hu => cl389 hu
    let p5 := of_not_ne (fun hu => cl46 p3 p4 hu)
    let p6 := fun hu => cl264 p5 hu
    let p7 := fun hu => cl486 hu p6 p2
    let p8 := fun hu => cl430 a1 hu a0
    let p9 := fun hu => cl487 hu p7 p8 p0 a3 a4
    let p10 := of_not_ne (fun hu => cl82 p2 p9 hu)
    let p11 := fun hu => cl309 hu p10
    let p12 := of_not_ne (fun hu => cl66 hu a0 p11)
    let p13 := fun hu => cl310 p12 hu
    let p14 := of_not_ne (fun hu => cl142 p13 hu a2)
    let p15 := fun hu => cl188 hu p14
    let p16 := of_not_ne (fun hu => cl10 hu p15 p8)
    let p17 := fun hu => cl181 p16 hu
    let p18 := of_not_ne (fun hu => cl122 p17 hu a3)
    let p19 := fun hu => cl371 p18 hu
    let p20 := of_not_ne (fun hu => cl134 p1 p19 hu)
    let p21 := fun hu => cl177 hu p20
    let p22 := of_not_ne (fun hu => cl6 p0 hu p21)
    let p23 := fun hu => cl164 p22 hu
    let p24 := fun hu => cl368 p18 hu
    let p25 := of_not_ne (fun hu => cl126 a4 p24 hu)
    let p26 := fun hu => cl216 hu p25
    let p27 := of_not_ne (fun hu => cl22 hu p23 p26)
    let p28 := fun hu => cl211 p27 hu
    let p29 := fun hu => cl353 hu p18
    let p30 := of_not_ne (fun hu => cl106 p28 p29 hu)
    let p31 := fun hu => cl357 p30 hu
    let p32 := fun hu => cl425 hu p31
    let p33 := of_not_ne (fun hu => cl42 p32 hu p7)
    let p34 := fun hu => cl184 p16 hu
    let p35 := of_not_ne (fun hu => cl130 p34 hu p31)
    cl260 p33 p35
  have cl490 : col 19 ≠ 0 → col 36 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl383 hu
    let p1 := fun hu => cl480 hu
    let p2 := fun hu => cl479 hu a1 a0
    let p3 := of_not_ne (fun hu => cl110 p1 p2 hu)
    let p4 := fun hu => cl162 hu p3
    let p5 := of_not_ne (fun hu => cl2 hu p0 p4)
    let p6 := fun hu => cl154 p5 hu
    let p7 := fun hu => cl327 hu p3
    let p8 := of_not_ne (fun hu => cl78 a0 hu p7)
    let p9 := fun hu => cl197 hu p8
    cl14 p6 p9 a2
  have cl491 : col 18 ≠ 1 → col 35 ≠ 2 → col 30 ≠ 2 → col 13 ≠ 2 → col 31 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl488 hu a0 a1 a2 a3 a4
    let p1 := of_not_ne (fun hu => cl490 hu p0 a5)
    let p2 := fun hu => cl328 p1 hu
    let p3 := of_not_ne (fun hu => cl142 p2 hu a1)
    let p4 := fun hu => cl188 hu p3
    let p5 := fun hu => cl311 hu p3
    let p6 := fun hu => cl489 p5 hu a1 a2 a4
    let p7 := fun hu => cl331 p1 hu
    let p8 := of_not_ne (fun hu => cl146 p7 p0 hu)
    let p9 := fun hu => cl324 hu p8
    let p10 := of_not_ne (fun hu => cl74 hu a0 p9)
    let p11 := fun hu => cl316 hu p10
    let p12 := of_not_ne (fun hu => cl484 hu p6 p11 a0 a3 a4)
    let p13 := fun hu => cl303 p12 hu
    let p14 := fun hu => cl315 hu p8
    let p15 := of_not_ne (fun hu => cl66 hu p5 p14)
    let p16 := fun hu => cl295 hu p15
    let p17 := fun hu => cl427 p13 p16 hu p5
    let p18 := of_not_ne (fun hu => cl10 hu p4 p17)
    let p19 := fun hu => cl181 p18 hu
    let p20 := of_not_ne (fun hu => cl122 p19 hu a2)
    let p21 := fun hu => cl387 hu
    let p22 := of_not_ne (fun hu => cl414 p13 p16 p6 hu a0)
    let p23 := fun hu => cl177 p22 hu
    let p24 := of_not_ne (fun hu => cl134 p21 hu p23)
    cl371 p20 p24
  have cl492 : col 32 = 2 → col 12 ≠ 2 → col 26 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl357 hu a0
    let p1 := of_not_ne (fun hu => cl106 hu a2 p0)
    let p2 := fun hu => cl274 hu p1
    let p3 := fun hu => cl385 hu
    let p4 := fun hu => cl237 hu a0
    let p5 := of_not_ne (fun hu => cl30 p3 hu p4)
    let p6 := fun hu => cl230 p5 hu
    cl50 p2 p6 a1
  have cl493 : col 32 ≠ 2 → col 32 ≠ 0 → col 10 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl425 hu a0
    let p1 := of_not_ne (fun hu => cl130 a1 hu a0)
    let p2 := fun hu => cl260 hu p1
    cl42 p0 p2 a2
  have cl494 : col 35 ≠ 2 → col 30 ≠ 2 → col 3 ≠ 2 → col 13 ≠ 2 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl491 hu a0 a1 a3 a4 a2)
    let p1 := fun hu => cl317 hu p0
    let p2 := fun hu => cl323 p0 hu
    let p3 := of_not_ne (fun hu => cl490 hu p2 a2)
    let p4 := fun hu => cl328 p3 hu
    let p5 := of_not_ne (fun hu => cl142 p4 hu a0)
    let p6 := fun hu => cl188 hu p5
    let p7 := fun hu => cl311 hu p5
    let p8 := fun hu => cl331 p3 hu
    let p9 := of_not_ne (fun hu => cl146 p8 p2 hu)
    let p10 := fun hu => cl315 hu p9
    let p11 := of_not_ne (fun hu => cl66 hu p7 p10)
    let p12 := fun hu => cl295 hu p11
    let p13 := fun hu => cl299 hu p0
    let p14 := of_not_ne (fun hu => cl62 p12 p13 hu)
    let p15 := fun hu => cl303 p14 hu
    let p16 := fun hu => cl427 p15 p12 hu p7
    let p17 := of_not_ne (fun hu => cl10 hu p6 p16)
    let p18 := fun hu => cl184 p17 hu
    let p19 := fun hu => cl307 p11 hu
    let p20 := fun hu => cl486 hu p15 p19
    let p21 := of_not_ne (fun hu => cl493 hu p18 p20)
    let p22 := fun hu => cl181 p17 hu
    let p23 := of_not_ne (fun hu => cl122 p22 hu a1)
    let p24 := fun hu => cl353 hu p23
    let p25 := of_not_ne (fun hu => cl492 p21 hu p24)
    let p26 := fun hu => cl273 p25 hu
    let p27 := of_not_ne (fun hu => cl70 hu p1 p26)
    let p28 := fun hu => cl319 p27 hu
    let p29 := fun hu => cl388 hu
    let p30 := fun hu => cl279 p25 hu
    let p31 := of_not_ne (fun hu => cl138 p29 hu p30)
    let p32 := fun hu => cl374 p31 hu
    let p33 := fun hu => cl474 a4 a3 hu
    cl150 p28 p32 p33
  have cl495 : col 31 ≠ 0 → col 6 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl472 hu a1 a2
    let p1 := fun hu => cl483 hu a0 p0
    let p2 := of_not_ne (fun hu => cl26 a1 p1 hu)
    let p3 := fun hu => cl225 p2 hu
    let p4 := fun hu => cl222 p2 hu
    let p5 := fun hu => cl462 hu p0 a0
    cl494 p3 p4 a2 p5 a0
  have cl496 : col 32 = 2 → col 29 ≠ 0 → col 1 ≠ 2 → col 2 ≠ 1 → col 26 ≠ 1 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl261 hu a0
    let p1 := fun hu => cl186 hu a0
    let p2 := of_not_ne (fun hu => cl10 hu a3 p1)
    let p3 := fun hu => cl178 p2 hu
    let p4 := fun hu => cl394 hu p0 p3
    let p5 := fun hu => cl388 hu
    let p6 := of_not_ne (fun hu => cl492 a0 hu a4)
    let p7 := fun hu => cl279 p6 hu
    let p8 := of_not_ne (fun hu => cl138 p5 hu p7)
    let p9 := fun hu => cl374 p8 hu
    let p10 := fun hu => cl468 a3 hu
    let p11 := of_not_ne (fun hu => cl150 hu p9 p10)
    let p12 := fun hu => cl319 hu p11
    let p13 := fun hu => cl273 p6 hu
    let p14 := of_not_ne (fun hu => cl70 p12 hu p13)
    let p15 := fun hu => cl317 p14 hu
    let p16 := of_not_ne (fun hu => cl414 p4 hu a1 a2 p15)
    let p17 := fun hu => cl295 p16 hu
    let p18 := fun hu => cl187 p2 hu
    let p19 := of_not_ne (fun hu => cl142 p18 hu a5)
    let p20 := fun hu => cl311 hu p19
    let p21 := of_not_ne (fun hu => cl66 p17 p20 hu)
    let p22 := fun hu => cl301 p16 hu
    let p23 := of_not_ne (fun hu => cl458 a0 hu p22 a3)
    cl309 p21 p23
  have cl497 : col 2 = 0 → col 22 ≠ 2 → col 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl184 a0 hu
    let p1 := fun hu => cl178 a0 hu
    let p2 := fun hu => cl486 hu a1 p1
    cl493 a2 p0 p2
  have cl499 : col 36 ≠ 1 → col 16 ≠ 0 → col 35 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl490 hu a0 a3)
    let p1 := fun hu => cl328 p0 hu
    let p2 := of_not_ne (fun hu => cl142 p1 hu a2)
    let p3 := fun hu => cl311 hu p2
    let p4 := fun hu => cl331 p0 hu
    let p5 := of_not_ne (fun hu => cl146 p4 a0 hu)
    let p6 := fun hu => cl315 hu p5
    cl66 a1 p3 p6
  have cl501 : col 36 = 1 → col 12 ≠ 2 → col 18 ≠ 0 → col 26 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := of_not_ne (fun hu => cl74 a2 p0 hu)
    let p2 := fun hu => cl318 hu p1
    let p3 := fun hu => cl408 hu a3 a4 p2
    let p4 := of_not_ne (fun hu => cl50 p3 hu a1)
    let p5 := fun hu => cl377 a0 hu
    let p6 := fun hu => cl449 a0 hu
    let p7 := of_not_ne (fun hu => cl150 hu p5 p6)
    let p8 := fun hu => cl319 hu p7
    let p9 := of_not_ne (fun hu => cl70 p8 hu p2)
    cl272 p4 p9
  have cl502 : col 1 = 0 → col 6 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl172 a0 hu
    let p1 := fun hu => cl8 a0 hu
    let p2 := of_not_ne (fun hu => cl495 hu a1 a2)
    let p3 := fun hu => cl367 hu p2
    let p4 := fun hu => cl346 hu p2
    let p5 := fun hu => cl435 hu p4 a2
    let p6 := of_not_ne (fun hu => cl26 a1 p5 hu)
    let p7 := fun hu => cl222 p6 hu
    let p8 := of_not_ne (fun hu => cl122 p3 hu p7)
    let p9 := fun hu => cl182 hu p8
    let p10 := fun hu => cl127 p2 hu
    let p11 := fun hu => cl163 a0 hu
    let p12 := fun hu => cl457 hu p10 p7 p11
    let p13 := fun hu => cl225 p6 hu
    let p14 := fun hu => cl496 hu p0 p1 p9 p12 p13
    let p15 := fun hu => cl407 hu p14 p12
    let p16 := fun hu => cl169 a0 hu
    let p17 := fun hu => cl501 hu p15 p16 p12 p11
    let p18 := of_not_ne (fun hu => cl499 p17 hu p13 a2)
    let p19 := fun hu => cl295 hu p18
    let p20 := fun hu => cl313 p18 hu
    let p21 := of_not_ne (fun hu => cl146 p20 p17 hu)
    let p22 := fun hu => cl324 hu p21
    let p23 := of_not_ne (fun hu => cl74 p16 hu p22)
    let p24 := fun hu => cl299 hu p23
    let p25 := of_not_ne (fun hu => cl62 p19 p24 hu)
    let p26 := fun hu => cl303 p25 hu
    let p27 := fun hu => cl497 hu p26 p14
    let p28 := fun hu => cl67 p18 hu
    let p29 := fun hu => cl427 p26 p19 hu p28
    cl10 p27 p9 p29
  have cl503 : col 6 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl390 hu
    let p1 := of_not_ne (fun hu => cl495 hu a0 a1)
    let p2 := fun hu => cl286 hu p1
    let p3 := fun hu => cl502 hu a0 a1
    let p4 := fun hu => cl387 hu
    let p5 := fun hu => cl367 hu p1
    let p6 := fun hu => cl346 hu p1
    let p7 := fun hu => cl435 hu p6 a1
    let p8 := of_not_ne (fun hu => cl26 a0 p7 hu)
    let p9 := fun hu => cl222 p8 hu
    let p10 := of_not_ne (fun hu => cl122 p5 hu p9)
    let p11 := fun hu => cl371 p10 hu
    let p12 := of_not_ne (fun hu => cl134 p4 p11 hu)
    let p13 := fun hu => cl177 hu p12
    let p14 := of_not_ne (fun hu => cl6 p3 hu p13)
    let p15 := fun hu => cl167 p14 hu
    let p16 := of_not_ne (fun hu => cl54 p2 p15 hu)
    let p17 := fun hu => cl282 p16 hu
    let p18 := of_not_ne (fun hu => cl58 hu p0 p17)
    let p19 := fun hu => cl292 p18 hu
    let p20 := fun hu => cl182 hu p10
    let p21 := fun hu => cl127 p1 hu
    let p22 := fun hu => cl214 hu p1
    let p23 := fun hu => cl457 hu p21 p9 p22
    let p24 := fun hu => cl225 p8 hu
    let p25 := fun hu => cl496 hu p19 p13 p20 p23 p24
    let p26 := fun hu => cl407 hu p25 p23
    let p27 := fun hu => cl164 p14 hu
    let p28 := of_not_ne (fun hu => cl22 p22 p27 hu)
    let p29 := fun hu => cl210 p28 hu
    let p30 := fun hu => cl408 hu p23 p22 p29
    let p31 := of_not_ne (fun hu => cl50 p30 hu p26)
    let p32 := fun hu => cl272 p31 hu
    let p33 := of_not_ne (fun hu => cl70 hu p32 p29)
    let p34 := fun hu => cl316 p33 hu
    let p35 := fun hu => cl501 hu p26 p34 p23 p22
    let p36 := of_not_ne (fun hu => cl499 p35 hu p24 a1)
    let p37 := fun hu => cl170 p14 hu
    let p38 := of_not_ne (fun hu => cl74 p34 p37 hu)
    let p39 := fun hu => cl324 p38 hu
    let p40 := of_not_ne (fun hu => cl146 hu p35 p39)
    cl313 p36 p40
  have cl504 : col 1 ≠ 2 → col 29 ≠ 0 → col 12 ≠ 2 → col 16 ≠ 1 → col 5 ≠ 0 → col 17 ≠ 0 → col 15 ≠ 0 → col 1 ≠ 0 → col 18 ≠ 1 → col 26 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl6 a7 hu a0)
    let p1 := fun hu => cl164 p0 hu
    let p2 := of_not_ne (fun hu => cl22 a4 p1 hu)
    let p3 := fun hu => cl210 p2 hu
    let p4 := fun hu => cl408 hu a9 a4 p3
    let p5 := of_not_ne (fun hu => cl50 p4 hu a2)
    let p6 := of_not_ne (fun hu => cl70 a5 hu p3)
    cl272 p5 p6
  have cl505 : col 22 ≠ 2 → col 32 ≠ 2 → col 35 = 1 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl497 hu a0 a1
    let p1 := fun hu => cl188 hu a2
    let p2 := fun hu => cl311 hu a2
    let p3 := fun hu => cl427 a0 a3 hu p2
    cl10 p0 p1 p3
  have cl506 : col 32 ≠ 2 → col 35 = 1 → col 5 ≠ 0 → col 17 ≠ 0 → col 15 ≠ 0 → col 1 ≠ 0 → col 18 ≠ 1 → col 26 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl505 hu a0 a1 a4)
    let p1 := fun hu => cl303 hu p0
    let p2 := fun hu => cl188 hu a1
    let p3 := fun hu => cl464 hu a0 p1 p2
    let p4 := fun hu => cl407 hu a0 a7
    let p5 := fun hu => cl311 hu a1
    let p6 := of_not_ne (fun hu => cl504 hu p3 p4 p5 a2 a3 a4 a5 a6 a7)
    cl441 p6 p3 p1 a6
  have cl507 : col 35 ≠ 2 → col 5 ≠ 0 → col 18 ≠ 1 → col 26 ≠ 1 → col 36 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl499 a4 hu a0 a5)
    let p1 := fun hu => cl313 p0 hu
    let p2 := of_not_ne (fun hu => cl146 p1 a4 hu)
    let p3 := fun hu => cl324 hu p2
    let p4 := of_not_ne (fun hu => cl74 hu a2 p3)
    let p5 := fun hu => cl169 hu p4
    let p6 := fun hu => cl387 hu
    let p7 := of_not_ne (fun hu => cl503 hu a5)
    let p8 := fun hu => cl223 p7 hu
    let p9 := of_not_ne (fun hu => cl142 p8 hu a0)
    let p10 := fun hu => cl316 hu p4
    let p11 := fun hu => cl295 hu p0
    let p12 := of_not_ne (fun hu => cl506 hu p9 a1 p10 p11 p5 a2 a3)
    let p13 := fun hu => cl190 hu p7
    let p14 := fun hu => cl307 p0 hu
    let p15 := fun hu => cl28 p7 hu
    let p16 := fun hu => cl398 p12 hu p13 p14 p11 p15 a2
    let p17 := of_not_ne (fun hu => cl134 p6 hu p16)
    let p18 := fun hu => cl176 hu p17
    let p19 := fun hu => cl220 p7 hu
    let p20 := of_not_ne (fun hu => cl492 p12 hu a3)
    let p21 := fun hu => cl273 p20 hu
    let p22 := fun hu => cl404 hu p19 p15 p13 a2 p21
    cl6 p5 p18 p22
  have cl508 : col 32 = 2 → col 15 ≠ 0 → col 1 ≠ 0 → col 18 ≠ 1 → col 26 ≠ 1 → col 6 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl220 a5 hu
    let p2 := fun hu => cl28 a5 hu
    let p3 := fun hu => cl190 hu a5
    let p4 := of_not_ne (fun hu => cl492 a0 hu a4)
    let p5 := fun hu => cl273 p4 hu
    let p6 := fun hu => cl404 hu p1 p2 p3 a3 p5
    let p7 := of_not_ne (fun hu => cl6 a2 hu p6)
    let p8 := fun hu => cl176 p7 hu
    let p9 := of_not_ne (fun hu => cl134 p0 p8 hu)
    let p10 := of_not_ne (fun hu => cl398 a0 p9 p3 hu a1 p2 a3)
    let p11 := fun hu => cl84 p10 hu
    let p12 := fun hu => cl334 p10 hu
    let p13 := fun hu => cl372 hu p9
    let p14 := of_not_ne (fun hu => cl122 p1 hu p13)
    let p15 := fun hu => cl182 hu p14
    cl458 a0 p11 p12 p15
  have cl509 : col 17 ≠ 2 → col 5 ≠ 0 → col 12 ≠ 2 → col 17 ≠ 0 → col 26 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl408 hu a4 a1 a0
    let p1 := of_not_ne (fun hu => cl70 a3 hu a0)
    let p2 := fun hu => cl272 hu p1
    cl50 p0 p2 a2
  have cl510 : col 5 ≠ 0 → col 18 ≠ 1 → col 26 ≠ 1 → col 36 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl490 hu a3 a4)
    let p1 := fun hu => cl331 p0 hu
    let p2 := of_not_ne (fun hu => cl146 p1 a3 hu)
    let p3 := fun hu => cl324 hu p2
    let p4 := of_not_ne (fun hu => cl74 hu a1 p3)
    let p5 := fun hu => cl169 hu p4
    let p6 := fun hu => cl298 hu p4
    let p7 := of_not_ne (fun hu => cl503 hu a4)
    let p8 := fun hu => cl508 hu p6 p5 a1 a2 p7
    let p9 := fun hu => cl407 hu p8 a2
    let p10 := fun hu => cl316 hu p4
    let p11 := of_not_ne (fun hu => cl509 hu a0 p9 p10 a2)
    let p12 := fun hu => cl210 hu p11
    let p13 := of_not_ne (fun hu => cl22 a0 hu p12)
    let p14 := fun hu => cl164 hu p13
    let p15 := of_not_ne (fun hu => cl6 p5 p14 hu)
    let p16 := fun hu => cl220 p7 hu
    let p17 := fun hu => cl387 hu
    let p18 := fun hu => cl177 p15 hu
    let p19 := of_not_ne (fun hu => cl134 p17 hu p18)
    let p20 := fun hu => cl371 hu p19
    let p21 := of_not_ne (fun hu => cl122 p16 p20 hu)
    let p22 := fun hu => cl354 hu p21
    let p23 := of_not_ne (fun hu => cl106 hu a2 p22)
    let p24 := fun hu => cl355 p23 hu
    let p25 := of_not_ne (fun hu => cl493 p8 p24 hu)
    let p26 := of_not_ne (fun hu => cl130 p24 hu p8)
    let p27 := fun hu => cl185 hu p26
    let p28 := of_not_ne (fun hu => cl507 hu a0 a1 a2 a3 a4)
    let p29 := fun hu => cl189 hu p28
    let p30 := of_not_ne (fun hu => cl10 hu p27 p29)
    let p31 := fun hu => cl178 p30 hu
    let p32 := of_not_ne (fun hu => cl486 p25 hu p31)
    let p33 := fun hu => cl303 hu p32
    let p34 := of_not_ne (fun hu => cl441 p15 hu p33 a1)
    cl464 p34 p8 p33 p27
  have cl511 : col 18 ≠ 1 → col 26 ≠ 1 → col 36 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl510 hu a0 a1 a2 a3)
    let p1 := fun hu => cl163 hu p0
    let p2 := fun hu => cl387 hu
    let p3 := of_not_ne (fun hu => cl503 hu a3)
    let p4 := fun hu => cl220 p3 hu
    let p5 := fun hu => cl211 p0 hu
    let p6 := of_not_ne (fun hu => cl106 p5 a1 hu)
    let p7 := fun hu => cl354 p6 hu
    let p8 := of_not_ne (fun hu => cl122 p4 hu p7)
    let p9 := fun hu => cl371 p8 hu
    let p10 := of_not_ne (fun hu => cl134 p2 p9 hu)
    let p11 := fun hu => cl177 hu p10
    let p12 := of_not_ne (fun hu => cl6 p1 hu p11)
    let p13 := fun hu => cl167 p12 hu
    let p14 := fun hu => cl214 p0 hu
    let p15 := fun hu => cl368 p8 hu
    let p16 := of_not_ne (fun hu => cl126 p14 p15 hu)
    let p17 := fun hu => cl288 hu p16
    let p18 := of_not_ne (fun hu => cl54 hu p13 p17)
    let p19 := fun hu => cl280 p18 hu
    let p20 := fun hu => cl390 hu
    let p21 := of_not_ne (fun hu => cl58 p19 p20 hu)
    let p22 := fun hu => cl190 hu p3
    let p23 := fun hu => cl182 hu p8
    let p24 := of_not_ne (fun hu => cl494 hu p7 a3 p17 p14)
    let p25 := fun hu => cl189 hu p24
    let p26 := of_not_ne (fun hu => cl10 hu p23 p25)
    let p27 := fun hu => cl178 p26 hu
    let p28 := of_not_ne (fun hu => cl490 hu a2 a3)
    let p29 := fun hu => cl331 p28 hu
    let p30 := of_not_ne (fun hu => cl146 p29 a2 hu)
    let p31 := fun hu => cl324 hu p30
    let p32 := of_not_ne (fun hu => cl74 hu a0 p31)
    let p33 := fun hu => cl298 hu p32
    let p34 := fun hu => cl28 p3 hu
    let p35 := of_not_ne (fun hu => cl399 hu p10 p22 p27 p33 p34 p25 a0)
    cl294 p21 p35
  have cl512 : col 5 = 0 → col 1 ≠ 1 → col 26 ≠ 1 → col 30 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl211 a0 hu
    let p1 := of_not_ne (fun hu => cl106 p0 a2 hu)
    let p2 := fun hu => cl354 p1 hu
    let p3 := of_not_ne (fun hu => cl122 a3 hu p2)
    let p4 := fun hu => cl387 hu
    let p5 := fun hu => cl163 hu a0
    let p6 := of_not_ne (fun hu => cl6 p5 a1 hu)
    let p7 := fun hu => cl177 p6 hu
    let p8 := of_not_ne (fun hu => cl134 p4 hu p7)
    cl371 p3 p8
  have cl513 : col 12 = 2 → col 17 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl273 a0 hu
    let p1 := of_not_ne (fun hu => cl70 hu a1 p0)
    let p2 := fun hu => cl319 p1 hu
    let p3 := fun hu => cl388 hu
    let p4 := fun hu => cl279 a0 hu
    let p5 := of_not_ne (fun hu => cl138 p3 hu p4)
    let p6 := fun hu => cl374 p5 hu
    let p7 := fun hu => cl476 hu
    cl150 p2 p6 p7
  have cl514 : col 2 = 0 → col 20 ≠ 2 → col 32 ≠ 2 → col 15 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl497 a0 hu a2)
    let p1 := fun hu => cl303 hu p0
    let p2 := of_not_ne (fun hu => cl62 hu a3 p1)
    let p3 := fun hu => cl178 a0 hu
    let p4 := of_not_ne (fun hu => cl82 p3 hu a1)
    let p5 := fun hu => cl308 hu p4
    let p6 := of_not_ne (fun hu => cl66 hu p5 a4)
    cl295 p2 p6
  have cl515 : col 30 = 2 → col 32 ≠ 2 → col 15 ≠ 1 → col 26 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl354 hu a0
    let p1 := of_not_ne (fun hu => cl106 hu a3 p0)
    let p2 := fun hu => cl355 p1 hu
    let p3 := of_not_ne (fun hu => cl493 a1 p2 hu)
    let p4 := fun hu => cl255 p3 hu
    let p5 := fun hu => cl514 hu p4 a1 a2 a4
    let p6 := of_not_ne (fun hu => cl130 p2 hu a1)
    let p7 := fun hu => cl185 hu p6
    let p8 := fun hu => cl183 hu a0
    cl10 p5 p7 p8
  have cl516 : col 2 = 0 → col 32 ≠ 2 → col 16 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl184 a0 hu
    let p1 := of_not_ne (fun hu => cl493 a1 p0 hu)
    let p2 := of_not_ne (fun hu => cl514 a0 hu a1 a3 a2)
    cl255 p1 p2
  have cl517 : col 26 ≠ 1 → col 36 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl511 hu a0 a1 a2)
    let p1 := fun hu => cl317 hu p0
    let p2 := fun hu => cl513 hu p1
    let p3 := fun hu => cl492 hu p2 a0
    let p4 := of_not_ne (fun hu => cl490 hu a1 a2)
    let p5 := fun hu => cl331 p4 hu
    let p6 := of_not_ne (fun hu => cl146 p5 a1 hu)
    let p7 := fun hu => cl315 hu p6
    let p8 := fun hu => cl299 hu p0
    let p9 := fun hu => cl516 hu p3 p7 p8
    let p10 := of_not_ne (fun hu => cl503 hu a2)
    let p11 := fun hu => cl220 p10 hu
    let p12 := fun hu => cl515 hu p3 p8 a0 p7
    let p13 := of_not_ne (fun hu => cl122 p11 hu p12)
    let p14 := fun hu => cl182 hu p13
    let p15 := of_not_ne (fun hu => cl10 p9 p14 hu)
    let p16 := fun hu => cl189 p15 hu
    let p17 := of_not_ne (fun hu => cl499 a1 hu p16 a2)
    let p18 := fun hu => cl295 hu p17
    let p19 := of_not_ne (fun hu => cl62 p18 p8 hu)
    let p20 := fun hu => cl67 p17 hu
    let p21 := of_not_ne (fun hu => cl427 hu p18 p15 p20)
    cl303 p19 p21
  have cl518 : col 5 = 0 → col 30 = 2 → col 6 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl163 hu a0
    let p1 := fun hu => cl387 hu
    let p2 := fun hu => cl372 a1 hu
    let p3 := of_not_ne (fun hu => cl134 p1 hu p2)
    let p4 := fun hu => cl176 hu p3
    let p5 := of_not_ne (fun hu => cl6 p0 p4 hu)
    let p6 := fun hu => cl214 a0 hu
    let p7 := fun hu => cl369 a1 hu
    let p8 := of_not_ne (fun hu => cl126 p6 hu p7)
    let p9 := fun hu => cl190 hu a2
    let p10 := fun hu => cl28 a2 hu
    let p11 := of_not_ne (fun hu => cl402 p8 hu p9 p10)
    cl168 p5 p11
  have cl519 : col 36 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl517 hu a0 a1)
    let p1 := fun hu => cl275 hu p0
    let p2 := fun hu => cl387 hu
    let p3 := of_not_ne (fun hu => cl503 hu a1)
    let p4 := fun hu => cl220 p3 hu
    let p5 := fun hu => cl353 p0 hu
    let p6 := of_not_ne (fun hu => cl122 p4 p5 hu)
    let p7 := fun hu => cl372 p6 hu
    let p8 := of_not_ne (fun hu => cl134 p2 hu p7)
    let p9 := fun hu => cl176 hu p8
    let p10 := fun hu => cl518 hu p6 p3
    let p11 := fun hu => cl212 hu p0
    let p12 := of_not_ne (fun hu => cl22 p10 p11 hu)
    let p13 := fun hu => cl165 hu p12
    let p14 := of_not_ne (fun hu => cl6 hu p9 p13)
    let p15 := fun hu => cl169 p14 hu
    let p16 := of_not_ne (fun hu => cl490 hu a0 a1)
    let p17 := fun hu => cl331 p16 hu
    let p18 := of_not_ne (fun hu => cl146 p17 a0 hu)
    let p19 := fun hu => cl324 hu p18
    let p20 := of_not_ne (fun hu => cl74 p15 hu p19)
    let p21 := fun hu => cl317 hu p20
    let p22 := fun hu => cl513 hu p21
    let p23 := of_not_ne (fun hu => cl50 hu p1 p22)
    let p24 := fun hu => cl210 p12 hu
    let p25 := of_not_ne (fun hu => cl70 hu p21 p24)
    cl271 p23 p25
  have cl520 : col 1 = 0 → col 30 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl519 hu a2)
    let p1 := fun hu => cl314 hu p0
    let p2 := of_not_ne (fun hu => cl502 a0 hu a2)
    let p3 := fun hu => cl223 p2 hu
    let p4 := fun hu => cl220 p2 hu
    let p5 := of_not_ne (fun hu => cl122 p4 a1 hu)
    let p6 := fun hu => cl377 p0 hu
    let p7 := fun hu => cl476 hu
    let p8 := of_not_ne (fun hu => cl150 hu p6 p7)
    let p9 := fun hu => cl319 hu p8
    let p10 := fun hu => cl169 a0 hu
    let p11 := fun hu => cl323 hu p0
    let p12 := of_not_ne (fun hu => cl74 p10 p11 hu)
    let p13 := fun hu => cl318 hu p12
    let p14 := of_not_ne (fun hu => cl70 p9 hu p13)
    let p15 := fun hu => cl272 hu p14
    let p16 := of_not_ne (fun hu => cl406 p5 a0 hu p0 p15)
    let p17 := fun hu => cl188 p16 hu
    let p18 := of_not_ne (fun hu => cl142 p3 p17 hu)
    let p19 := fun hu => cl312 hu p18
    let p20 := of_not_ne (fun hu => cl66 hu p1 p19)
    let p21 := fun hu => cl295 hu p20
    let p22 := of_not_ne (fun hu => cl395 a0 hu p21 p11)
    let p23 := of_not_ne (fun hu => cl397 p22 hu p21)
    let p24 := fun hu => cl307 p20 hu
    let p25 := fun hu => cl183 hu p5
    cl401 p23 a1 p24 p25 p15
  have cl521 : col 30 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl520 hu a0 a1
    let p1 := fun hu => cl387 hu
    let p2 := of_not_ne (fun hu => cl503 hu a1)
    let p3 := fun hu => cl220 p2 hu
    let p4 := of_not_ne (fun hu => cl122 p3 a0 hu)
    let p5 := fun hu => cl372 p4 hu
    let p6 := of_not_ne (fun hu => cl134 p1 hu p5)
    let p7 := fun hu => cl176 hu p6
    let p8 := of_not_ne (fun hu => cl6 p0 p7 hu)
    let p9 := fun hu => cl28 p2 hu
    let p10 := fun hu => cl190 hu p2
    let p11 := of_not_ne (fun hu => cl519 hu a1)
    let p12 := fun hu => cl323 hu p11
    let p13 := of_not_ne (fun hu => cl404 p8 p3 p9 p10 p12 hu)
    let p14 := fun hu => cl273 hu p13
    let p15 := fun hu => cl518 hu p4 p2
    let p16 := fun hu => cl165 p8 hu
    let p17 := of_not_ne (fun hu => cl22 p15 hu p16)
    let p18 := fun hu => cl212 p17 hu
    let p19 := fun hu => cl492 hu p14 p18
    let p20 := fun hu => cl223 p2 hu
    let p21 := fun hu => cl377 p11 hu
    let p22 := fun hu => cl476 hu
    let p23 := of_not_ne (fun hu => cl150 hu p21 p22)
    let p24 := fun hu => cl319 hu p23
    let p25 := fun hu => cl171 p8 hu
    let p26 := of_not_ne (fun hu => cl74 hu p12 p25)
    let p27 := fun hu => cl298 hu p26
    let p28 := fun hu => cl506 p19 hu p15 p24 p27 p0 p12 p18
    let p29 := of_not_ne (fun hu => cl142 p20 p28 hu)
    let p30 := fun hu => cl312 hu p29
    let p31 := of_not_ne (fun hu => cl515 p4 p19 hu p18 p30)
    let p32 := fun hu => cl65 p31 hu
    let p33 := of_not_ne (fun hu => cl441 p8 hu p32 p12)
    let p34 := fun hu => cl354 hu p4
    let p35 := of_not_ne (fun hu => cl106 hu p18 p34)
    let p36 := fun hu => cl355 p35 hu
    let p37 := of_not_ne (fun hu => cl130 p36 hu p19)
    let p38 := fun hu => cl185 hu p37
    cl464 p33 p19 p32 p38
  have cl522 : col 17 = 2 → col 1 = 1 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl167 a1 hu
    let p1 := fun hu => cl164 a1 hu
    let p2 := fun hu => cl210 hu a0
    let p3 := of_not_ne (fun hu => cl22 hu p1 p2)
    let p4 := fun hu => cl214 p3 hu
    let p5 := of_not_ne (fun hu => cl521 hu a2)
    let p6 := fun hu => cl368 p5 hu
    let p7 := of_not_ne (fun hu => cl126 p4 p6 hu)
    let p8 := fun hu => cl288 hu p7
    let p9 := of_not_ne (fun hu => cl54 hu p0 p8)
    let p10 := fun hu => cl280 p9 hu
    let p11 := fun hu => cl390 hu
    let p12 := of_not_ne (fun hu => cl58 p10 p11 hu)
    let p13 := fun hu => cl294 p12 hu
    let p14 := fun hu => cl387 hu
    let p15 := fun hu => cl176 a1 hu
    let p16 := of_not_ne (fun hu => cl134 p14 p15 hu)
    let p17 := of_not_ne (fun hu => cl503 hu a2)
    let p18 := fun hu => cl190 hu p17
    let p19 := fun hu => cl182 hu p5
    let p20 := of_not_ne (fun hu => cl519 hu a2)
    let p21 := fun hu => cl170 a1 hu
    let p22 := fun hu => cl125 p5 hu
    let p23 := of_not_ne (fun hu => cl488 p20 p21 hu p22 p8 p4)
    let p24 := fun hu => cl189 hu p23
    let p25 := of_not_ne (fun hu => cl10 hu p19 p24)
    let p26 := fun hu => cl178 p25 hu
    let p27 := fun hu => cl318 a0 hu
    let p28 := of_not_ne (fun hu => cl74 hu p21 p27)
    let p29 := fun hu => cl298 hu p28
    let p30 := fun hu => cl28 p17 hu
    cl399 p13 p16 p18 p26 p29 p30 p24 p21
  have cl523 : col 15 ≠ 0 → col 1 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl387 hu
    let p1 := of_not_ne (fun hu => cl521 hu a2)
    let p2 := fun hu => cl371 p1 hu
    let p3 := of_not_ne (fun hu => cl134 p0 p2 hu)
    let p4 := fun hu => cl177 hu p3
    let p5 := of_not_ne (fun hu => cl6 a1 hu p4)
    let p6 := fun hu => cl167 p5 hu
    let p7 := fun hu => cl522 hu p5 a2
    let p8 := of_not_ne (fun hu => cl519 hu a2)
    let p9 := fun hu => cl323 hu p8
    let p10 := fun hu => cl353 hu p1
    let p11 := of_not_ne (fun hu => cl503 hu a2)
    let p12 := fun hu => cl508 hu a0 a1 p9 p10 p11
    let p13 := fun hu => cl407 hu p12 p10
    let p14 := fun hu => cl377 p8 hu
    let p15 := fun hu => cl476 hu
    let p16 := of_not_ne (fun hu => cl150 hu p14 p15)
    let p17 := fun hu => cl319 hu p16
    let p18 := of_not_ne (fun hu => cl509 p7 hu p13 p17 p10)
    let p19 := fun hu => cl214 p18 hu
    let p20 := fun hu => cl368 p1 hu
    let p21 := of_not_ne (fun hu => cl126 p19 p20 hu)
    let p22 := fun hu => cl288 hu p21
    let p23 := of_not_ne (fun hu => cl54 hu p6 p22)
    let p24 := fun hu => cl280 p23 hu
    let p25 := fun hu => cl390 hu
    let p26 := of_not_ne (fun hu => cl58 p24 p25 hu)
    let p27 := fun hu => cl294 p26 hu
    let p28 := fun hu => cl190 hu p11
    let p29 := fun hu => cl182 hu p1
    let p30 := fun hu => cl125 p1 hu
    let p31 := of_not_ne (fun hu => cl488 p8 p9 hu p30 p22 p19)
    let p32 := fun hu => cl189 hu p31
    let p33 := of_not_ne (fun hu => cl10 hu p29 p32)
    let p34 := fun hu => cl178 p33 hu
    let p35 := fun hu => cl28 p11 hu
    cl399 p27 p3 p28 p34 a0 p35 p32 p9
  have cl524 : col 1 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl519 hu a1)
    let p1 := of_not_ne (fun hu => cl523 hu a0 a1)
    let p2 := fun hu => cl295 p1 hu
    let p3 := fun hu => cl314 hu p0
    let p4 := of_not_ne (fun hu => cl66 p2 p3 hu)
    let p5 := fun hu => cl309 p4 hu
    let p6 := fun hu => cl301 p1 hu
    let p7 := of_not_ne (fun hu => cl521 hu a1)
    let p8 := fun hu => cl182 hu p7
    let p9 := fun hu => cl458 hu p5 p6 p8
    let p10 := fun hu => cl353 hu p7
    let p11 := fun hu => cl407 hu p9 p10
    let p12 := fun hu => cl298 p1 hu
    let p13 := of_not_ne (fun hu => cl501 p0 p11 p12 p10 hu)
    let p14 := fun hu => cl368 p7 hu
    let p15 := fun hu => cl304 p1 hu
    let p16 := fun hu => cl64 p1 hu
    let p17 := fun hu => cl323 hu p0
    let p18 := fun hu => cl440 hu p15 p16 p17
    let p19 := fun hu => cl441 hu p15 p16 p17
    let p20 := of_not_ne (fun hu => cl6 a0 hu p19)
    let p21 := fun hu => cl167 p20 hu
    let p22 := of_not_ne (fun hu => cl54 p18 p21 hu)
    let p23 := fun hu => cl288 p22 hu
    let p24 := of_not_ne (fun hu => cl126 hu p14 p23)
    cl214 p13 p24
  have cl525 : col 3 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl524 hu a0)
    let p1 := of_not_ne (fun hu => cl519 hu a0)
    let p2 := fun hu => cl314 hu p1
    let p3 := fun hu => cl169 p0 hu
    let p4 := of_not_ne (fun hu => cl521 hu a0)
    let p5 := fun hu => cl353 hu p4
    let p6 := fun hu => cl163 p0 hu
    let p7 := of_not_ne (fun hu => cl501 p1 hu p3 p5 p6)
    let p8 := of_not_ne (fun hu => cl407 p7 hu p5)
    let p9 := fun hu => cl172 p0 hu
    let p10 := fun hu => cl8 p0 hu
    let p11 := fun hu => cl182 hu p4
    let p12 := of_not_ne (fun hu => cl496 p8 p9 p10 p11 p5 hu)
    let p13 := fun hu => cl312 hu p12
    let p14 := of_not_ne (fun hu => cl66 hu p2 p13)
    let p15 := fun hu => cl295 hu p14
    let p16 := fun hu => cl323 hu p1
    let p17 := of_not_ne (fun hu => cl395 p0 hu p15 p16)
    let p18 := fun hu => cl261 hu p8
    let p19 := fun hu => cl186 hu p8
    let p20 := of_not_ne (fun hu => cl10 hu p11 p19)
    let p21 := fun hu => cl178 p20 hu
    let p22 := fun hu => cl394 hu p18 p21
    cl397 p17 p22 p15
  have cl526 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl190 a0 hu
    let p1 := fun hu => cl16 a0 hu
    cl503 p0 p1
  have cl529 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl28 hu a0
    let p1 := fun hu => cl192 hu a0
    cl503 p0 p1
  have cl530 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl195 hu a0
    cl525 p0
  have cl531 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl198 hu a0
    cl525 p0
  have cl533 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl386 hu
    let p1 := fun hu => cl530 hu
    cl34 a0 p0 p1
  have cl534 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl238 hu a0
    cl533 p0
  have cl535 : col 17 ≠ 0 → col 31 ≠ 1 → col 15 = 0 → col 2 ≠ 1 → col 18 = 2 → col 1 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl318 hu a4
    let p1 := of_not_ne (fun hu => cl70 a0 hu p0)
    let p2 := fun hu => cl320 p1 hu
    let p3 := fun hu => cl468 a3 hu
    let p4 := of_not_ne (fun hu => cl150 hu p2 p3)
    let p5 := fun hu => cl376 hu p4
    let p6 := fun hu => cl324 a4 hu
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := fun hu => cl76 hu a4
    let p9 := fun hu => cl272 hu p1
    let p10 := fun hu => cl406 hu a5 a3 p7 p9
    let p11 := fun hu => cl163 a5 hu
    let p12 := fun hu => cl457 hu a1 p10 p11
    let p13 := of_not_ne (fun hu => cl501 p7 hu p8 p12 p11)
    let p14 := of_not_ne (fun hu => cl407 p13 hu p12)
    let p15 := fun hu => cl295 a2 hu
    let p16 := fun hu => cl314 hu p7
    let p17 := of_not_ne (fun hu => cl66 p15 p16 hu)
    let p18 := fun hu => cl309 p17 hu
    let p19 := fun hu => cl301 a2 hu
    cl458 p14 p18 p19 a3
  have cl536 : col 35 = 0 → col 30 ≠ 0 → col 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl223 hu a0
    let p1 := fun hu => cl529 hu
    let p2 := of_not_ne (fun hu => cl26 p0 hu p1)
    let p3 := fun hu => cl221 p2 hu
    let p4 := fun hu => cl187 hu a0
    let p5 := of_not_ne (fun hu => cl10 p4 a2 hu)
    let p6 := fun hu => cl183 p5 hu
    cl122 a1 p3 p6
  have cl537 : col 31 = 0 → col 15 = 0 → col 2 ≠ 1 → col 18 = 2 → col 1 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl127 a0 hu
    let p1 := of_not_ne (fun hu => cl535 hu p0 a1 a2 a3 a4)
    let p2 := fun hu => cl71 p1 hu
    let p3 := fun hu => cl513 hu p2
    let p4 := fun hu => cl271 hu p1
    let p5 := of_not_ne (fun hu => cl50 p4 hu p3)
    let p6 := fun hu => cl275 p5 hu
    let p7 := fun hu => cl492 hu p3 p6
    let p8 := fun hu => cl367 hu a0
    let p9 := fun hu => cl536 hu p8 a2
    let p10 := fun hu => cl319 p1 hu
    let p11 := fun hu => cl468 a2 hu
    let p12 := of_not_ne (fun hu => cl150 p10 hu p11)
    let p13 := fun hu => cl377 hu p12
    let p14 := fun hu => cl324 a3 hu
    let p15 := of_not_ne (fun hu => cl146 hu p13 p14)
    let p16 := fun hu => cl331 hu p15
    let p17 := fun hu => cl531 hu
    let p18 := of_not_ne (fun hu => cl78 p16 hu p17)
    let p19 := fun hu => cl329 p18 hu
    let p20 := of_not_ne (fun hu => cl142 p9 p19 hu)
    let p21 := fun hu => cl312 hu p20
    let p22 := fun hu => cl63 a1 hu
    let p23 := fun hu => cl516 hu p7 p21 p22
    let p24 := fun hu => cl189 hu p20
    cl10 p23 a2 p24
  have cl538 : col 35 = 2 → col 15 = 0 → col 2 ≠ 1 → col 18 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl385 hu
    let p1 := fun hu => cl189 hu a0
    let p2 := of_not_ne (fun hu => cl10 hu a2 p1)
    let p3 := fun hu => cl312 hu a0
    let p4 := fun hu => cl63 a1 hu
    let p5 := of_not_ne (fun hu => cl516 p2 hu p3 p4)
    let p6 := fun hu => cl237 hu p5
    let p7 := of_not_ne (fun hu => cl30 p0 hu p6)
    let p8 := fun hu => cl230 p7 hu
    let p9 := fun hu => cl295 a1 hu
    let p10 := of_not_ne (fun hu => cl66 p9 hu p3)
    let p11 := fun hu => cl314 p10 hu
    let p12 := fun hu => cl324 a3 hu
    let p13 := of_not_ne (fun hu => cl146 hu p11 p12)
    let p14 := fun hu => cl376 p13 hu
    let p15 := fun hu => cl468 a2 hu
    let p16 := of_not_ne (fun hu => cl150 p14 hu p15)
    let p17 := fun hu => cl320 hu p16
    let p18 := fun hu => cl513 hu p17
    let p19 := of_not_ne (fun hu => cl50 hu p8 p18)
    let p20 := fun hu => cl318 hu a3
    let p21 := of_not_ne (fun hu => cl70 hu p17 p20)
    cl271 p19 p21
  have cl539 : col 2 = 0 → col 35 ≠ 2 → col 22 ≠ 0 → col 16 ≠ 0 → col 2 ≠ 1 → col 36 ≠ 2 → col 1 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl187 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 hu a1)
    let p2 := fun hu => cl329 hu p1
    let p3 := fun hu => cl531 hu
    let p4 := of_not_ne (fun hu => cl78 hu p2 p3)
    let p5 := fun hu => cl331 p4 hu
    let p6 := of_not_ne (fun hu => cl146 p5 hu a5)
    let p7 := fun hu => cl311 hu p1
    let p8 := of_not_ne (fun hu => cl66 a3 p7 hu)
    let p9 := fun hu => cl309 p8 hu
    let p10 := fun hu => cl458 hu p9 a2 a4
    let p11 := fun hu => cl184 a0 hu
    let p12 := of_not_ne (fun hu => cl130 p11 hu p10)
    let p13 := fun hu => cl356 hu p12
    let p14 := fun hu => cl407 hu p10 p13
    let p15 := fun hu => cl169 a6 hu
    let p16 := fun hu => cl163 a6 hu
    cl501 p6 p14 p15 p13 p16
  have cl540 : col 12 = 2 → col 32 ≠ 2 → col 30 ≠ 2 → col 35 ≠ 2 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl513 a0 hu)
    let p1 := fun hu => cl320 p0 hu
    let p2 := fun hu => cl476 hu
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := fun hu => cl376 hu p3
    let p5 := of_not_ne (fun hu => cl146 p4 hu a4)
    let p6 := fun hu => cl332 hu p5
    let p7 := fun hu => cl531 hu
    let p8 := of_not_ne (fun hu => cl78 hu p6 p7)
    let p9 := of_not_ne (fun hu => cl407 a0 a1 hu)
    let p10 := fun hu => cl353 p9 hu
    let p11 := of_not_ne (fun hu => cl122 hu p10 a2)
    let p12 := fun hu => cl220 hu p11
    let p13 := fun hu => cl529 hu
    let p14 := of_not_ne (fun hu => cl26 p12 hu p13)
    let p15 := fun hu => cl224 p14 hu
    let p16 := of_not_ne (fun hu => cl142 hu p15 a3)
    cl328 p8 p16
  have cl541 : col 36 = 1 → col 12 ≠ 2 → col 30 ≠ 2 → col 35 ≠ 2 → col 1 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl169 a4 hu
    let p1 := fun hu => cl163 a4 hu
    let p2 := of_not_ne (fun hu => cl501 a0 a1 p0 hu p1)
    let p3 := fun hu => cl353 p2 hu
    let p4 := of_not_ne (fun hu => cl122 hu p3 a2)
    let p5 := fun hu => cl220 hu p4
    let p6 := fun hu => cl332 hu a0
    let p7 := fun hu => cl531 hu
    let p8 := of_not_ne (fun hu => cl78 hu p6 p7)
    let p9 := fun hu => cl328 p8 hu
    let p10 := of_not_ne (fun hu => cl142 p9 hu a3)
    let p11 := fun hu => cl224 hu p10
    let p12 := fun hu => cl529 hu
    cl26 p5 p11 p12
  have cl542 : col 15 = 0 → col 2 ≠ 1 → col 18 = 2 → col 1 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl163 a3 hu
    let p1 := fun hu => cl538 hu a0 a1 a2
    let p2 := fun hu => cl301 a0 hu
    let p3 := fun hu => cl295 a0 hu
    let p4 := fun hu => cl324 a2 hu
    let p5 := fun hu => cl539 hu p1 p2 p3 a1 p4 a3
    let p6 := of_not_ne (fun hu => cl10 p5 a1 hu)
    let p7 := fun hu => cl186 p6 hu
    let p8 := fun hu => cl183 p6 hu
    let p9 := fun hu => cl540 hu p7 p8 p1 p4
    let p10 := fun hu => cl541 hu p9 p8 p1 a3
    let p11 := of_not_ne (fun hu => cl146 hu p10 p4)
    let p12 := fun hu => cl331 hu p11
    let p13 := fun hu => cl531 hu
    let p14 := of_not_ne (fun hu => cl78 p12 hu p13)
    let p15 := fun hu => cl329 p14 hu
    let p16 := of_not_ne (fun hu => cl142 hu p15 p1)
    let p17 := of_not_ne (fun hu => cl536 p16 hu a1)
    let p18 := fun hu => cl352 hu p17
    let p19 := fun hu => cl376 p11 hu
    let p20 := fun hu => cl468 a1 hu
    let p21 := of_not_ne (fun hu => cl150 p19 hu p20)
    let p22 := fun hu => cl320 hu p21
    let p23 := fun hu => cl318 hu a2
    let p24 := of_not_ne (fun hu => cl70 hu p22 p23)
    let p25 := fun hu => cl271 hu p24
    let p26 := of_not_ne (fun hu => cl50 p25 hu p9)
    let p27 := fun hu => cl275 p26 hu
    let p28 := of_not_ne (fun hu => cl106 p18 p27 hu)
    let p29 := fun hu => cl213 hu p28
    let p30 := of_not_ne (fun hu => cl22 p0 hu p29)
    let p31 := fun hu => cl537 hu a0 a1 a2 a3
    let p32 := fun hu => cl223 hu p16
    let p33 := fun hu => cl529 hu
    let p34 := of_not_ne (fun hu => cl26 p32 hu p33)
    let p35 := fun hu => cl526 hu
    let p36 := of_not_ne (fun hu => cl396 p34 hu p35)
    let p37 := fun hu => cl348 p36 hu
    let p38 := of_not_ne (fun hu => cl126 p31 hu p37)
    cl215 p30 p38
  have cl543 : col 30 ≠ 2 → col 35 ≠ 2 → col 32 ≠ 2 → col 2 ≠ 1 → col 18 = 2 → col 1 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl163 a5 hu
    let p1 := fun hu => cl324 a4 hu
    let p2 := fun hu => cl540 hu a2 a0 a1 p1
    let p3 := fun hu => cl541 hu p2 a0 a1 a5
    let p4 := of_not_ne (fun hu => cl146 hu p3 p1)
    let p5 := fun hu => cl331 hu p4
    let p6 := fun hu => cl531 hu
    let p7 := of_not_ne (fun hu => cl78 p5 hu p6)
    let p8 := fun hu => cl329 p7 hu
    let p9 := of_not_ne (fun hu => cl142 hu p8 a1)
    let p10 := of_not_ne (fun hu => cl536 p9 hu a3)
    let p11 := fun hu => cl352 hu p10
    let p12 := fun hu => cl376 p4 hu
    let p13 := fun hu => cl468 a3 hu
    let p14 := of_not_ne (fun hu => cl150 p12 hu p13)
    let p15 := fun hu => cl320 hu p14
    let p16 := fun hu => cl318 hu a4
    let p17 := of_not_ne (fun hu => cl70 hu p15 p16)
    let p18 := fun hu => cl271 hu p17
    let p19 := of_not_ne (fun hu => cl50 p18 hu p2)
    let p20 := fun hu => cl275 p19 hu
    let p21 := of_not_ne (fun hu => cl106 p11 p20 hu)
    let p22 := fun hu => cl213 hu p21
    let p23 := of_not_ne (fun hu => cl22 p0 hu p22)
    let p24 := fun hu => cl367 p10 hu
    let p25 := fun hu => cl223 hu p9
    let p26 := fun hu => cl529 hu
    let p27 := of_not_ne (fun hu => cl26 p25 hu p26)
    let p28 := fun hu => cl526 hu
    let p29 := of_not_ne (fun hu => cl396 p27 hu p28)
    let p30 := fun hu => cl348 p29 hu
    let p31 := of_not_ne (fun hu => cl126 p24 hu p30)
    cl215 p23 p31
  have cl544 : col 35 ≠ 2 → col 22 = 2 → col 2 ≠ 1 → col 18 = 2 → col 1 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl336 hu a1
    let p1 := fun hu => cl92 hu a1
    let p2 := fun hu => cl458 hu p0 p1 a2
    let p3 := of_not_ne (fun hu => cl543 hu a0 p2 a2 a3 a4)
    let p4 := fun hu => cl183 hu p3
    let p5 := of_not_ne (fun hu => cl10 hu a2 p4)
    let p6 := fun hu => cl324 a3 hu
    let p7 := of_not_ne (fun hu => cl539 p5 a0 p1 hu a2 p6 a4)
    let p8 := fun hu => cl313 p7 hu
    let p9 := fun hu => cl125 hu p3
    let p10 := fun hu => cl178 p5 hu
    let p11 := of_not_ne (fun hu => cl401 a1 p9 p10 p4 hu)
    let p12 := fun hu => cl53 p11 hu
    let p13 := fun hu => cl76 hu a3
    let p14 := fun hu => cl275 p11 hu
    let p15 := fun hu => cl163 a4 hu
    let p16 := fun hu => cl501 hu p12 p13 p14 p15
    cl146 p8 p16 p6
  have cl545 : col 2 ≠ 1 → col 18 ≠ 1 → col 1 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl169 a2 hu
    let p1 := of_not_ne (fun hu => cl74 p0 a1 hu)
    let p2 := fun hu => cl542 hu a0 p1 a2
    let p3 := fun hu => cl300 hu p1
    let p4 := of_not_ne (fun hu => cl62 p2 hu p3)
    let p5 := fun hu => cl296 p4 hu
    let p6 := of_not_ne (fun hu => cl395 a2 hu p2 a1)
    let p7 := of_not_ne (fun hu => cl397 p6 hu p2)
    let p8 := of_not_ne (fun hu => cl544 hu p7 a0 p1 a2)
    let p9 := fun hu => cl312 hu p8
    let p10 := of_not_ne (fun hu => cl66 hu p5 p9)
    let p11 := fun hu => cl313 p10 hu
    let p12 := fun hu => cl324 p1 hu
    let p13 := of_not_ne (fun hu => cl146 p11 hu p12)
    let p14 := fun hu => cl336 hu p7
    let p15 := fun hu => cl92 hu p7
    let p16 := fun hu => cl458 hu p14 p15 a0
    let p17 := fun hu => cl189 hu p8
    let p18 := of_not_ne (fun hu => cl10 hu a0 p17)
    let p19 := fun hu => cl184 p18 hu
    let p20 := of_not_ne (fun hu => cl130 p19 hu p16)
    let p21 := fun hu => cl356 hu p20
    let p22 := fun hu => cl407 hu p16 p21
    let p23 := fun hu => cl163 a2 hu
    cl501 p13 p22 p0 p21 p23
  have cl546 : col 12 = 2 → col 16 ≠ 2 → col 18 ≠ 1 → col 1 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl513 a0 hu)
    let p1 := fun hu => cl320 p0 hu
    let p2 := fun hu => cl476 hu
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := fun hu => cl376 hu p3
    let p5 := fun hu => cl169 a3 hu
    let p6 := of_not_ne (fun hu => cl74 p5 a2 hu)
    let p7 := fun hu => cl324 p6 hu
    let p8 := of_not_ne (fun hu => cl146 p4 hu p7)
    let p9 := fun hu => cl314 hu p8
    let p10 := of_not_ne (fun hu => cl66 hu p9 a1)
    let p11 := fun hu => cl295 hu p10
    let p12 := of_not_ne (fun hu => cl395 a3 hu p11 a2)
    let p13 := of_not_ne (fun hu => cl397 p12 hu p11)
    let p14 := of_not_ne (fun hu => cl545 hu a2 a3)
    let p15 := fun hu => cl182 p14 hu
    let p16 := fun hu => cl307 p10 hu
    let p17 := fun hu => cl13 p14 hu
    let p18 := fun hu => cl53 hu a0
    cl401 p13 p15 p16 p17 p18
  have cl547 : col 36 = 1 → col 16 ≠ 2 → col 18 ≠ 1 → col 1 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := of_not_ne (fun hu => cl66 hu p0 a1)
    let p2 := fun hu => cl295 hu p1
    let p3 := of_not_ne (fun hu => cl395 a3 hu p2 a2)
    let p4 := of_not_ne (fun hu => cl397 p3 hu p2)
    let p5 := of_not_ne (fun hu => cl545 hu a2 a3)
    let p6 := fun hu => cl182 p5 hu
    let p7 := fun hu => cl307 p1 hu
    let p8 := fun hu => cl13 p5 hu
    let p9 := of_not_ne (fun hu => cl401 p4 p6 p7 p8 hu)
    let p10 := fun hu => cl377 a0 hu
    let p11 := fun hu => cl449 a0 hu
    let p12 := of_not_ne (fun hu => cl150 hu p10 p11)
    let p13 := fun hu => cl319 hu p12
    let p14 := fun hu => cl169 a3 hu
    let p15 := of_not_ne (fun hu => cl74 p14 a2 hu)
    let p16 := fun hu => cl318 hu p15
    let p17 := of_not_ne (fun hu => cl70 p13 hu p16)
    cl272 p9 p17
  have cl548 : col 16 ≠ 2 → col 18 ≠ 1 → col 1 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl545 hu a1 a2)
    let p1 := fun hu => cl182 p0 hu
    let p2 := fun hu => cl546 hu a0 a1 a2
    let p3 := fun hu => cl547 hu a0 a1 a2
    let p4 := fun hu => cl169 a2 hu
    let p5 := of_not_ne (fun hu => cl74 p4 a1 hu)
    let p6 := fun hu => cl324 p5 hu
    let p7 := of_not_ne (fun hu => cl146 hu p3 p6)
    let p8 := fun hu => cl376 p7 hu
    let p9 := fun hu => cl476 hu
    let p10 := of_not_ne (fun hu => cl150 p8 hu p9)
    let p11 := fun hu => cl320 hu p10
    let p12 := fun hu => cl318 hu p5
    let p13 := of_not_ne (fun hu => cl70 hu p11 p12)
    let p14 := fun hu => cl271 hu p13
    let p15 := of_not_ne (fun hu => cl50 p14 hu p2)
    let p16 := fun hu => cl275 p15 hu
    let p17 := fun hu => cl492 hu p2 p16
    let p18 := fun hu => cl313 hu p7
    let p19 := of_not_ne (fun hu => cl66 p18 hu a0)
    let p20 := fun hu => cl296 hu p19
    let p21 := fun hu => cl515 hu p17 p20 p16 a0
    let p22 := of_not_ne (fun hu => cl122 hu p1 p21)
    let p23 := fun hu => cl367 p22 hu
    let p24 := fun hu => cl163 a2 hu
    let p25 := fun hu => cl352 hu p22
    let p26 := of_not_ne (fun hu => cl106 p25 p16 hu)
    let p27 := fun hu => cl213 hu p26
    let p28 := of_not_ne (fun hu => cl22 p24 hu p27)
    let p29 := fun hu => cl215 p28 hu
    let p30 := fun hu => cl220 hu p22
    let p31 := fun hu => cl529 hu
    let p32 := of_not_ne (fun hu => cl26 p30 hu p31)
    let p33 := fun hu => cl526 hu
    let p34 := of_not_ne (fun hu => cl396 p32 hu p33)
    let p35 := fun hu => cl348 p34 hu
    cl126 p23 p29 p35
  have cl549 : col 18 ≠ 1 → col 1 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl545 hu a0 a1)
    let p1 := fun hu => cl182 p0 hu
    let p2 := fun hu => cl185 p0 hu
    let p3 := fun hu => cl188 p0 hu
    let p4 := of_not_ne (fun hu => cl548 hu a0 a1)
    let p5 := fun hu => cl312 p4 hu
    let p6 := of_not_ne (fun hu => cl142 hu p3 p5)
    let p7 := fun hu => cl328 hu p6
    let p8 := fun hu => cl531 hu
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl332 p9 hu
    let p11 := fun hu => cl315 p4 hu
    let p12 := of_not_ne (fun hu => cl146 hu p10 p11)
    let p13 := fun hu => cl376 p12 hu
    let p14 := fun hu => cl476 hu
    let p15 := of_not_ne (fun hu => cl150 p13 hu p14)
    let p16 := fun hu => cl320 hu p15
    let p17 := fun hu => cl513 hu p16
    let p18 := fun hu => cl169 a1 hu
    let p19 := of_not_ne (fun hu => cl74 p18 a0 hu)
    let p20 := fun hu => cl318 hu p19
    let p21 := of_not_ne (fun hu => cl70 hu p16 p20)
    let p22 := fun hu => cl271 hu p21
    let p23 := of_not_ne (fun hu => cl50 p22 hu p17)
    let p24 := fun hu => cl275 p23 hu
    let p25 := fun hu => cl492 hu p17 p24
    let p26 := of_not_ne (fun hu => cl130 hu p2 p25)
    let p27 := fun hu => cl355 hu p26
    let p28 := of_not_ne (fun hu => cl106 p27 p24 hu)
    let p29 := fun hu => cl354 p28 hu
    let p30 := of_not_ne (fun hu => cl122 hu p1 p29)
    let p31 := fun hu => cl367 p30 hu
    let p32 := fun hu => cl163 a1 hu
    let p33 := fun hu => cl213 hu p28
    let p34 := of_not_ne (fun hu => cl22 p32 hu p33)
    let p35 := fun hu => cl215 p34 hu
    let p36 := fun hu => cl223 hu p6
    let p37 := fun hu => cl529 hu
    let p38 := of_not_ne (fun hu => cl26 p36 hu p37)
    let p39 := fun hu => cl526 hu
    let p40 := of_not_ne (fun hu => cl396 p38 hu p39)
    let p41 := fun hu => cl348 p40 hu
    cl126 p31 p35 p41
  have cl550 : col 26 = 2 → col 6 = 1 → col 5 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl221 a1 hu
    let p1 := fun hu => cl354 a0 hu
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl367 p2 hu
    let p4 := fun hu => cl213 hu a0
    let p5 := of_not_ne (fun hu => cl22 a2 hu p4)
    let p6 := fun hu => cl215 p5 hu
    let p7 := fun hu => cl534 hu
    let p8 := fun hu => cl218 a1 hu
    let p9 := of_not_ne (fun hu => cl98 p7 p8 hu)
    let p10 := fun hu => cl348 p9 hu
    cl126 p3 p6 p10
  have cl551 : col 26 ≠ 1 → col 26 ≠ 2 → col 35 = 0 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl106 hu a0 a1)
    let p1 := fun hu => cl352 p0 hu
    let p2 := of_not_ne (fun hu => cl536 a2 p1 hu)
    let p3 := fun hu => cl355 p0 hu
    let p4 := fun hu => cl492 hu a3 a0
    let p5 := of_not_ne (fun hu => cl130 p3 hu p4)
    cl185 p2 p5
  have cl552 : col 26 = 1 → col 1 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl275 hu a0
    let p1 := of_not_ne (fun hu => cl549 hu a1)
    let p2 := fun hu => cl317 hu p1
    let p3 := fun hu => cl513 hu p2
    let p4 := of_not_ne (fun hu => cl50 hu p0 p3)
    let p5 := fun hu => cl163 a1 hu
    let p6 := fun hu => cl212 hu a0
    let p7 := of_not_ne (fun hu => cl22 p5 p6 hu)
    let p8 := fun hu => cl210 p7 hu
    let p9 := of_not_ne (fun hu => cl70 hu p2 p8)
    cl271 p4 p9
  have cl553 : col 35 = 1 → col 1 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl311 hu a0
    let p1 := fun hu => cl329 hu a0
    let p2 := fun hu => cl531 hu
    let p3 := of_not_ne (fun hu => cl78 hu p1 p2)
    let p4 := fun hu => cl331 p3 hu
    let p5 := of_not_ne (fun hu => cl549 hu a1)
    let p6 := fun hu => cl323 p5 hu
    let p7 := of_not_ne (fun hu => cl146 p4 p6 hu)
    let p8 := fun hu => cl315 hu p7
    let p9 := of_not_ne (fun hu => cl66 hu p0 p8)
    let p10 := fun hu => cl295 hu p9
    let p11 := fun hu => cl299 hu p5
    let p12 := of_not_ne (fun hu => cl62 p10 p11 hu)
    let p13 := fun hu => cl172 a1 hu
    let p14 := fun hu => cl8 a1 hu
    let p15 := fun hu => cl188 hu a0
    let p16 := fun hu => cl552 hu a1
    let p17 := fun hu => cl145 a0 hu
    let p18 := fun hu => cl496 hu p13 p14 p15 p16 p17
    let p19 := fun hu => cl516 hu p18 p8 p11
    let p20 := of_not_ne (fun hu => cl10 p19 p15 hu)
    let p21 := of_not_ne (fun hu => cl427 hu p10 p20 p0)
    cl303 p12 p21
  have cl554 : col 35 = 0 → col 1 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl552 hu a1
    let p1 := fun hu => cl223 hu a0
    let p2 := fun hu => cl529 hu
    let p3 := of_not_ne (fun hu => cl26 p1 hu p2)
    let p4 := fun hu => cl163 a1 hu
    let p5 := fun hu => cl550 hu p3 p4
    let p6 := of_not_ne (fun hu => cl549 hu a1)
    let p7 := fun hu => cl317 hu p6
    let p8 := fun hu => cl513 hu p7
    cl551 p0 p5 a0 p8
  have cl555 : col 1 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl549 hu a0)
    let p1 := fun hu => cl317 hu p0
    let p2 := fun hu => cl513 hu p1
    let p3 := fun hu => cl552 hu a0
    let p4 := fun hu => cl492 hu p2 p3
    let p5 := fun hu => cl554 hu a0
    let p6 := fun hu => cl553 hu a0
    let p7 := of_not_ne (fun hu => cl142 p5 p6 hu)
    let p8 := fun hu => cl312 hu p7
    let p9 := fun hu => cl299 hu p0
    let p10 := fun hu => cl516 hu p4 p8 p9
    let p11 := fun hu => cl189 hu p7
    let p12 := of_not_ne (fun hu => cl10 p10 hu p11)
    let p13 := fun hu => cl182 p12 hu
    let p14 := fun hu => cl515 hu p4 p9 p3 p8
    let p15 := of_not_ne (fun hu => cl122 hu p13 p14)
    let p16 := fun hu => cl352 hu p15
    let p17 := of_not_ne (fun hu => cl106 p16 p3 hu)
    let p18 := fun hu => cl220 hu p15
    let p19 := fun hu => cl529 hu
    let p20 := of_not_ne (fun hu => cl26 p18 hu p19)
    let p21 := fun hu => cl163 a0 hu
    cl550 p17 p20 p21
  have cl556 : col 26 = 2 → col 5 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl550 a0 hu a1
    let p2 := fun hu => cl529 hu
    let p3 := of_not_ne (fun hu => cl26 hu p1 p2)
    let p4 := fun hu => cl220 p3 hu
    let p5 := fun hu => cl354 a0 hu
    let p6 := of_not_ne (fun hu => cl122 p4 hu p5)
    let p7 := fun hu => cl371 p6 hu
    let p8 := fun hu => cl555 hu
    let p9 := fun hu => cl213 hu a0
    let p10 := of_not_ne (fun hu => cl22 a1 hu p9)
    let p11 := fun hu => cl164 hu p10
    let p12 := of_not_ne (fun hu => cl6 p8 p11 hu)
    let p13 := fun hu => cl177 p12 hu
    cl134 p0 p7 p13
  have cl557 : col 5 = 1 → col 26 = 0 → col 26 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl164 hu a0
    let p2 := of_not_ne (fun hu => cl6 p0 p1 hu)
    let p3 := fun hu => cl352 a1 hu
    let p4 := fun hu => cl387 hu
    let p5 := fun hu => cl177 p2 hu
    let p6 := of_not_ne (fun hu => cl134 p4 hu p5)
    let p7 := fun hu => cl371 hu p6
    let p8 := of_not_ne (fun hu => cl122 p3 p7 hu)
    let p9 := fun hu => cl209 a0 hu
    let p10 := fun hu => cl513 hu p9
    let p11 := fun hu => cl492 hu p10 a2
    let p12 := of_not_ne (fun hu => cl515 p8 p11 hu a2 a3)
    let p13 := fun hu => cl65 p12 hu
    let p14 := fun hu => cl299 p12 hu
    let p15 := of_not_ne (fun hu => cl441 p2 hu p13 p14)
    let p16 := fun hu => cl355 a1 hu
    let p17 := of_not_ne (fun hu => cl130 p16 hu p11)
    let p18 := fun hu => cl185 hu p17
    cl464 p15 p11 p13 p18
  have cl558 : col 12 ≠ 2 → col 2 = 0 → col 5 ≠ 0 → col 26 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl556 hu a2
    let p1 := of_not_ne (fun hu => cl106 hu a3 p0)
    let p2 := fun hu => cl557 hu p1 a3 a4
    let p3 := of_not_ne (fun hu => cl22 a2 p2 hu)
    let p4 := fun hu => cl165 hu p3
    let p5 := fun hu => cl492 hu a0 a3
    let p6 := of_not_ne (fun hu => cl516 a1 p5 a4 hu)
    let p7 := fun hu => cl65 p6 hu
    let p8 := fun hu => cl11 a1 hu
    let p9 := fun hu => cl464 hu p5 p7 p8
    let p10 := fun hu => cl296 p6 hu
    let p11 := fun hu => cl63 hu p6
    let p12 := fun hu => cl555 hu
    let p13 := fun hu => cl299 p6 hu
    let p14 := of_not_ne (fun hu => cl504 p4 p9 a0 p10 a2 hu p11 p12 p13 a3)
    let p15 := fun hu => cl316 p14 hu
    let p16 := of_not_ne (fun hu => cl74 p15 p13 hu)
    let p17 := of_not_ne (fun hu => cl66 hu p10 a4)
    let p18 := fun hu => cl313 p17 hu
    let p19 := fun hu => cl501 hu a0 p15 a3 a2
    let p20 := of_not_ne (fun hu => cl146 p18 p19 hu)
    cl324 p16 p20
  have cl559 : col 15 = 0 → col 2 ≠ 1 → col 18 ≠ 1 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl298 a0 hu
    let p1 := fun hu => cl538 a3 a0 a1 hu
    cl74 p0 a2 p1
  have cl560 : col 5 ≠ 0 → col 26 ≠ 1 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl555 hu
    let p2 := fun hu => cl556 hu a0
    let p3 := of_not_ne (fun hu => cl106 hu a1 p2)
    let p4 := fun hu => cl312 hu a2
    let p5 := fun hu => cl557 hu p3 a1 p4
    let p6 := of_not_ne (fun hu => cl22 a0 p5 hu)
    let p7 := fun hu => cl165 hu p6
    let p8 := of_not_ne (fun hu => cl6 p1 hu p7)
    let p9 := fun hu => cl176 p8 hu
    let p10 := of_not_ne (fun hu => cl134 p0 p9 hu)
    let p11 := fun hu => cl526 hu
    let p12 := fun hu => cl352 p3 hu
    let p13 := fun hu => cl372 hu p10
    let p14 := of_not_ne (fun hu => cl122 p12 hu p13)
    let p15 := fun hu => cl182 hu p14
    let p16 := fun hu => cl189 hu a2
    let p17 := of_not_ne (fun hu => cl10 hu p15 p16)
    let p18 := fun hu => cl178 p17 hu
    let p19 := fun hu => cl170 p8 hu
    let p20 := fun hu => cl559 hu p15 p19 a2
    let p21 := fun hu => cl225 hu a2
    let p22 := fun hu => cl398 hu p10 p11 p18 p20 p21 p19
    let p23 := fun hu => cl407 hu p22 a1
    cl558 p23 p17 a0 a1 p4
  have cl561 : col 2 ≠ 1 → col 26 ≠ 1 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl189 hu a2
    let p1 := of_not_ne (fun hu => cl10 hu a0 p0)
    let p2 := of_not_ne (fun hu => cl560 hu a1 a2)
    let p3 := fun hu => cl211 p2 hu
    let p4 := of_not_ne (fun hu => cl106 p3 a1 hu)
    let p5 := fun hu => cl357 p4 hu
    let p6 := fun hu => cl312 hu a2
    let p7 := of_not_ne (fun hu => cl516 p1 p5 p6 hu)
    let p8 := fun hu => cl65 p7 hu
    let p9 := fun hu => cl464 hu p5 p8 a0
    let p10 := fun hu => cl208 p2 hu
    let p11 := fun hu => cl181 p1 hu
    let p12 := of_not_ne (fun hu => cl512 p2 hu a1 p11)
    let p13 := fun hu => cl170 p12 hu
    let p14 := fun hu => cl214 p2 hu
    let p15 := of_not_ne (fun hu => cl484 p8 p9 p10 p13 hu p14)
    let p16 := fun hu => cl354 p4 hu
    let p17 := of_not_ne (fun hu => cl122 p11 hu p16)
    let p18 := fun hu => cl368 p17 hu
    let p19 := of_not_ne (fun hu => cl126 p14 p18 hu)
    cl288 p15 p19
  have cl562 : col 15 = 1 → col 29 ≠ 0 → col 1 ≠ 2 → col 20 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl296 a0 hu
    let p1 := of_not_ne (fun hu => cl66 hu p0 a4)
    let p2 := fun hu => cl307 p1 hu
    let p3 := fun hu => cl63 hu a0
    let p4 := fun hu => cl299 a0 hu
    let p5 := of_not_ne (fun hu => cl414 hu p3 a1 a2 p4)
    let p6 := fun hu => cl336 hu p5
    cl82 p2 a3 p6
  have cl563 : col 26 ≠ 1 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl390 hu
    let p1 := of_not_ne (fun hu => cl560 hu a0 a1)
    let p2 := fun hu => cl214 p1 hu
    let p3 := of_not_ne (fun hu => cl561 hu a0 a1)
    let p4 := fun hu => cl182 p3 hu
    let p5 := fun hu => cl211 p1 hu
    let p6 := of_not_ne (fun hu => cl106 p5 a0 hu)
    let p7 := fun hu => cl354 p6 hu
    let p8 := of_not_ne (fun hu => cl122 hu p4 p7)
    let p9 := fun hu => cl220 hu p8
    let p10 := fun hu => cl225 hu a1
    let p11 := of_not_ne (fun hu => cl26 p9 hu p10)
    let p12 := fun hu => cl526 hu
    let p13 := of_not_ne (fun hu => cl396 p11 hu p12)
    let p14 := fun hu => cl348 p13 hu
    let p15 := of_not_ne (fun hu => cl126 p2 hu p14)
    let p16 := of_not_ne (fun hu => cl402 p15 hu p12 p10)
    let p17 := fun hu => cl282 p16 hu
    let p18 := of_not_ne (fun hu => cl58 hu p0 p17)
    let p19 := fun hu => cl292 p18 hu
    let p20 := fun hu => cl168 hu p16
    let p21 := fun hu => cl179 p3 hu
    let p22 := fun hu => cl312 hu a1
    let p23 := fun hu => cl562 hu p19 p20 p21 p22
    let p24 := fun hu => cl555 hu
    let p25 := of_not_ne (fun hu => cl6 p24 hu p20)
    let p26 := fun hu => cl173 p25 hu
    let p27 := of_not_ne (fun hu => cl118 p19 p26 hu)
    let p28 := fun hu => cl306 hu p27
    let p29 := of_not_ne (fun hu => cl62 hu p23 p28)
    let p30 := fun hu => cl295 p29 hu
    let p31 := of_not_ne (fun hu => cl66 p30 hu p22)
    let p32 := fun hu => cl314 p31 hu
    let p33 := fun hu => cl298 p29 hu
    let p34 := fun hu => cl170 p25 hu
    let p35 := of_not_ne (fun hu => cl74 p33 p34 hu)
    let p36 := fun hu => cl324 p35 hu
    let p37 := of_not_ne (fun hu => cl146 hu p32 p36)
    let p38 := fun hu => cl376 p37 hu
    let p39 := fun hu => cl208 p1 hu
    let p40 := fun hu => cl318 hu p35
    let p41 := of_not_ne (fun hu => cl70 p39 hu p40)
    let p42 := fun hu => cl320 p41 hu
    let p43 := fun hu => cl476 hu
    cl150 p38 p42 p43
  have cl564 : col 15 = 0 → col 18 ≠ 1 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl563 hu a2)
    let p1 := fun hu => cl275 hu p0
    let p2 := fun hu => cl295 a0 hu
    let p3 := fun hu => cl312 hu a2
    let p4 := of_not_ne (fun hu => cl66 p2 hu p3)
    let p5 := fun hu => cl314 p4 hu
    let p6 := fun hu => cl298 a0 hu
    let p7 := of_not_ne (fun hu => cl74 p6 a1 hu)
    let p8 := fun hu => cl324 p7 hu
    let p9 := of_not_ne (fun hu => cl146 hu p5 p8)
    let p10 := fun hu => cl376 p9 hu
    let p11 := fun hu => cl476 hu
    let p12 := of_not_ne (fun hu => cl150 p10 hu p11)
    let p13 := fun hu => cl320 hu p12
    let p14 := fun hu => cl513 hu p13
    let p15 := of_not_ne (fun hu => cl50 hu p1 p14)
    let p16 := fun hu => cl318 hu p7
    let p17 := of_not_ne (fun hu => cl70 hu p13 p16)
    cl271 p15 p17
  have cl566 : col 1 ≠ 2 → col 22 ≠ 2 → col 15 ≠ 0 → col 18 ≠ 1 → col 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl405 a2 a1 hu a3
    let p2 := of_not_ne (fun hu => cl6 p1 hu a0)
    let p3 := fun hu => cl176 p2 hu
    let p4 := of_not_ne (fun hu => cl134 p0 p3 hu)
    let p5 := fun hu => cl372 hu p4
    let p6 := of_not_ne (fun hu => cl122 hu a4 p5)
    let p7 := fun hu => cl220 hu p6
    let p8 := fun hu => cl529 hu
    let p9 := of_not_ne (fun hu => cl26 p7 hu p8)
    let p10 := fun hu => cl167 p2 hu
    let p11 := of_not_ne (fun hu => cl414 a1 a2 hu a0 a3)
    let p12 := fun hu => cl292 hu p11
    let p13 := fun hu => cl390 hu
    let p14 := of_not_ne (fun hu => cl58 p12 p13 hu)
    let p15 := fun hu => cl282 hu p14
    let p16 := of_not_ne (fun hu => cl54 hu p10 p15)
    let p17 := fun hu => cl283 p16 hu
    let p18 := fun hu => cl392 hu
    let p19 := of_not_ne (fun hu => cl94 p17 p18 hu)
    let p20 := fun hu => cl342 p19 hu
    let p21 := fun hu => cl526 hu
    cl396 p9 p20 p21
  have cl567 : col 31 = 2 → col 30 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl128 hu a0
    let p1 := fun hu => cl348 hu a0
    let p2 := fun hu => cl483 hu p0 p1
    let p3 := fun hu => cl529 hu
    let p4 := of_not_ne (fun hu => cl26 hu p2 p3)
    let p5 := fun hu => cl369 hu a0
    let p6 := of_not_ne (fun hu => cl122 hu a1 p5)
    cl220 p4 p6
  have cl568 : col 13 = 2 → col 18 ≠ 1 → col 20 ≠ 1 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl564 hu a1 a3
    let p1 := fun hu => cl390 hu
    let p2 := fun hu => cl282 a0 hu
    let p3 := of_not_ne (fun hu => cl58 hu p1 p2)
    let p4 := fun hu => cl292 p3 hu
    let p5 := fun hu => cl168 hu a0
    let p6 := fun hu => cl312 hu a3
    let p7 := fun hu => cl562 hu p4 p5 a2 p6
    let p8 := of_not_ne (fun hu => cl62 p0 p7 hu)
    let p9 := of_not_ne (fun hu => cl414 hu p0 p4 p5 a1)
    cl303 p8 p9
  have cl569 : col 13 ≠ 2 → col 26 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl552 a1 hu
    let p1 := fun hu => cl526 hu
    let p2 := fun hu => cl529 hu
    let p3 := fun hu => cl402 hu a0 p1 p2
    let p4 := fun hu => cl353 a1 hu
    let p5 := fun hu => cl567 hu p4
    let p6 := of_not_ne (fun hu => cl126 hu p3 p5)
    let p7 := fun hu => cl286 hu p6
    let p8 := of_not_ne (fun hu => cl54 p7 hu a0)
    let p9 := fun hu => cl167 hu p8
    let p10 := fun hu => cl214 hu p6
    let p11 := fun hu => cl212 hu a1
    let p12 := of_not_ne (fun hu => cl22 p10 p11 hu)
    let p13 := fun hu => cl165 hu p12
    cl6 p0 p9 p13
  have cl570 : col 35 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl563 hu a0)
    let p1 := of_not_ne (fun hu => cl569 hu p0)
    let p2 := fun hu => cl168 hu p1
    let p3 := fun hu => cl555 hu
    let p4 := of_not_ne (fun hu => cl6 p3 hu p2)
    let p5 := fun hu => cl170 p4 hu
    let p6 := fun hu => cl564 hu p5 a0
    let p7 := fun hu => cl353 p0 hu
    let p8 := of_not_ne (fun hu => cl566 p2 hu p6 p5 p7)
    let p9 := of_not_ne (fun hu => cl568 p1 p5 hu a0)
    let p10 := fun hu => cl83 hu p9
    let p11 := fun hu => cl189 hu a0
    let p12 := fun hu => cl275 hu p0
    cl401 p8 p7 p10 p11 p12
  have cl571 : col 13 = 2 → col 18 ≠ 1 → col 31 ≠ 1 → col 35 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl288 a0 hu
    let p1 := of_not_ne (fun hu => cl126 hu a2 p0)
    let p2 := fun hu => cl214 hu p1
    let p3 := fun hu => cl549 a1 hu
    let p4 := fun hu => cl168 hu a0
    let p5 := of_not_ne (fun hu => cl6 p3 hu p4)
    let p6 := fun hu => cl164 p5 hu
    let p7 := of_not_ne (fun hu => cl22 p2 p6 hu)
    let p8 := fun hu => cl210 p7 hu
    let p9 := fun hu => cl390 hu
    let p10 := fun hu => cl282 a0 hu
    let p11 := of_not_ne (fun hu => cl58 hu p9 p10)
    let p12 := fun hu => cl292 p11 hu
    let p13 := fun hu => cl188 hu a3
    let p14 := fun hu => cl387 hu
    let p15 := fun hu => cl176 p5 hu
    let p16 := of_not_ne (fun hu => cl134 p14 p15 hu)
    let p17 := fun hu => cl372 hu p16
    let p18 := fun hu => cl457 hu a2 p17 p2
    let p19 := fun hu => cl145 a3 hu
    let p20 := fun hu => cl496 hu p12 p4 p13 p18 p19
    let p21 := fun hu => cl407 hu p20 p18
    let p22 := of_not_ne (fun hu => cl509 p8 p2 p21 hu p18)
    let p23 := fun hu => cl316 p22 hu
    let p24 := of_not_ne (fun hu => cl74 p23 a1 hu)
    let p25 := fun hu => cl329 hu a3
    let p26 := fun hu => cl531 hu
    let p27 := of_not_ne (fun hu => cl78 hu p25 p26)
    let p28 := fun hu => cl331 p27 hu
    let p29 := fun hu => cl501 hu p21 p23 p18 p2
    let p30 := of_not_ne (fun hu => cl146 p28 p29 hu)
    cl324 p24 p30
  have cl572 : col 1 = 1 → col 13 ≠ 2 → col 16 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl167 a0 hu
    let p1 := of_not_ne (fun hu => cl54 hu p0 a1)
    let p2 := fun hu => cl280 p1 hu
    let p3 := fun hu => cl390 hu
    let p4 := of_not_ne (fun hu => cl58 p2 p3 hu)
    let p5 := fun hu => cl570 hu
    let p6 := fun hu => cl387 hu
    let p7 := fun hu => cl176 a0 hu
    let p8 := of_not_ne (fun hu => cl134 p6 p7 hu)
    let p9 := fun hu => cl372 hu p8
    let p10 := fun hu => cl286 p1 hu
    let p11 := fun hu => cl489 a2 hu p5 p9 p10
    let p12 := fun hu => cl173 a0 hu
    let p13 := of_not_ne (fun hu => cl118 p11 p12 hu)
    cl294 p4 p13
  have cl573 : col 18 ≠ 1 → col 31 ≠ 1 → col 35 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl549 a0 hu
    let p1 := fun hu => cl571 hu a0 a1 a2
    let p2 := fun hu => cl311 hu a2
    let p3 := fun hu => cl572 hu p1 p2
    let p4 := of_not_ne (fun hu => cl6 p0 p3 hu)
    let p5 := fun hu => cl224 hu a2
    let p6 := fun hu => cl529 hu
    let p7 := of_not_ne (fun hu => cl26 hu p5 p6)
    let p8 := fun hu => cl220 p7 hu
    let p9 := fun hu => cl526 hu
    let p10 := of_not_ne (fun hu => cl404 p4 p8 p6 p9 a0 hu)
    let p11 := fun hu => cl273 hu p10
    let p12 := fun hu => cl569 p1 hu
    let p13 := fun hu => cl492 hu p11 p12
    let p14 := fun hu => cl72 hu p10
    let p15 := fun hu => cl171 p4 hu
    let p16 := of_not_ne (fun hu => cl74 hu a0 p15)
    let p17 := fun hu => cl298 hu p16
    let p18 := of_not_ne (fun hu => cl506 p13 a2 hu p14 p17 p0 a0 p12)
    cl512 p18 p3 p12 p8
  have cl574 : col 18 = 1 → col 35 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl224 hu a1
    let p1 := fun hu => cl529 hu
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl220 p2 hu
    let p4 := fun hu => cl387 hu
    let p5 := fun hu => cl553 a1 hu
    let p6 := fun hu => cl170 hu a0
    let p7 := of_not_ne (fun hu => cl6 p5 p6 hu)
    let p8 := fun hu => cl177 p7 hu
    let p9 := of_not_ne (fun hu => cl134 p4 hu p8)
    let p10 := fun hu => cl371 hu p9
    let p11 := fun hu => cl317 hu a0
    let p12 := fun hu => cl513 hu p11
    let p13 := fun hu => cl168 p7 hu
    let p14 := fun hu => cl569 p13 hu
    let p15 := fun hu => cl492 hu p12 p14
    let p16 := fun hu => cl299 hu a0
    let p17 := fun hu => cl329 hu a1
    let p18 := fun hu => cl531 hu
    let p19 := of_not_ne (fun hu => cl78 hu p17 p18)
    let p20 := fun hu => cl331 p19 hu
    let p21 := fun hu => cl323 a0 hu
    let p22 := of_not_ne (fun hu => cl146 p20 p21 hu)
    let p23 := fun hu => cl315 hu p22
    let p24 := fun hu => cl515 hu p15 p16 p14 p23
    cl122 p3 p10 p24
  have cl575 : col 35 = 1 → False := fun a0 =>
    let p0 := fun hu => cl553 a0 hu
    let p1 := fun hu => cl574 hu a0
    let p2 := of_not_ne (fun hu => cl573 p1 hu a0)
    let p3 := fun hu => cl526 hu
    let p4 := fun hu => cl529 hu
    let p5 := of_not_ne (fun hu => cl402 p2 hu p3 p4)
    let p6 := fun hu => cl168 hu p5
    let p7 := of_not_ne (fun hu => cl6 p0 hu p6)
    let p8 := fun hu => cl387 hu
    let p9 := fun hu => cl224 hu a0
    let p10 := of_not_ne (fun hu => cl26 hu p9 p4)
    let p11 := fun hu => cl220 p10 hu
    let p12 := fun hu => cl368 hu p2
    let p13 := of_not_ne (fun hu => cl122 p11 p12 hu)
    let p14 := fun hu => cl372 p13 hu
    let p15 := of_not_ne (fun hu => cl134 p8 hu p14)
    cl176 p7 p15
  have cl576 : col 35 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl575 hu
    let p1 := fun hu => cl570 hu
    cl142 a0 p0 p1
  have cl578 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl223 a0 hu
    cl576 p0
  have cl579 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl310 a0 hu
    cl576 p0
  have cl580 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl328 a0 hu
    cl576 p0
  have cl581 : col 6 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl578 hu
    let p1 := fun hu => cl529 hu
    cl26 p0 a0 p1
  have cl582 : col 19 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl580 hu
    let p1 := fun hu => cl531 hu
    cl78 p0 a0 p1
  have cl583 : col 24 = 1 → False := fun a0 =>
    let p0 := fun hu => cl218 hu a0
    cl581 p0
  have cl585 : col 24 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl534 hu
    let p1 := fun hu => cl583 hu
    cl98 p0 p1 a0
  have cl587 : col 36 = 1 → False := fun a0 =>
    let p0 := fun hu => cl332 hu a0
    cl582 p0
  have cl588 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl128 hu a0
    let p1 := fun hu => cl348 hu a0
    let p2 := fun hu => cl483 hu p0 p1
    cl581 p2
  have cl589 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl342 a0 hu
    cl585 p0
  have cl591 : col 23 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl392 hu
    let p1 := fun hu => cl589 hu
    cl94 a0 p0 p1
  have cl593 : col 13 = 0 → False := fun a0 =>
    let p0 := fun hu => cl283 a0 hu
    cl591 p0
  have cl595 : col 36 = 2 → col 13 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl168 hu a1
    let p2 := of_not_ne (fun hu => cl6 p0 hu p1)
    let p3 := fun hu => cl170 p2 hu
    let p4 := fun hu => cl324 hu a0
    let p5 := of_not_ne (fun hu => cl74 hu p3 p4)
    let p6 := fun hu => cl298 hu p5
    let p7 := fun hu => cl579 hu
    let p8 := fun hu => cl315 hu a0
    let p9 := of_not_ne (fun hu => cl66 p7 hu p8)
    let p10 := fun hu => cl296 hu p9
    let p11 := fun hu => cl390 hu
    let p12 := fun hu => cl282 a1 hu
    let p13 := of_not_ne (fun hu => cl58 hu p11 p12)
    let p14 := fun hu => cl292 p13 hu
    let p15 := fun hu => cl173 p2 hu
    let p16 := of_not_ne (fun hu => cl118 p14 p15 hu)
    let p17 := fun hu => cl306 hu p16
    cl62 p6 p10 p17
  have cl596 : col 17 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl70 hu a0 a1)
    let p1 := fun hu => cl271 hu p0
    let p2 := fun hu => cl513 hu a0
    let p3 := of_not_ne (fun hu => cl50 p1 hu p2)
    let p4 := fun hu => cl275 p3 hu
    let p5 := fun hu => cl208 hu p0
    let p6 := fun hu => cl556 hu p5
    let p7 := of_not_ne (fun hu => cl576 hu)
    cl551 p4 p6 p7 p2
  have cl597 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl587 hu
    let p1 := fun hu => cl595 hu a0
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl376 p2 hu
    let p4 := fun hu => cl476 hu
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    let p6 := fun hu => cl320 hu p5
    let p7 := fun hu => cl322 hu p2
    let p8 := fun hu => cl555 hu
    let p9 := fun hu => cl168 hu a0
    let p10 := of_not_ne (fun hu => cl6 p8 hu p9)
    let p11 := fun hu => cl170 p10 hu
    let p12 := of_not_ne (fun hu => cl74 p7 p11 hu)
    let p13 := fun hu => cl318 hu p12
    cl596 p6 p13
  have cl598 : col 31 = 1 → False := fun a0 =>
    let p0 := fun hu => cl593 hu
    let p1 := fun hu => cl287 hu a0
    let p2 := fun hu => cl597 hu
    cl54 p0 p1 p2
  have cl599 : col 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl569 hu a0)
    cl597 p0
  have cl600 : col 13 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl593 hu
    let p1 := fun hu => cl597 hu
    cl54 p0 a0 p1
  have cl601 : col 31 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl598 hu
    let p1 := fun hu => cl588 hu
    cl126 a0 p0 p1
  have cl602 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl167 a0 hu
    cl600 p0
  have cl603 : col 5 = 0 → False := fun a0 =>
    let p0 := fun hu => cl214 a0 hu
    cl601 p0
  have cl605 : col 1 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl602 hu
    cl6 p0 p1 a0
  have cl606 : col 26 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl556 a0 hu)
    cl603 p0
  have cl609 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl165 hu a0
    cl605 p0
  have cl613 : col 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl599 hu
    let p1 := fun hu => cl606 hu
    let p2 := of_not_ne (fun hu => cl576 hu)
    cl551 p0 p1 p2 a0
  have cl618 : col 5 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl603 hu
    let p1 := fun hu => cl609 hu
    cl22 p0 a0 p1
  have cl625 : col 17 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl513 hu a0
    cl613 p0
  have cl628 : False := 
    let p0 := of_not_ne (fun hu => cl618 hu)
    let p1 := of_not_ne (fun hu => cl625 hu)
    cl209 p0 p1
  exact cl628
