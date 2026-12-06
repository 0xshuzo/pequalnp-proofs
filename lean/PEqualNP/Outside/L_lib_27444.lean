import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27444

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

end PEqualNP.Outside.L_lib_27444

open PEqualNP.Outside.L_lib_27444 in
theorem PEqualNP.Outside.L_lib_27444 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 22), (0, 24), (0, 27), (0, 28), (1, 24), (1, 28), (1, 33), (1, 34), (2, 5), (2, 9), (2, 16), (2, 26), (3, 6), (3, 15), (3, 21), (3, 36), (4, 19), (4, 20), (4, 29), (4, 35), (5, 10), (5, 14), (5, 18), (6, 10), (6, 13), (6, 18), (7, 10), (7, 14), (7, 19), (7, 30), (8, 9), (8, 17), (8, 26), (9, 14), (9, 32), (10, 21), (11, 12), (11, 13), (11, 18), (11, 27), (12, 29), (12, 31), (12, 35), (13, 31), (13, 36), (14, 23), (15, 17), (15, 25), (16, 18), (16, 24), (16, 27), (17, 20), (17, 29), (17, 31), (17, 32), (17, 33), (17, 34), (17, 36), (19, 22), (19, 23), (20, 23), (21, 25), (21, 30), (22, 30), (22, 35), (23, 32), (24, 26), (25, 28), (25, 33), (26, 34), (27, 35), (28, 30)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 8) (col0 17) (col0 n)
  have h : ∀ e ∈ [(0, 22), (0, 24), (0, 27), (0, 28), (1, 24), (1, 28), (1, 33), (1, 34), (2, 5), (2, 9), (2, 16), (2, 26), (3, 6), (3, 15), (3, 21), (3, 36), (4, 19), (4, 20), (4, 29), (4, 35), (5, 10), (5, 14), (5, 18), (6, 10), (6, 13), (6, 18), (7, 10), (7, 14), (7, 19), (7, 30), (8, 9), (8, 17), (8, 26), (9, 14), (9, 32), (10, 21), (11, 12), (11, 13), (11, 18), (11, 27), (12, 29), (12, 31), (12, 35), (13, 31), (13, 36), (14, 23), (15, 17), (15, 25), (16, 18), (16, 24), (16, 27), (17, 20), (17, 29), (17, 31), (17, 32), (17, 33), (17, 34), (17, 36), (19, 22), (19, 23), (20, 23), (21, 25), (21, 30), (22, 30), (22, 35), (23, 32), (24, 26), (25, 28), (25, 33), (26, 34), (27, 35), (28, 30)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 8) (col0 17) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 8 = 0 := perm_left (col0 8) (col0 17)
  have cv0 : col 17 = 1 := perm_right (col0 8) (col0 17) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e71 := (peel h).1
  have cl0 : col 8 ≠ 0 → False := fun h => h cu0
  have cl1 : col 17 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl3 : col 0 = 0 → col 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl4 : col 0 = 0 → col 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl13 : col 2 = 1 → col 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl24 : col 5 = 0 → col 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl27 : col 6 = 0 → col 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl32 : col 7 = 0 → col 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl33 : col 7 = 1 → col 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl44 : col 10 = 0 → col 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl47 : col 11 = 0 → col 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl59 : col 14 = 0 → col 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl61 : col 14 = 1 → col 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl68 : col 16 = 0 → col 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl77 : col 18 = 1 → col 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl87 : col 21 = 0 → col 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl89 : col 21 = 1 → col 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl93 : col 22 = 1 → col 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl111 : col 27 = 0 → col 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl113 : col 27 = 1 → col 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl116 : col 28 = 0 → col 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl144 : col 35 = 0 → col 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl145 : col 35 = 1 → col 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 0 = 0 → col 22 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl151 : col 0 = 1 → col 22 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl152 : col 0 = 2 → col 22 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl153 : col 0 = 0 → col 24 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl154 : col 0 = 1 → col 24 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl155 : col 0 = 2 → col 24 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl156 : col 0 = 0 → col 27 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl157 : col 0 = 1 → col 27 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl158 : col 0 = 2 → col 27 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl159 : col 0 = 0 → col 28 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl160 : col 0 = 1 → col 28 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl161 : col 0 = 2 → col 28 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl162 : col 1 = 0 → col 24 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl163 : col 1 = 1 → col 24 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl164 : col 1 = 2 → col 24 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl165 : col 1 = 0 → col 28 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl166 : col 1 = 1 → col 28 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl167 : col 1 = 2 → col 28 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl168 : col 1 = 0 → col 33 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl170 : col 1 = 2 → col 33 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl171 : col 1 = 0 → col 34 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl173 : col 1 = 2 → col 34 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl174 : col 2 = 0 → col 5 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl175 : col 2 = 1 → col 5 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl176 : col 2 = 2 → col 5 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl178 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl179 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl180 : col 2 = 0 → col 16 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl181 : col 2 = 1 → col 16 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl182 : col 2 = 2 → col 16 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl184 : col 2 = 1 → col 26 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl185 : col 2 = 2 → col 26 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl186 : col 3 = 0 → col 6 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl187 : col 3 = 1 → col 6 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl188 : col 3 = 2 → col 6 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl189 : col 3 = 0 → col 15 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl191 : col 3 = 2 → col 15 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl192 : col 3 = 0 → col 21 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl193 : col 3 = 1 → col 21 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl194 : col 3 = 2 → col 21 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl195 : col 3 = 0 → col 36 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl197 : col 3 = 2 → col 36 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl198 : col 4 = 0 → col 19 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl199 : col 4 = 1 → col 19 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl200 : col 4 = 2 → col 19 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl201 : col 4 = 0 → col 20 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl203 : col 4 = 2 → col 20 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl204 : col 4 = 0 → col 29 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl206 : col 4 = 2 → col 29 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl207 : col 4 = 0 → col 35 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl208 : col 4 = 1 → col 35 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl209 : col 4 = 2 → col 35 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl210 : col 5 = 0 → col 10 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl211 : col 5 = 1 → col 10 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl212 : col 5 = 2 → col 10 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl213 : col 5 = 0 → col 14 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl214 : col 5 = 1 → col 14 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl215 : col 5 = 2 → col 14 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl216 : col 5 = 0 → col 18 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl217 : col 5 = 1 → col 18 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl218 : col 5 = 2 → col 18 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl219 : col 6 = 0 → col 10 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl220 : col 6 = 1 → col 10 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl221 : col 6 = 2 → col 10 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl222 : col 6 = 0 → col 13 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl223 : col 6 = 1 → col 13 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl224 : col 6 = 2 → col 13 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl225 : col 6 = 0 → col 18 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl226 : col 6 = 1 → col 18 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl227 : col 6 = 2 → col 18 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl228 : col 7 = 0 → col 10 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl229 : col 7 = 1 → col 10 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl230 : col 7 = 2 → col 10 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl231 : col 7 = 0 → col 14 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl232 : col 7 = 1 → col 14 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl233 : col 7 = 2 → col 14 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl234 : col 7 = 0 → col 19 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl235 : col 7 = 1 → col 19 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl236 : col 7 = 2 → col 19 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl237 : col 7 = 0 → col 30 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl238 : col 7 = 1 → col 30 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl239 : col 7 = 2 → col 30 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl240 : col 8 = 0 → col 9 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl246 : col 8 = 0 → col 26 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl250 : col 9 = 1 → col 14 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl251 : col 9 = 2 → col 14 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl254 : col 9 = 2 → col 32 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl255 : col 10 = 0 → col 21 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl256 : col 10 = 1 → col 21 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl257 : col 10 = 2 → col 21 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl258 : col 11 = 0 → col 12 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl259 : col 11 = 1 → col 12 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl260 : col 11 = 2 → col 12 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl261 : col 11 = 0 → col 13 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl262 : col 11 = 1 → col 13 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl263 : col 11 = 2 → col 13 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl264 : col 11 = 0 → col 18 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl265 : col 11 = 1 → col 18 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl266 : col 11 = 2 → col 18 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl267 : col 11 = 0 → col 27 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl268 : col 11 = 1 → col 27 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl269 : col 11 = 2 → col 27 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl270 : col 12 = 0 → col 29 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl272 : col 12 = 2 → col 29 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl273 : col 12 = 0 → col 31 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl275 : col 12 = 2 → col 31 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl276 : col 12 = 0 → col 35 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl277 : col 12 = 1 → col 35 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl278 : col 12 = 2 → col 35 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl279 : col 13 = 0 → col 31 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl281 : col 13 = 2 → col 31 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl282 : col 13 = 0 → col 36 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl284 : col 13 = 2 → col 36 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl285 : col 14 = 0 → col 23 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl286 : col 14 = 1 → col 23 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl287 : col 14 = 2 → col 23 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl289 : col 15 = 1 → col 17 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl291 : col 15 = 0 → col 25 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl293 : col 15 = 2 → col 25 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl294 : col 16 = 0 → col 18 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl295 : col 16 = 1 → col 18 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl296 : col 16 = 2 → col 18 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl297 : col 16 = 0 → col 24 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl298 : col 16 = 1 → col 24 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl299 : col 16 = 2 → col 24 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl300 : col 16 = 0 → col 27 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl301 : col 16 = 1 → col 27 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl302 : col 16 = 2 → col 27 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl304 : col 17 = 1 → col 20 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl307 : col 17 = 1 → col 29 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl310 : col 17 = 1 → col 31 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl313 : col 17 = 1 → col 32 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl316 : col 17 = 1 → col 33 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl319 : col 17 = 1 → col 34 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl322 : col 17 = 1 → col 36 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl324 : col 19 = 0 → col 22 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl325 : col 19 = 1 → col 22 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl326 : col 19 = 2 → col 22 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl328 : col 19 = 1 → col 23 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl329 : col 19 = 2 → col 23 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl330 : col 20 = 0 → col 23 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl332 : col 20 = 2 → col 23 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl333 : col 21 = 0 → col 25 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl334 : col 21 = 1 → col 25 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl335 : col 21 = 2 → col 25 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl336 : col 21 = 0 → col 30 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl337 : col 21 = 1 → col 30 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl338 : col 21 = 2 → col 30 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl339 : col 22 = 0 → col 30 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl340 : col 22 = 1 → col 30 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl341 : col 22 = 2 → col 30 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl342 : col 22 = 0 → col 35 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl343 : col 22 = 1 → col 35 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl344 : col 22 = 2 → col 35 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl345 : col 23 = 0 → col 32 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl347 : col 23 = 2 → col 32 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl349 : col 24 = 1 → col 26 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl350 : col 24 = 2 → col 26 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl351 : col 25 = 0 → col 28 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl352 : col 25 = 1 → col 28 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl353 : col 25 = 2 → col 28 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl354 : col 25 = 0 → col 33 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl356 : col 25 = 2 → col 33 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl359 : col 26 = 2 → col 34 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl360 : col 27 = 0 → col 35 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl361 : col 27 = 1 → col 35 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl362 : col 27 = 2 → col 35 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl363 : col 28 = 0 → col 30 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl364 : col 28 = 1 → col 30 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl365 : col 28 = 2 → col 30 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl370 : col 9 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl240 p0 a0
  have cl371 : col 26 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl246 p0 a0
  have cl372 : col 15 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl289 a0 p0
  have cl373 : col 20 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl304 p0 a0
  have cl374 : col 29 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl307 p0 a0
  have cl375 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl310 p0 a0
  have cl376 : col 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl313 p0 a0
  have cl377 : col 33 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl316 p0 a0
  have cl378 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl319 p0 a0
  have cl379 : col 36 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl322 p0 a0
  have cl380 : col 18 = 2 → col 11 ≠ 1 → col 6 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl266 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a1 p0)
    let p2 := fun hu => cl261 p1 hu
    let p3 := fun hu => cl227 hu a0
    let p4 := of_not_ne (fun hu => cl26 a2 hu p3)
    let p5 := fun hu => cl223 p4 hu
    cl54 p2 p5 a3
  have cl381 : col 28 = 1 → col 21 ≠ 2 → col 25 ≠ 2 → col 34 = 2 → col 27 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl160 hu a0
    let p1 := fun hu => cl166 hu a0
    let p2 := fun hu => cl173 hu a3
    let p3 := of_not_ne (fun hu => cl6 hu p1 p2)
    let p4 := fun hu => cl162 p3 hu
    let p5 := fun hu => cl371 hu
    let p6 := fun hu => cl359 hu a3
    let p7 := of_not_ne (fun hu => cl106 p5 hu p6)
    let p8 := fun hu => cl349 hu p7
    let p9 := of_not_ne (fun hu => cl98 p4 p8 hu)
    let p10 := fun hu => cl155 hu p9
    let p11 := of_not_ne (fun hu => cl2 hu p0 p10)
    let p12 := fun hu => cl156 p11 hu
    let p13 := of_not_ne (fun hu => cl110 p12 hu a4)
    let p14 := fun hu => cl301 hu p13
    let p15 := fun hu => cl299 hu p9
    let p16 := of_not_ne (fun hu => cl66 hu p14 p15)
    let p17 := fun hu => cl294 p16 hu
    let p18 := fun hu => cl268 hu p13
    let p19 := fun hu => cl352 hu a0
    let p20 := of_not_ne (fun hu => cl102 hu p19 a2)
    let p21 := fun hu => cl333 hu p20
    let p22 := of_not_ne (fun hu => cl86 p21 hu a1)
    let p23 := fun hu => cl193 hu p22
    let p24 := fun hu => cl197 hu a5
    let p25 := of_not_ne (fun hu => cl14 hu p23 p24)
    let p26 := fun hu => cl186 p25 hu
    let p27 := fun hu => cl284 hu a5
    let p28 := fun hu => cl380 hu p18 p26 p27
    let p29 := of_not_ne (fun hu => cl74 p17 hu p28)
    let p30 := fun hu => cl217 hu p29
    let p31 := fun hu => cl180 hu p16
    let p32 := fun hu => cl184 hu p7
    let p33 := of_not_ne (fun hu => cl10 p31 p32 hu)
    let p34 := fun hu => cl176 p33 hu
    let p35 := of_not_ne (fun hu => cl22 hu p30 p34)
    let p36 := fun hu => cl210 p35 hu
    let p37 := fun hu => cl256 hu p22
    let p38 := fun hu => cl226 hu p29
    let p39 := of_not_ne (fun hu => cl26 p26 p38 hu)
    let p40 := fun hu => cl221 p39 hu
    cl42 p36 p37 p40
  have cl382 : col 10 = 1 → col 5 ≠ 0 → col 7 ≠ 2 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl229 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu p0 a2)
    let p2 := fun hu => cl231 p1 hu
    let p3 := fun hu => cl211 hu a0
    let p4 := of_not_ne (fun hu => cl22 a1 p3 hu)
    let p5 := fun hu => cl215 p4 hu
    cl58 p2 a3 p5
  have cl383 : col 16 = 2 → col 6 ≠ 1 → col 10 ≠ 0 → col 7 ≠ 2 → col 14 ≠ 1 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl182 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a5 p0)
    let p2 := fun hu => cl174 p1 hu
    let p3 := fun hu => cl382 hu p2 a3 a4
    let p4 := of_not_ne (fun hu => cl42 a2 p3 hu)
    let p5 := fun hu => cl221 hu p4
    let p6 := of_not_ne (fun hu => cl26 hu a1 p5)
    let p7 := fun hu => cl225 p6 hu
    let p8 := fun hu => cl212 hu p4
    let p9 := of_not_ne (fun hu => cl22 p2 hu p8)
    let p10 := fun hu => cl217 p9 hu
    let p11 := fun hu => cl296 a0 hu
    cl74 p7 p10 p11
  have cl384 : col 27 = 1 → col 16 ≠ 2 → col 0 ≠ 0 → col 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl301 hu a0
    let p1 := of_not_ne (fun hu => cl66 hu p0 a1)
    let p2 := fun hu => cl297 p1 hu
    let p3 := fun hu => cl157 hu a0
    let p4 := of_not_ne (fun hu => cl2 a2 p3 hu)
    let p5 := fun hu => cl155 p4 hu
    cl98 p2 a3 p5
  have cl385 : col 6 = 0 → col 18 ≠ 1 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl222 a0 hu
    let p1 := of_not_ne (fun hu => cl54 p0 hu a3)
    let p2 := fun hu => cl262 hu p1
    let p3 := fun hu => cl225 a0 hu
    let p4 := of_not_ne (fun hu => cl74 p3 a1 hu)
    let p5 := fun hu => cl266 hu p4
    cl46 a2 p2 p5
  have cl386 : col 30 = 2 → col 14 ≠ 1 → col 25 ≠ 2 → col 34 = 2 → col 27 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl338 hu a0
    let p1 := fun hu => cl381 hu p0 a2 a3 a4 a5
    let p2 := fun hu => cl365 hu a0
    let p3 := of_not_ne (fun hu => cl114 hu p1 p2)
    let p4 := fun hu => cl351 hu p3
    let p5 := of_not_ne (fun hu => cl102 p4 hu a2)
    let p6 := fun hu => cl334 hu p5
    let p7 := of_not_ne (fun hu => cl86 hu p6 p0)
    let p8 := fun hu => cl255 hu p7
    let p9 := fun hu => cl192 hu p7
    let p10 := fun hu => cl197 hu a5
    let p11 := of_not_ne (fun hu => cl14 p9 hu p10)
    let p12 := fun hu => cl187 p11 hu
    let p13 := fun hu => cl239 hu a0
    let p14 := fun hu => cl371 hu
    let p15 := fun hu => cl359 hu a3
    let p16 := of_not_ne (fun hu => cl106 p14 hu p15)
    let p17 := fun hu => cl184 hu p16
    let p18 := fun hu => cl383 hu p12 p8 p13 a1 p17
    let p19 := fun hu => cl159 hu p3
    let p20 := fun hu => cl349 hu p16
    let p21 := fun hu => cl384 hu p18 p19 p20
    let p22 := of_not_ne (fun hu => cl110 hu p21 a4)
    let p23 := fun hu => cl300 hu p22
    let p24 := of_not_ne (fun hu => cl66 p23 hu p18)
    let p25 := fun hu => cl295 p24 hu
    let p26 := fun hu => cl267 hu p22
    let p27 := fun hu => cl284 hu a5
    let p28 := fun hu => cl385 hu p25 p26 p27
    let p29 := of_not_ne (fun hu => cl26 p28 p12 hu)
    let p30 := fun hu => cl221 p29 hu
    let p31 := of_not_ne (fun hu => cl42 p8 hu p30)
    let p32 := fun hu => cl227 p29 hu
    let p33 := of_not_ne (fun hu => cl74 hu p25 p32)
    let p34 := fun hu => cl216 hu p33
    cl382 p31 p34 p13 a1
  have cl387 : col 22 = 1 → col 0 ≠ 0 → col 30 ≠ 2 → col 34 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl371 hu
    let p1 := fun hu => cl359 hu a3
    let p2 := of_not_ne (fun hu => cl106 p0 hu p1)
    let p3 := fun hu => cl349 hu p2
    let p4 := fun hu => cl151 hu a0
    let p5 := of_not_ne (fun hu => cl2 a1 p4 hu)
    let p6 := fun hu => cl155 p5 hu
    let p7 := of_not_ne (fun hu => cl98 hu p3 p6)
    let p8 := fun hu => cl162 hu p7
    let p9 := fun hu => cl340 a0 hu
    let p10 := of_not_ne (fun hu => cl122 hu p9 a2)
    let p11 := fun hu => cl363 hu p10
    let p12 := fun hu => cl161 p5 hu
    let p13 := of_not_ne (fun hu => cl114 p11 hu p12)
    let p14 := fun hu => cl166 hu p13
    let p15 := fun hu => cl173 hu a3
    cl6 p8 p14 p15
  have cl388 : col 7 = 2 → col 19 ≠ 0 → col 32 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl370 hu
    let p1 := fun hu => cl254 hu a2
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl250 p2 hu
    let p4 := fun hu => cl233 a0 hu
    let p5 := of_not_ne (fun hu => cl58 hu p3 p4)
    let p6 := fun hu => cl236 a0 hu
    let p7 := of_not_ne (fun hu => cl78 a1 hu p6)
    let p8 := fun hu => cl328 p7 hu
    let p9 := fun hu => cl347 hu a2
    let p10 := of_not_ne (fun hu => cl94 hu p8 p9)
    cl285 p5 p10
  have cl389 : col 16 = 1 → col 6 ≠ 1 → col 30 ≠ 2 → col 32 = 2 → col 34 = 2 → col 35 = 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl301 a0 hu
    let p1 := fun hu => cl362 hu a5
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl156 hu p2
    let p4 := fun hu => cl387 hu p3 a2 a4
    let p5 := fun hu => cl344 hu a5
    let p6 := of_not_ne (fun hu => cl90 hu p4 p5)
    let p7 := fun hu => cl339 p6 hu
    let p8 := of_not_ne (fun hu => cl122 p7 hu a2)
    let p9 := fun hu => cl238 hu p8
    let p10 := fun hu => cl324 hu p6
    let p11 := fun hu => cl388 hu p10 a3
    let p12 := of_not_ne (fun hu => cl30 hu p9 p11)
    let p13 := fun hu => cl295 a0 hu
    let p14 := fun hu => cl267 hu p2
    let p15 := fun hu => cl385 hu p13 p14 a6
    let p16 := of_not_ne (fun hu => cl26 p15 a1 hu)
    let p17 := fun hu => cl227 p16 hu
    let p18 := of_not_ne (fun hu => cl74 hu p13 p17)
    let p19 := fun hu => cl216 hu p18
    let p20 := fun hu => cl370 hu
    let p21 := fun hu => cl254 hu a3
    let p22 := of_not_ne (fun hu => cl38 p20 hu p21)
    let p23 := fun hu => cl250 p22 hu
    let p24 := fun hu => cl382 hu p19 p11 p23
    let p25 := fun hu => cl221 p16 hu
    let p26 := of_not_ne (fun hu => cl42 hu p24 p25)
    cl228 p12 p26
  have cl390 : col 22 = 0 → col 16 ≠ 1 → col 6 ≠ 1 → col 30 ≠ 2 → col 32 = 2 → col 26 = 1 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl339 a0 hu
    let p1 := of_not_ne (fun hu => cl122 p0 hu a3)
    let p2 := fun hu => cl238 hu p1
    let p3 := fun hu => cl324 hu a0
    let p4 := fun hu => cl388 hu p3 a4
    let p5 := of_not_ne (fun hu => cl30 hu p2 p4)
    let p6 := fun hu => cl228 p5 hu
    let p7 := fun hu => cl370 hu
    let p8 := fun hu => cl254 hu a4
    let p9 := of_not_ne (fun hu => cl38 p7 hu p8)
    let p10 := fun hu => cl250 p9 hu
    let p11 := fun hu => cl184 hu a5
    let p12 := fun hu => cl383 hu a2 p6 p4 p10 p11
    let p13 := of_not_ne (fun hu => cl66 hu a1 p12)
    let p14 := fun hu => cl150 hu a0
    let p15 := fun hu => cl349 hu a5
    let p16 := fun hu => cl384 hu p12 p14 p15
    let p17 := of_not_ne (fun hu => cl110 hu p16 a6)
    cl300 p13 p17
  have cl391 : col 10 = 2 → col 21 ≠ 0 → col 6 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl221 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a2 p0)
    let p2 := fun hu => cl186 hu p1
    let p3 := fun hu => cl257 a0 hu
    let p4 := of_not_ne (fun hu => cl86 a1 hu p3)
    let p5 := fun hu => cl193 hu p4
    cl14 p2 p5 a3
  have cl392 : col 10 = 0 → col 5 ≠ 2 → col 18 ≠ 0 → col 11 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl210 hu a0
    let p1 := of_not_ne (fun hu => cl22 p0 hu a1)
    let p2 := fun hu => cl219 hu a0
    let p3 := fun hu => cl380 hu a3 p2 a4
    let p4 := of_not_ne (fun hu => cl74 a2 hu p3)
    cl217 p1 p4
  have cl393 : col 6 ≠ 1 → col 30 ≠ 2 → col 32 = 2 → col 34 = 2 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl284 hu a5
    let p1 := fun hu => cl389 hu a0 a1 a2 a3 a4 p0
    let p2 := fun hu => cl371 hu
    let p3 := fun hu => cl359 hu a3
    let p4 := of_not_ne (fun hu => cl106 p2 hu p3)
    let p5 := fun hu => cl362 hu a4
    let p6 := fun hu => cl390 hu p1 a0 a1 a2 p4 p5
    let p7 := fun hu => cl344 hu a4
    let p8 := of_not_ne (fun hu => cl90 p6 hu p7)
    let p9 := of_not_ne (fun hu => cl387 p8 hu a1 a3)
    let p10 := fun hu => cl153 p9 hu
    let p11 := fun hu => cl349 hu p4
    let p12 := of_not_ne (fun hu => cl98 p10 p11 hu)
    let p13 := fun hu => cl299 hu p12
    let p14 := of_not_ne (fun hu => cl66 hu p1 p13)
    let p15 := fun hu => cl180 hu p14
    let p16 := fun hu => cl370 hu
    let p17 := fun hu => cl254 hu a2
    let p18 := of_not_ne (fun hu => cl38 p16 hu p17)
    let p19 := fun hu => cl178 hu p18
    let p20 := of_not_ne (fun hu => cl10 p15 p19 hu)
    let p21 := fun hu => cl176 p20 hu
    let p22 := fun hu => cl294 p14 hu
    let p23 := fun hu => cl156 p9 hu
    let p24 := of_not_ne (fun hu => cl110 p23 hu p5)
    let p25 := fun hu => cl268 hu p24
    let p26 := fun hu => cl392 hu p21 p22 p25 p0
    let p27 := fun hu => cl340 p8 hu
    let p28 := of_not_ne (fun hu => cl122 hu p27 a1)
    let p29 := fun hu => cl336 hu p28
    let p30 := fun hu => cl197 hu a5
    let p31 := fun hu => cl391 hu p29 a0 p30
    let p32 := of_not_ne (fun hu => cl42 p26 hu p31)
    let p33 := fun hu => cl211 hu p32
    let p34 := of_not_ne (fun hu => cl22 hu p33 p21)
    let p35 := fun hu => cl213 p34 hu
    let p36 := fun hu => cl250 p18 hu
    let p37 := fun hu => cl237 hu p28
    let p38 := fun hu => cl229 hu p32
    let p39 := of_not_ne (fun hu => cl30 p37 p38 hu)
    let p40 := fun hu => cl233 p39 hu
    cl58 p35 p36 p40
  have cl394 : col 0 = 0 → col 6 = 1 → col 24 ≠ 1 → col 27 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl156 a0 hu
    let p1 := of_not_ne (fun hu => cl110 p0 hu a3)
    let p2 := fun hu => cl301 hu p1
    let p3 := fun hu => cl153 a0 hu
    let p4 := of_not_ne (fun hu => cl98 p3 a2 hu)
    let p5 := fun hu => cl299 hu p4
    let p6 := of_not_ne (fun hu => cl66 hu p2 p5)
    let p7 := fun hu => cl226 a1 hu
    let p8 := fun hu => cl268 hu p1
    let p9 := fun hu => cl27 hu a1
    let p10 := fun hu => cl380 hu p8 p9 a4
    let p11 := of_not_ne (fun hu => cl74 hu p7 p10)
    cl294 p6 p11
  have cl395 : col 32 = 2 → col 25 ≠ 2 → col 34 = 2 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl370 hu
    let p1 := fun hu => cl254 hu a0
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl250 p2 hu
    let p4 := fun hu => cl362 hu a3
    let p5 := fun hu => cl386 hu p3 a1 a2 p4 a4
    let p6 := of_not_ne (fun hu => cl393 hu p5 a0 a2 a3 a4)
    let p7 := fun hu => cl371 hu
    let p8 := fun hu => cl359 hu a2
    let p9 := of_not_ne (fun hu => cl106 p7 hu p8)
    let p10 := fun hu => cl349 hu p9
    let p11 := fun hu => cl284 hu a4
    let p12 := fun hu => cl394 hu p6 p10 p4 p11
    let p13 := fun hu => cl387 hu p12 p5 a2
    let p14 := fun hu => cl344 hu a3
    let p15 := of_not_ne (fun hu => cl90 hu p13 p14)
    let p16 := fun hu => cl339 p15 hu
    let p17 := of_not_ne (fun hu => cl122 p16 hu p5)
    let p18 := fun hu => cl238 hu p17
    let p19 := fun hu => cl324 hu p15
    let p20 := fun hu => cl388 hu p19 a0
    let p21 := of_not_ne (fun hu => cl30 hu p18 p20)
    let p22 := fun hu => cl228 p21 hu
    let p23 := fun hu => cl220 p6 hu
    let p24 := fun hu => cl187 hu p6
    let p25 := fun hu => cl197 hu a4
    let p26 := of_not_ne (fun hu => cl14 hu p24 p25)
    let p27 := fun hu => cl192 p26 hu
    let p28 := fun hu => cl337 hu p17
    let p29 := of_not_ne (fun hu => cl86 p27 p28 hu)
    let p30 := fun hu => cl257 hu p29
    cl42 p22 p23 p30
  have cl396 : col 19 = 1 → col 23 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl199 hu a0
    let p1 := of_not_ne (fun hu => cl18 hu p0 a2)
    let p2 := fun hu => cl201 p1 hu
    let p3 := fun hu => cl373 hu
    let p4 := fun hu => cl328 a0 hu
    let p5 := of_not_ne (fun hu => cl94 a1 p4 hu)
    let p6 := fun hu => cl332 hu p5
    cl82 p2 p3 p6
  have cl397 : col 19 = 2 → col 6 = 1 → col 25 ≠ 2 → col 34 = 2 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl371 hu
    let p1 := fun hu => cl359 hu a3
    let p2 := of_not_ne (fun hu => cl106 p0 hu p1)
    let p3 := fun hu => cl349 hu p2
    let p4 := fun hu => cl362 hu a4
    let p5 := fun hu => cl284 hu a5
    let p6 := fun hu => cl394 hu a1 p3 p4 p5
    let p7 := fun hu => cl376 hu
    let p8 := fun hu => cl395 hu a2 a3 a4 a5
    let p9 := of_not_ne (fun hu => cl130 hu p7 p8)
    let p10 := fun hu => cl345 hu p9
    let p11 := fun hu => cl329 a0 hu
    let p12 := of_not_ne (fun hu => cl94 p10 hu p11)
    let p13 := fun hu => cl286 hu p12
    let p14 := fun hu => cl386 hu p13 a2 a3 p4 a5
    let p15 := fun hu => cl387 hu p6 p14 a3
    let p16 := fun hu => cl326 a0 hu
    let p17 := of_not_ne (fun hu => cl90 hu p15 p16)
    let p18 := fun hu => cl339 p17 hu
    let p19 := of_not_ne (fun hu => cl122 p18 hu p14)
    let p20 := fun hu => cl238 hu p19
    let p21 := fun hu => cl236 hu a0
    let p22 := of_not_ne (fun hu => cl30 hu p20 p21)
    let p23 := fun hu => cl228 p22 hu
    let p24 := fun hu => cl220 a1 hu
    let p25 := fun hu => cl187 hu a1
    let p26 := fun hu => cl197 hu a5
    let p27 := of_not_ne (fun hu => cl14 hu p25 p26)
    let p28 := fun hu => cl192 p27 hu
    let p29 := fun hu => cl337 hu p19
    let p30 := of_not_ne (fun hu => cl86 p28 p29 hu)
    let p31 := fun hu => cl257 hu p30
    cl42 p23 p24 p31
  have cl398 : col 6 = 1 → col 25 ≠ 2 → col 34 = 2 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl376 hu
    let p1 := fun hu => cl395 hu a1 a2 a3 a4
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl345 hu p2
    let p4 := fun hu => cl209 hu a3
    let p5 := fun hu => cl396 hu p3 p4
    let p6 := fun hu => cl397 hu a0 a1 a2 a3 a4
    let p7 := of_not_ne (fun hu => cl78 hu p5 p6)
    let p8 := fun hu => cl234 hu p7
    let p9 := fun hu => cl324 p7 hu
    let p10 := fun hu => cl344 hu a3
    let p11 := of_not_ne (fun hu => cl90 p9 hu p10)
    let p12 := fun hu => cl371 hu
    let p13 := fun hu => cl359 hu a2
    let p14 := of_not_ne (fun hu => cl106 p12 hu p13)
    let p15 := fun hu => cl349 hu p14
    let p16 := fun hu => cl362 hu a3
    let p17 := fun hu => cl284 hu a4
    let p18 := fun hu => cl394 hu a0 p15 p16 p17
    let p19 := of_not_ne (fun hu => cl387 p11 p18 hu a2)
    let p20 := fun hu => cl239 hu p19
    let p21 := of_not_ne (fun hu => cl30 p8 hu p20)
    let p22 := of_not_ne (fun hu => cl386 p19 hu a1 a2 p16 a4)
    cl232 p21 p22
  have cl399 : col 30 = 2 → col 7 ≠ 0 → col 25 ≠ 2 → col 34 = 2 → col 27 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl239 hu a0
    let p1 := of_not_ne (fun hu => cl30 a1 hu p0)
    let p2 := of_not_ne (fun hu => cl386 a0 hu a2 a3 a4 a5)
    cl232 p1 p2
  have cl400 : col 19 = 0 → col 25 ≠ 2 → col 34 = 2 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl324 a0 hu
    let p1 := fun hu => cl344 hu a3
    let p2 := of_not_ne (fun hu => cl90 p0 hu p1)
    let p3 := fun hu => cl234 hu a0
    let p4 := fun hu => cl362 hu a3
    let p5 := fun hu => cl399 hu p3 a1 a2 p4 a4
    let p6 := of_not_ne (fun hu => cl387 p2 hu p5 a2)
    let p7 := fun hu => cl156 p6 hu
    let p8 := of_not_ne (fun hu => cl110 p7 hu p4)
    let p9 := fun hu => cl301 hu p8
    let p10 := fun hu => cl153 p6 hu
    let p11 := fun hu => cl371 hu
    let p12 := fun hu => cl359 hu a2
    let p13 := of_not_ne (fun hu => cl106 p11 hu p12)
    let p14 := fun hu => cl349 hu p13
    let p15 := of_not_ne (fun hu => cl98 p10 p14 hu)
    let p16 := fun hu => cl299 hu p15
    let p17 := of_not_ne (fun hu => cl66 hu p9 p16)
    let p18 := fun hu => cl180 hu p17
    let p19 := fun hu => cl184 hu p13
    let p20 := of_not_ne (fun hu => cl10 p18 p19 hu)
    let p21 := fun hu => cl176 p20 hu
    let p22 := fun hu => cl294 p17 hu
    let p23 := fun hu => cl268 hu p8
    let p24 := fun hu => cl284 hu a4
    let p25 := fun hu => cl392 hu p21 p22 p23 p24
    let p26 := fun hu => cl340 p2 hu
    let p27 := of_not_ne (fun hu => cl122 hu p26 p5)
    let p28 := fun hu => cl336 hu p27
    let p29 := fun hu => cl398 hu a1 a2 a3 a4
    let p30 := fun hu => cl197 hu a4
    let p31 := fun hu => cl391 hu p28 p29 p30
    let p32 := of_not_ne (fun hu => cl42 p25 hu p31)
    let p33 := fun hu => cl211 hu p32
    let p34 := of_not_ne (fun hu => cl22 hu p33 p21)
    let p35 := fun hu => cl213 p34 hu
    let p36 := fun hu => cl370 hu
    let p37 := fun hu => cl179 p20 hu
    let p38 := of_not_ne (fun hu => cl38 p36 hu p37)
    let p39 := fun hu => cl250 p38 hu
    let p40 := fun hu => cl229 hu p32
    let p41 := of_not_ne (fun hu => cl30 p3 p40 hu)
    let p42 := fun hu => cl233 p41 hu
    cl58 p35 p39 p42
  have cl401 : col 0 = 0 → col 30 ≠ 2 → col 7 ≠ 2 → col 6 ≠ 1 → col 26 = 1 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl156 a0 hu
    let p1 := fun hu => cl362 hu a5
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl301 hu p2
    let p4 := fun hu => cl153 a0 hu
    let p5 := fun hu => cl349 hu a4
    let p6 := of_not_ne (fun hu => cl98 p4 p5 hu)
    let p7 := fun hu => cl299 hu p6
    let p8 := of_not_ne (fun hu => cl66 hu p3 p7)
    let p9 := fun hu => cl180 hu p8
    let p10 := fun hu => cl184 hu a4
    let p11 := of_not_ne (fun hu => cl10 p9 p10 hu)
    let p12 := fun hu => cl176 p11 hu
    let p13 := fun hu => cl294 p8 hu
    let p14 := fun hu => cl268 hu p2
    let p15 := fun hu => cl284 hu a6
    let p16 := fun hu => cl392 hu p12 p13 p14 p15
    let p17 := fun hu => cl150 a0 hu
    let p18 := fun hu => cl344 hu a5
    let p19 := of_not_ne (fun hu => cl90 p17 hu p18)
    let p20 := fun hu => cl340 p19 hu
    let p21 := of_not_ne (fun hu => cl122 hu p20 a1)
    let p22 := fun hu => cl237 hu p21
    let p23 := of_not_ne (fun hu => cl30 p22 hu a2)
    let p24 := fun hu => cl229 p23 hu
    let p25 := fun hu => cl336 hu p21
    let p26 := fun hu => cl197 hu a6
    let p27 := fun hu => cl391 hu p25 a3 p26
    cl42 p16 p24 p27
  have cl402 : col 25 ≠ 2 → col 34 = 2 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl376 hu
    let p1 := fun hu => cl395 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl345 hu p2
    let p4 := fun hu => cl400 hu a0 a1 a2 a3
    let p5 := fun hu => cl209 hu a2
    let p6 := fun hu => cl396 hu p3 p5
    let p7 := of_not_ne (fun hu => cl78 p4 p6 hu)
    let p8 := fun hu => cl329 p7 hu
    let p9 := of_not_ne (fun hu => cl94 p3 hu p8)
    let p10 := fun hu => cl286 hu p9
    let p11 := fun hu => cl362 hu a2
    let p12 := fun hu => cl386 hu p10 a0 a1 p11 a3
    let p13 := fun hu => cl236 hu p7
    let p14 := fun hu => cl398 hu a0 a1 a2 a3
    let p15 := fun hu => cl371 hu
    let p16 := fun hu => cl359 hu a1
    let p17 := of_not_ne (fun hu => cl106 p15 hu p16)
    let p18 := fun hu => cl401 hu p12 p13 p14 p17 a2 a3
    let p19 := fun hu => cl387 hu p18 p12 a1
    let p20 := fun hu => cl344 hu a2
    let p21 := of_not_ne (fun hu => cl90 hu p19 p20)
    let p22 := fun hu => cl339 p21 hu
    let p23 := of_not_ne (fun hu => cl122 p22 hu p12)
    let p24 := fun hu => cl238 hu p23
    let p25 := of_not_ne (fun hu => cl30 hu p24 p13)
    let p26 := fun hu => cl228 p25 hu
    let p27 := fun hu => cl184 hu p17
    let p28 := fun hu => cl383 hu p14 p26 p13 p10 p27
    let p29 := fun hu => cl349 hu p17
    let p30 := fun hu => cl384 hu p28 p18 p29
    let p31 := of_not_ne (fun hu => cl110 hu p30 p11)
    let p32 := fun hu => cl300 hu p31
    let p33 := of_not_ne (fun hu => cl66 p32 hu p28)
    let p34 := fun hu => cl295 p33 hu
    let p35 := fun hu => cl267 hu p31
    let p36 := fun hu => cl284 hu a3
    let p37 := fun hu => cl385 hu p34 p35 p36
    let p38 := of_not_ne (fun hu => cl26 p37 p14 hu)
    let p39 := fun hu => cl221 p38 hu
    let p40 := of_not_ne (fun hu => cl42 p26 hu p39)
    let p41 := fun hu => cl227 p38 hu
    let p42 := of_not_ne (fun hu => cl74 hu p34 p41)
    let p43 := fun hu => cl216 hu p42
    cl382 p40 p43 p13 p10
  have cl403 : col 30 ≠ 2 → col 34 = 2 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl372 hu
    let p1 := of_not_ne (fun hu => cl402 hu a1 a2 a3)
    let p2 := fun hu => cl293 hu p1
    let p3 := of_not_ne (fun hu => cl62 hu p0 p2)
    let p4 := fun hu => cl189 hu p3
    let p5 := fun hu => cl197 hu a3
    let p6 := of_not_ne (fun hu => cl14 p4 hu p5)
    let p7 := fun hu => cl193 p6 hu
    let p8 := fun hu => cl335 hu p1
    let p9 := of_not_ne (fun hu => cl86 hu p7 p8)
    let p10 := fun hu => cl255 hu p9
    let p11 := fun hu => cl187 p6 hu
    let p12 := fun hu => cl377 hu
    let p13 := fun hu => cl356 p1 hu
    let p14 := of_not_ne (fun hu => cl134 hu p12 p13)
    let p15 := fun hu => cl168 hu p14
    let p16 := fun hu => cl173 hu a1
    let p17 := of_not_ne (fun hu => cl6 p15 hu p16)
    let p18 := fun hu => cl166 p17 hu
    let p19 := fun hu => cl353 p1 hu
    let p20 := of_not_ne (fun hu => cl114 hu p18 p19)
    let p21 := fun hu => cl159 hu p20
    let p22 := fun hu => cl387 hu p21 a0 a1
    let p23 := fun hu => cl344 hu a2
    let p24 := of_not_ne (fun hu => cl90 hu p22 p23)
    let p25 := fun hu => cl324 hu p24
    let p26 := fun hu => cl376 hu
    let p27 := fun hu => cl393 p11 a0 hu a1 a2 a3
    let p28 := of_not_ne (fun hu => cl130 hu p26 p27)
    let p29 := fun hu => cl345 hu p28
    let p30 := fun hu => cl209 hu a2
    let p31 := fun hu => cl396 hu p29 p30
    let p32 := of_not_ne (fun hu => cl78 p25 p31 hu)
    let p33 := fun hu => cl236 hu p32
    let p34 := fun hu => cl329 p32 hu
    let p35 := of_not_ne (fun hu => cl94 p29 hu p34)
    let p36 := fun hu => cl286 hu p35
    let p37 := fun hu => cl371 hu
    let p38 := fun hu => cl359 hu a1
    let p39 := of_not_ne (fun hu => cl106 p37 hu p38)
    let p40 := fun hu => cl184 hu p39
    let p41 := fun hu => cl383 hu p11 p10 p33 p36 p40
    let p42 := fun hu => cl349 hu p39
    let p43 := fun hu => cl384 hu p41 p21 p42
    let p44 := fun hu => cl362 hu a2
    let p45 := of_not_ne (fun hu => cl110 hu p43 p44)
    let p46 := fun hu => cl300 hu p45
    let p47 := of_not_ne (fun hu => cl66 p46 hu p41)
    let p48 := fun hu => cl295 p47 hu
    let p49 := fun hu => cl267 hu p45
    let p50 := fun hu => cl284 hu a3
    let p51 := fun hu => cl385 hu p48 p49 p50
    let p52 := of_not_ne (fun hu => cl26 p51 p11 hu)
    let p53 := fun hu => cl221 p52 hu
    let p54 := of_not_ne (fun hu => cl42 p10 hu p53)
    let p55 := fun hu => cl227 p52 hu
    let p56 := of_not_ne (fun hu => cl74 hu p48 p55)
    let p57 := fun hu => cl216 hu p56
    cl382 p54 p57 p33 p36
  have cl404 : col 14 ≠ 1 → col 7 ≠ 2 → col 0 ≠ 0 → col 10 ≠ 0 → col 6 ≠ 1 → col 24 ≠ 1 → col 2 ≠ 1 → col 27 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl383 hu a4 a3 a1 a0 a6
    let p1 := fun hu => cl384 hu p0 a2 a5
    let p2 := of_not_ne (fun hu => cl110 hu p1 a7)
    let p3 := fun hu => cl300 hu p2
    let p4 := of_not_ne (fun hu => cl66 p3 hu p0)
    let p5 := fun hu => cl295 p4 hu
    let p6 := fun hu => cl267 hu p2
    let p7 := fun hu => cl385 hu p5 p6 a8
    let p8 := of_not_ne (fun hu => cl26 p7 a4 hu)
    let p9 := fun hu => cl221 p8 hu
    let p10 := of_not_ne (fun hu => cl42 a3 hu p9)
    let p11 := fun hu => cl227 p8 hu
    let p12 := of_not_ne (fun hu => cl74 hu p5 p11)
    let p13 := fun hu => cl216 hu p12
    cl382 p10 p13 a1 a0
  have cl405 : col 34 = 2 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl403 hu a0 a1 a2)
    let p1 := fun hu => cl239 hu p0
    let p2 := fun hu => cl377 hu
    let p3 := of_not_ne (fun hu => cl402 hu a0 a1 a2)
    let p4 := fun hu => cl356 p3 hu
    let p5 := of_not_ne (fun hu => cl134 hu p2 p4)
    let p6 := fun hu => cl168 hu p5
    let p7 := fun hu => cl173 hu a0
    let p8 := of_not_ne (fun hu => cl6 p6 hu p7)
    let p9 := fun hu => cl166 p8 hu
    let p10 := fun hu => cl353 p3 hu
    let p11 := of_not_ne (fun hu => cl114 hu p9 p10)
    let p12 := fun hu => cl159 hu p11
    let p13 := fun hu => cl372 hu
    let p14 := fun hu => cl293 hu p3
    let p15 := of_not_ne (fun hu => cl62 hu p13 p14)
    let p16 := fun hu => cl189 hu p15
    let p17 := fun hu => cl197 hu a2
    let p18 := of_not_ne (fun hu => cl14 p16 hu p17)
    let p19 := fun hu => cl193 p18 hu
    let p20 := fun hu => cl335 hu p3
    let p21 := of_not_ne (fun hu => cl86 hu p19 p20)
    let p22 := fun hu => cl255 hu p21
    let p23 := fun hu => cl187 p18 hu
    let p24 := fun hu => cl371 hu
    let p25 := fun hu => cl359 hu a0
    let p26 := of_not_ne (fun hu => cl106 p24 hu p25)
    let p27 := fun hu => cl349 hu p26
    let p28 := fun hu => cl184 hu p26
    let p29 := fun hu => cl362 hu a1
    let p30 := fun hu => cl284 hu a2
    let p31 := of_not_ne (fun hu => cl404 hu p1 p12 p22 p23 p27 p28 p29 p30)
    let p32 := fun hu => cl232 hu p31
    let p33 := of_not_ne (fun hu => cl30 hu p32 p1)
    let p34 := fun hu => cl234 p33 hu
    let p35 := fun hu => cl376 hu
    let p36 := fun hu => cl370 hu
    let p37 := fun hu => cl250 hu p31
    let p38 := of_not_ne (fun hu => cl38 p36 p37 hu)
    let p39 := fun hu => cl254 p38 hu
    let p40 := of_not_ne (fun hu => cl130 hu p35 p39)
    let p41 := fun hu => cl345 hu p40
    let p42 := fun hu => cl209 hu a1
    let p43 := fun hu => cl396 hu p41 p42
    let p44 := of_not_ne (fun hu => cl78 p34 p43 hu)
    let p45 := fun hu => cl286 p31 hu
    let p46 := of_not_ne (fun hu => cl94 p41 p45 hu)
    cl329 p44 p46
  have cl406 : col 14 = 1 → col 7 ≠ 2 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu p0 a1)
    let p2 := fun hu => cl234 p1 hu
    let p3 := fun hu => cl376 hu
    let p4 := fun hu => cl370 hu
    let p5 := fun hu => cl250 hu a0
    let p6 := of_not_ne (fun hu => cl38 p4 p5 hu)
    let p7 := fun hu => cl254 p6 hu
    let p8 := of_not_ne (fun hu => cl130 hu p3 p7)
    let p9 := fun hu => cl345 hu p8
    let p10 := fun hu => cl396 hu p9 a2
    let p11 := of_not_ne (fun hu => cl78 p2 p10 hu)
    let p12 := fun hu => cl286 a0 hu
    let p13 := of_not_ne (fun hu => cl94 p9 p12 hu)
    cl329 p11 p13
  have cl407 : col 6 ≠ 1 → col 10 ≠ 0 → col 0 ≠ 0 → col 7 ≠ 2 → col 14 ≠ 1 → col 13 ≠ 2 → col 2 ≠ 1 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl404 a4 a3 a2 a1 a0 hu a6 a7 a5)
    let p1 := fun hu => cl298 hu p0
    let p2 := fun hu => cl383 hu a0 a1 a3 a4 a6
    let p3 := of_not_ne (fun hu => cl66 hu p1 p2)
    let p4 := fun hu => cl180 hu p3
    let p5 := fun hu => cl371 hu
    let p6 := fun hu => cl349 p0 hu
    let p7 := of_not_ne (fun hu => cl106 p5 p6 hu)
    let p8 := fun hu => cl185 hu p7
    cl10 p4 a6 p8
  have cl408 : col 25 = 0 → col 28 ≠ 2 → col 1 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl351 a0 hu
    let p1 := of_not_ne (fun hu => cl114 p0 hu a1)
    let p2 := fun hu => cl166 hu p1
    let p3 := fun hu => cl354 a0 hu
    let p4 := fun hu => cl377 hu
    let p5 := of_not_ne (fun hu => cl134 p3 p4 hu)
    let p6 := fun hu => cl170 hu p5
    cl6 a2 p2 p6
  have cl409 : col 3 = 1 → col 2 ≠ 1 → col 14 ≠ 1 → col 21 ≠ 2 → col 7 ≠ 2 → col 0 ≠ 0 → col 27 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl187 a0 hu
    let p1 := of_not_ne (fun hu => cl407 p0 hu a5 a4 a2 a7 a1 a6)
    let p2 := fun hu => cl193 a0 hu
    let p3 := of_not_ne (fun hu => cl86 hu p2 a3)
    cl255 p1 p3
  have cl410 : col 3 = 0 → col 25 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl192 a0 hu
    let p1 := of_not_ne (fun hu => cl86 p0 hu a2)
    let p2 := fun hu => cl334 p1 hu
    let p3 := fun hu => cl189 a0 hu
    let p4 := fun hu => cl372 hu
    let p5 := of_not_ne (fun hu => cl62 p3 p4 hu)
    let p6 := fun hu => cl293 p5 hu
    cl102 a1 p2 p6
  have cl411 : col 30 = 2 → col 0 ≠ 0 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl239 hu a0
    let p1 := fun hu => cl209 hu a2
    let p2 := fun hu => cl406 hu p0 p1
    let p3 := fun hu => cl370 hu
    let p4 := fun hu => cl365 hu a0
    let p5 := fun hu => cl378 hu
    let p6 := fun hu => cl405 hu a2 a3
    let p7 := of_not_ne (fun hu => cl138 hu p5 p6)
    let p8 := fun hu => cl171 hu p7
    let p9 := fun hu => cl408 hu p4 p8
    let p10 := fun hu => cl338 hu a0
    let p11 := fun hu => cl410 hu p9 p10
    let p12 := fun hu => cl197 hu a3
    let p13 := of_not_ne (fun hu => cl14 p11 hu p12)
    let p14 := fun hu => cl362 hu a2
    let p15 := fun hu => cl284 hu a3
    let p16 := of_not_ne (fun hu => cl409 p13 hu p2 p10 p0 a1 p14 p15)
    let p17 := fun hu => cl178 p16 hu
    let p18 := of_not_ne (fun hu => cl38 p3 p17 hu)
    let p19 := fun hu => cl251 p18 hu
    let p20 := of_not_ne (fun hu => cl58 hu p2 p19)
    let p21 := fun hu => cl213 hu p20
    let p22 := fun hu => cl175 p16 hu
    let p23 := of_not_ne (fun hu => cl22 p21 p22 hu)
    let p24 := fun hu => cl193 p13 hu
    let p25 := of_not_ne (fun hu => cl86 hu p24 p10)
    let p26 := fun hu => cl255 hu p25
    let p27 := fun hu => cl382 hu p21 p0 p2
    let p28 := of_not_ne (fun hu => cl42 p26 p27 hu)
    cl212 p23 p28
  have cl412 : col 7 ≠ 2 → col 14 ≠ 1 → col 7 ≠ 1 → col 6 ≠ 1 → col 10 ≠ 0 → col 0 ≠ 0 → col 27 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl370 hu
    let p1 := of_not_ne (fun hu => cl407 a3 a4 a5 a0 a1 a7 hu a6)
    let p2 := fun hu => cl178 p1 hu
    let p3 := of_not_ne (fun hu => cl30 hu a2 a0)
    let p4 := fun hu => cl231 p3 hu
    let p5 := of_not_ne (fun hu => cl58 p4 a1 hu)
    let p6 := fun hu => cl251 hu p5
    cl38 p0 p2 p6
  have cl413 : col 14 ≠ 1 → col 19 ≠ 0 → col 7 ≠ 1 → col 6 ≠ 1 → col 10 ≠ 0 → col 0 ≠ 0 → col 35 = 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl362 hu a6
    let p1 := of_not_ne (fun hu => cl412 hu a0 a2 a3 a4 a5 p0 a7)
    let p2 := fun hu => cl236 p1 hu
    let p3 := of_not_ne (fun hu => cl78 a1 hu p2)
    let p4 := fun hu => cl233 p1 hu
    let p5 := of_not_ne (fun hu => cl58 hu a0 p4)
    let p6 := fun hu => cl285 p5 hu
    let p7 := fun hu => cl209 hu a6
    cl396 p3 p6 p7
  have cl414 : col 21 = 0 → col 0 ≠ 0 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl336 a0 hu
    let p1 := fun hu => cl411 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => cl122 p0 hu p1)
    let p3 := fun hu => cl340 hu p2
    let p4 := fun hu => cl344 hu a2
    let p5 := of_not_ne (fun hu => cl90 hu p3 p4)
    let p6 := fun hu => cl324 hu p5
    let p7 := fun hu => cl238 hu p2
    let p8 := fun hu => cl192 hu a0
    let p9 := fun hu => cl197 hu a3
    let p10 := of_not_ne (fun hu => cl14 p8 hu p9)
    let p11 := fun hu => cl187 p10 hu
    let p12 := fun hu => cl255 hu a0
    let p13 := fun hu => cl284 hu a3
    let p14 := of_not_ne (fun hu => cl413 hu p6 p7 p11 p12 a1 a2 p13)
    let p15 := fun hu => cl209 hu a2
    let p16 := of_not_ne (fun hu => cl406 p14 hu p15)
    let p17 := fun hu => cl236 p16 hu
    let p18 := of_not_ne (fun hu => cl78 p6 hu p17)
    let p19 := fun hu => cl376 hu
    let p20 := fun hu => cl370 hu
    let p21 := fun hu => cl250 hu p14
    let p22 := of_not_ne (fun hu => cl38 p20 p21 hu)
    let p23 := fun hu => cl254 p22 hu
    let p24 := of_not_ne (fun hu => cl130 hu p19 p23)
    let p25 := fun hu => cl345 hu p24
    cl396 p18 p25 p15
  have cl415 : col 22 = 1 → col 25 ≠ 2 → col 30 ≠ 2 → col 0 ≠ 0 → col 1 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl151 hu a0
    let p1 := of_not_ne (fun hu => cl2 a3 p0 hu)
    let p2 := fun hu => cl161 p1 hu
    let p3 := fun hu => cl408 hu p2 a4
    let p4 := of_not_ne (fun hu => cl102 p3 hu a1)
    let p5 := fun hu => cl340 a0 hu
    let p6 := of_not_ne (fun hu => cl122 hu p5 a2)
    let p7 := fun hu => cl363 hu p6
    let p8 := of_not_ne (fun hu => cl114 p7 hu p2)
    cl352 p4 p8
  have cl416 : col 7 = 2 → col 19 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl236 a0 hu
    let p1 := of_not_ne (fun hu => cl78 a1 hu p0)
    let p2 := fun hu => cl376 hu
    let p3 := fun hu => cl388 a0 a1 hu
    let p4 := of_not_ne (fun hu => cl130 hu p2 p3)
    let p5 := fun hu => cl345 hu p4
    cl396 p1 p5 a2
  have cl417 : col 3 = 1 → col 21 ≠ 0 → col 30 ≠ 2 → col 0 ≠ 0 → col 1 ≠ 0 → col 27 ≠ 2 → col 22 ≠ 2 → col 4 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl193 a0 hu
    let p1 := of_not_ne (fun hu => cl86 a1 p0 hu)
    let p2 := fun hu => cl335 p1 hu
    let p3 := fun hu => cl415 hu p2 a2 a3 a4
    let p4 := of_not_ne (fun hu => cl90 hu p3 a6)
    let p5 := fun hu => cl339 p4 hu
    let p6 := of_not_ne (fun hu => cl122 p5 hu a2)
    let p7 := fun hu => cl238 hu p6
    let p8 := fun hu => cl324 hu p4
    let p9 := fun hu => cl416 hu p8 a7
    let p10 := of_not_ne (fun hu => cl30 hu p7 p9)
    let p11 := fun hu => cl406 hu p9 a7
    let p12 := fun hu => cl187 a0 hu
    let p13 := of_not_ne (fun hu => cl412 p9 p11 p7 p12 hu a3 a5 a8)
    cl228 p10 p13
  have cl418 : col 0 ≠ 0 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl414 hu a0 a1 a2
    let p1 := fun hu => cl411 hu a0 a1 a2
    let p2 := fun hu => cl378 hu
    let p3 := fun hu => cl405 hu a1 a2
    let p4 := of_not_ne (fun hu => cl138 hu p2 p3)
    let p5 := fun hu => cl171 hu p4
    let p6 := fun hu => cl362 hu a1
    let p7 := fun hu => cl344 hu a1
    let p8 := fun hu => cl209 hu a1
    let p9 := fun hu => cl284 hu a2
    let p10 := fun hu => cl417 hu p0 p1 a0 p5 p6 p7 p8 p9
    let p11 := fun hu => cl197 hu a2
    let p12 := of_not_ne (fun hu => cl14 hu p10 p11)
    let p13 := fun hu => cl189 p12 hu
    let p14 := fun hu => cl372 hu
    let p15 := of_not_ne (fun hu => cl62 p13 p14 hu)
    let p16 := fun hu => cl293 p15 hu
    let p17 := fun hu => cl415 hu p16 p1 a0 p5
    let p18 := of_not_ne (fun hu => cl90 hu p17 p7)
    let p19 := fun hu => cl324 hu p18
    let p20 := fun hu => cl416 hu p19 p8
    let p21 := fun hu => cl406 hu p20 p8
    let p22 := fun hu => cl339 p18 hu
    let p23 := of_not_ne (fun hu => cl122 p22 hu p1)
    let p24 := fun hu => cl238 hu p23
    let p25 := of_not_ne (fun hu => cl30 hu p24 p20)
    let p26 := fun hu => cl228 p25 hu
    let p27 := of_not_ne (fun hu => cl412 p20 p21 p24 hu p26 a0 p6 p9)
    let p28 := fun hu => cl337 hu p23
    let p29 := of_not_ne (fun hu => cl86 p0 p28 hu)
    let p30 := fun hu => cl257 hu p29
    let p31 := of_not_ne (fun hu => cl42 p26 hu p30)
    cl220 p27 p31
  have cl419 : col 28 ≠ 2 → col 25 ≠ 2 → col 28 ≠ 0 → col 1 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl408 hu a0 a3
    let p1 := of_not_ne (fun hu => cl114 a2 hu a0)
    let p2 := fun hu => cl352 hu p1
    cl102 p0 p2 a1
  have cl420 : col 24 ≠ 1 → col 30 ≠ 2 → col 7 ≠ 2 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl418 hu a3 a4)
    let p1 := fun hu => cl153 p0 hu
    let p2 := of_not_ne (fun hu => cl98 p1 a0 hu)
    let p3 := fun hu => cl371 hu
    let p4 := fun hu => cl362 hu a3
    let p5 := fun hu => cl284 hu a4
    let p6 := fun hu => cl394 p0 hu a0 p4 p5
    let p7 := fun hu => cl401 p0 a1 a2 p6 hu a3 a4
    let p8 := of_not_ne (fun hu => cl106 p3 p7 hu)
    cl350 p2 p8
  have cl421 : col 30 ≠ 2 → col 7 ≠ 2 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl378 hu
    let p1 := fun hu => cl405 hu a2 a3
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl171 hu p2
    let p4 := of_not_ne (fun hu => cl420 hu a0 a1 a2 a3)
    let p5 := fun hu => cl163 hu p4
    let p6 := of_not_ne (fun hu => cl6 p3 p5 hu)
    let p7 := fun hu => cl167 p6 hu
    let p8 := fun hu => cl408 hu p7 p3
    let p9 := of_not_ne (fun hu => cl418 hu a2 a3)
    let p10 := fun hu => cl159 p9 hu
    let p11 := of_not_ne (fun hu => cl419 p7 hu p10 p3)
    let p12 := fun hu => cl335 hu p11
    let p13 := fun hu => cl410 hu p8 p12
    let p14 := fun hu => cl197 hu a3
    let p15 := of_not_ne (fun hu => cl14 p13 hu p14)
    let p16 := fun hu => cl150 p9 hu
    let p17 := fun hu => cl344 hu a2
    let p18 := of_not_ne (fun hu => cl90 p16 hu p17)
    let p19 := fun hu => cl340 p18 hu
    let p20 := of_not_ne (fun hu => cl122 hu p19 a0)
    let p21 := fun hu => cl336 hu p20
    let p22 := of_not_ne (fun hu => cl86 p21 hu p12)
    cl193 p15 p22
  have cl422 : col 2 ≠ 1 → col 2 ≠ 2 → col 10 ≠ 0 → col 6 ≠ 1 → col 7 ≠ 2 → col 14 ≠ 1 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl10 hu a0 a1)
    let p1 := fun hu => cl180 p0 hu
    let p2 := fun hu => cl383 hu a3 a2 a4 a5 a0
    cl66 p1 a6 p2
  have cl423 : col 2 ≠ 2 → col 10 ≠ 0 → col 16 ≠ 1 → col 6 ≠ 1 → col 7 ≠ 2 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl370 hu
    let p1 := of_not_ne (fun hu => cl422 hu a0 a1 a3 a4 a5 a2)
    let p2 := fun hu => cl178 p1 hu
    let p3 := of_not_ne (fun hu => cl38 p0 p2 hu)
    let p4 := fun hu => cl251 p3 hu
    let p5 := of_not_ne (fun hu => cl58 hu a5 p4)
    let p6 := fun hu => cl213 hu p5
    let p7 := fun hu => cl175 p1 hu
    let p8 := of_not_ne (fun hu => cl22 p6 p7 hu)
    let p9 := fun hu => cl382 hu p6 a4 a5
    let p10 := of_not_ne (fun hu => cl42 a1 p9 hu)
    cl212 p8 p10
  have cl424 : col 7 ≠ 2 → col 14 ≠ 1 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl371 hu
    let p1 := of_not_ne (fun hu => cl418 hu a2 a3)
    let p2 := fun hu => cl153 p1 hu
    let p3 := fun hu => cl378 hu
    let p4 := fun hu => cl405 hu a2 a3
    let p5 := of_not_ne (fun hu => cl138 hu p3 p4)
    let p6 := fun hu => cl171 hu p5
    let p7 := fun hu => cl159 p1 hu
    let p8 := of_not_ne (fun hu => cl421 hu a0 a2 a3)
    let p9 := fun hu => cl365 hu p8
    let p10 := of_not_ne (fun hu => cl114 p7 hu p9)
    let p11 := fun hu => cl166 hu p10
    let p12 := of_not_ne (fun hu => cl6 p6 p11 hu)
    let p13 := fun hu => cl164 p12 hu
    let p14 := of_not_ne (fun hu => cl98 p2 hu p13)
    let p15 := fun hu => cl349 p14 hu
    let p16 := fun hu => cl408 hu p9 p6
    let p17 := fun hu => cl338 hu p8
    let p18 := fun hu => cl410 hu p16 p17
    let p19 := fun hu => cl197 hu a3
    let p20 := of_not_ne (fun hu => cl14 p18 hu p19)
    let p21 := fun hu => cl193 p20 hu
    let p22 := of_not_ne (fun hu => cl86 hu p21 p17)
    let p23 := fun hu => cl255 hu p22
    let p24 := fun hu => cl156 p1 hu
    let p25 := fun hu => cl362 hu a2
    let p26 := of_not_ne (fun hu => cl110 p24 hu p25)
    let p27 := fun hu => cl301 hu p26
    let p28 := fun hu => cl187 p20 hu
    let p29 := of_not_ne (fun hu => cl423 hu p23 p27 p28 a0 a1)
    let p30 := fun hu => cl185 p29 hu
    cl106 p0 p15 p30
  have cl425 : col 10 = 1 → col 21 ≠ 0 → col 5 ≠ 0 → col 16 ≠ 1 → col 28 ≠ 0 → col 24 ≠ 0 → col 1 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl256 a0 hu
    let p1 := of_not_ne (fun hu => cl86 a1 p0 hu)
    let p2 := fun hu => cl335 p1 hu
    let p3 := of_not_ne (fun hu => cl419 hu p2 a4 a6)
    let p4 := fun hu => cl167 hu p3
    let p5 := of_not_ne (fun hu => cl6 a6 hu p4)
    let p6 := fun hu => cl163 p5 hu
    let p7 := of_not_ne (fun hu => cl98 a5 p6 hu)
    let p8 := fun hu => cl299 hu p7
    let p9 := of_not_ne (fun hu => cl66 hu a3 p8)
    let p10 := fun hu => cl180 hu p9
    let p11 := fun hu => cl371 hu
    let p12 := fun hu => cl350 p7 hu
    let p13 := of_not_ne (fun hu => cl106 p11 hu p12)
    let p14 := fun hu => cl184 hu p13
    let p15 := fun hu => cl211 hu a0
    let p16 := of_not_ne (fun hu => cl22 a2 p15 hu)
    let p17 := fun hu => cl176 hu p16
    cl10 p10 p14 p17
  have cl426 : col 26 = 1 → col 2 ≠ 2 → col 16 ≠ 1 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl184 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a1)
    let p2 := fun hu => cl180 p1 hu
    let p3 := fun hu => cl349 hu a0
    let p4 := of_not_ne (fun hu => cl98 a3 p3 hu)
    let p5 := fun hu => cl299 hu p4
    cl66 p2 a2 p5
  have cl427 : col 28 ≠ 2 → col 21 ≠ 0 → col 28 ≠ 0 → col 1 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl408 hu a0 a3
    let p1 := of_not_ne (fun hu => cl419 a0 hu a2 a3)
    let p2 := fun hu => cl335 hu p1
    let p3 := fun hu => cl410 hu p0 p2
    let p4 := of_not_ne (fun hu => cl14 p3 hu a4)
    let p5 := of_not_ne (fun hu => cl86 a1 hu p2)
    cl193 p4 p5
  have cl428 : col 14 ≠ 1 → col 35 = 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl371 hu
    let p1 := of_not_ne (fun hu => cl418 hu a1 a2)
    let p2 := fun hu => cl153 p1 hu
    let p3 := fun hu => cl378 hu
    let p4 := fun hu => cl405 hu a1 a2
    let p5 := of_not_ne (fun hu => cl138 hu p3 p4)
    let p6 := fun hu => cl171 hu p5
    let p7 := fun hu => cl150 p1 hu
    let p8 := fun hu => cl344 hu a1
    let p9 := of_not_ne (fun hu => cl90 p7 hu p8)
    let p10 := fun hu => cl340 p9 hu
    let p11 := of_not_ne (fun hu => cl424 hu a0 a1 a2)
    let p12 := fun hu => cl239 p11 hu
    let p13 := of_not_ne (fun hu => cl122 hu p10 p12)
    let p14 := fun hu => cl336 hu p13
    let p15 := fun hu => cl159 p1 hu
    let p16 := fun hu => cl197 hu a2
    let p17 := of_not_ne (fun hu => cl427 hu p14 p15 p6 p16)
    let p18 := fun hu => cl167 hu p17
    let p19 := of_not_ne (fun hu => cl6 p6 hu p18)
    let p20 := fun hu => cl163 p19 hu
    let p21 := of_not_ne (fun hu => cl98 p2 p20 hu)
    let p22 := fun hu => cl350 p21 hu
    let p23 := of_not_ne (fun hu => cl106 p0 hu p22)
    let p24 := fun hu => cl156 p1 hu
    let p25 := fun hu => cl362 hu a1
    let p26 := of_not_ne (fun hu => cl110 p24 hu p25)
    let p27 := fun hu => cl301 hu p26
    let p28 := of_not_ne (fun hu => cl426 p23 hu p27 p2)
    let p29 := fun hu => cl233 p11 hu
    let p30 := of_not_ne (fun hu => cl58 hu a0 p29)
    let p31 := fun hu => cl213 hu p30
    let p32 := fun hu => cl425 hu p14 p31 p27 p15 p2 p6
    let p33 := fun hu => cl230 p11 hu
    let p34 := of_not_ne (fun hu => cl42 hu p32 p33)
    let p35 := fun hu => cl299 hu p21
    let p36 := of_not_ne (fun hu => cl66 hu p27 p35)
    let p37 := fun hu => cl294 p36 hu
    let p38 := fun hu => cl268 hu p26
    let p39 := fun hu => cl284 hu a2
    let p40 := of_not_ne (fun hu => cl392 p34 hu p37 p38 p39)
    cl176 p28 p40
  have cl429 : col 35 = 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl378 hu
    let p1 := fun hu => cl405 hu a0 a1
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl171 hu p2
    let p4 := of_not_ne (fun hu => cl418 hu a0 a1)
    let p5 := fun hu => cl153 p4 hu
    let p6 := fun hu => cl371 hu
    let p7 := fun hu => cl370 hu
    let p8 := of_not_ne (fun hu => cl428 hu a0 a1)
    let p9 := fun hu => cl250 hu p8
    let p10 := of_not_ne (fun hu => cl38 p7 p9 hu)
    let p11 := fun hu => cl179 hu p10
    let p12 := fun hu => cl156 p4 hu
    let p13 := fun hu => cl362 hu a0
    let p14 := of_not_ne (fun hu => cl110 p12 hu p13)
    let p15 := fun hu => cl301 hu p14
    let p16 := fun hu => cl426 hu p11 p15 p5
    let p17 := of_not_ne (fun hu => cl106 p6 p16 hu)
    let p18 := fun hu => cl350 hu p17
    let p19 := of_not_ne (fun hu => cl98 p5 hu p18)
    let p20 := fun hu => cl163 hu p19
    let p21 := fun hu => cl150 p4 hu
    let p22 := fun hu => cl344 hu a0
    let p23 := of_not_ne (fun hu => cl90 p21 hu p22)
    let p24 := fun hu => cl340 p23 hu
    let p25 := fun hu => cl209 hu a0
    let p26 := of_not_ne (fun hu => cl406 p8 hu p25)
    let p27 := fun hu => cl239 p26 hu
    let p28 := of_not_ne (fun hu => cl122 hu p24 p27)
    let p29 := fun hu => cl336 hu p28
    let p30 := fun hu => cl159 p4 hu
    let p31 := fun hu => cl197 hu a1
    let p32 := of_not_ne (fun hu => cl427 hu p29 p30 p3 p31)
    let p33 := fun hu => cl167 hu p32
    cl6 p3 p20 p33
  have cl430 : col 12 = 2 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl375 hu
    let p1 := fun hu => cl275 a0 hu
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl279 hu p2
    let p4 := fun hu => cl260 hu a0
    let p5 := of_not_ne (fun hu => cl46 a1 hu p4)
    let p6 := fun hu => cl262 p5 hu
    cl54 p3 p6 a2
  have cl431 : col 24 = 0 → col 16 ≠ 1 → col 30 = 0 → col 28 = 2 → col 1 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl237 hu a2
    let p1 := fun hu => cl153 hu a0
    let p2 := fun hu => cl161 hu a3
    let p3 := of_not_ne (fun hu => cl2 p1 hu p2)
    let p4 := fun hu => cl157 p3 hu
    let p5 := fun hu => cl297 hu a0
    let p6 := of_not_ne (fun hu => cl66 p5 a1 hu)
    let p7 := fun hu => cl302 p6 hu
    let p8 := of_not_ne (fun hu => cl110 hu p4 p7)
    let p9 := fun hu => cl360 p8 hu
    let p10 := fun hu => cl429 hu a5
    let p11 := of_not_ne (fun hu => cl142 p9 hu p10)
    let p12 := fun hu => cl208 hu p11
    let p13 := fun hu => cl277 hu p11
    let p14 := fun hu => cl267 hu p8
    let p15 := fun hu => cl284 hu a5
    let p16 := fun hu => cl430 hu p14 p15
    let p17 := of_not_ne (fun hu => cl50 hu p13 p16)
    let p18 := fun hu => cl270 p17 hu
    let p19 := fun hu => cl374 hu
    let p20 := of_not_ne (fun hu => cl118 p18 p19 hu)
    let p21 := fun hu => cl206 hu p20
    let p22 := of_not_ne (fun hu => cl18 hu p12 p21)
    let p23 := fun hu => cl198 p22 hu
    let p24 := fun hu => cl416 hu p23 p21
    let p25 := of_not_ne (fun hu => cl30 p0 hu p24)
    let p26 := fun hu => cl339 hu a2
    let p27 := fun hu => cl353 hu a3
    let p28 := fun hu => cl124 a2 hu
    let p29 := fun hu => cl415 hu p27 p28 p1 a4
    let p30 := of_not_ne (fun hu => cl90 p26 p29 hu)
    let p31 := fun hu => cl326 hu p30
    let p32 := of_not_ne (fun hu => cl78 p23 hu p31)
    cl235 p25 p32
  have cl432 : col 12 = 0 → col 30 = 0 → col 35 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl237 hu a1
    let p1 := fun hu => cl276 a0 hu
    let p2 := of_not_ne (fun hu => cl142 p1 hu a2)
    let p3 := fun hu => cl208 hu p2
    let p4 := fun hu => cl270 a0 hu
    let p5 := fun hu => cl374 hu
    let p6 := of_not_ne (fun hu => cl118 p4 p5 hu)
    let p7 := fun hu => cl206 hu p6
    let p8 := of_not_ne (fun hu => cl18 hu p3 p7)
    let p9 := fun hu => cl198 p8 hu
    let p10 := fun hu => cl416 hu p9 p7
    let p11 := of_not_ne (fun hu => cl30 p0 hu p10)
    let p12 := fun hu => cl339 hu a1
    let p13 := fun hu => cl343 hu p2
    let p14 := of_not_ne (fun hu => cl90 p12 p13 hu)
    let p15 := fun hu => cl326 hu p14
    let p16 := of_not_ne (fun hu => cl78 p9 hu p15)
    cl235 p11 p16
  have cl433 : col 11 ≠ 0 → col 14 ≠ 1 → col 5 ≠ 2 → col 18 ≠ 0 → col 30 = 0 → col 21 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl237 hu a4
    let p1 := fun hu => cl429 hu a6
    let p2 := fun hu => cl432 hu a4 p1
    let p3 := fun hu => cl284 hu a6
    let p4 := fun hu => cl430 hu a0 p3
    let p5 := of_not_ne (fun hu => cl50 p2 hu p4)
    let p6 := fun hu => cl259 hu p5
    let p7 := fun hu => cl392 hu a2 a3 p6 p3
    let p8 := of_not_ne (fun hu => cl46 a0 p6 hu)
    let p9 := fun hu => cl266 p8 hu
    let p10 := of_not_ne (fun hu => cl74 a3 hu p9)
    let p11 := fun hu => cl226 hu p10
    let p12 := fun hu => cl197 hu a6
    let p13 := fun hu => cl391 hu a5 p11 p12
    let p14 := of_not_ne (fun hu => cl42 p7 hu p13)
    let p15 := fun hu => cl229 hu p14
    let p16 := of_not_ne (fun hu => cl30 p0 p15 hu)
    let p17 := fun hu => cl217 hu p10
    let p18 := of_not_ne (fun hu => cl22 hu p17 a2)
    let p19 := fun hu => cl213 p18 hu
    let p20 := of_not_ne (fun hu => cl58 p19 a1 hu)
    cl233 p16 p20
  have cl434 : col 16 ≠ 1 → col 30 = 0 → col 28 = 2 → col 1 ≠ 0 → col 21 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl371 hu
    let p1 := fun hu => cl431 hu a0 a1 a2 a3 a5
    let p2 := fun hu => cl167 hu a2
    let p3 := of_not_ne (fun hu => cl6 a3 hu p2)
    let p4 := fun hu => cl163 p3 hu
    let p5 := of_not_ne (fun hu => cl98 p1 p4 hu)
    let p6 := fun hu => cl350 p5 hu
    let p7 := of_not_ne (fun hu => cl106 p0 hu p6)
    let p8 := of_not_ne (fun hu => cl426 p7 hu a0 p1)
    let p9 := fun hu => cl176 p8 hu
    let p10 := fun hu => cl299 hu p5
    let p11 := of_not_ne (fun hu => cl66 hu a0 p10)
    let p12 := fun hu => cl294 p11 hu
    let p13 := fun hu => cl370 hu
    let p14 := fun hu => cl179 p8 hu
    let p15 := of_not_ne (fun hu => cl38 p13 hu p14)
    let p16 := fun hu => cl250 p15 hu
    let p17 := of_not_ne (fun hu => cl433 hu p16 p9 p12 a1 a4 a5)
    let p18 := fun hu => cl47 p17 hu
    let p19 := fun hu => cl284 hu a5
    let p20 := fun hu => cl392 hu p9 p12 p18 p19
    let p21 := fun hu => cl261 p17 hu
    let p22 := of_not_ne (fun hu => cl54 p21 hu p19)
    let p23 := fun hu => cl223 hu p22
    let p24 := fun hu => cl197 hu a5
    let p25 := fun hu => cl391 hu a4 p23 p24
    let p26 := of_not_ne (fun hu => cl42 p20 hu p25)
    let p27 := fun hu => cl116 hu a2
    let p28 := of_not_ne (fun hu => cl425 p26 a4 hu a0 p27 p1 a3)
    let p29 := fun hu => cl213 p28 hu
    let p30 := fun hu => cl237 hu a1
    let p31 := fun hu => cl229 hu p26
    let p32 := of_not_ne (fun hu => cl30 p30 p31 hu)
    let p33 := fun hu => cl233 p32 hu
    cl58 p29 p16 p33
  have cl435 : col 5 = 0 → col 14 ≠ 2 → col 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl370 hu
    let p1 := fun hu => cl213 a0 hu
    let p2 := of_not_ne (fun hu => cl58 p1 hu a1)
    let p3 := fun hu => cl250 hu p2
    let p4 := fun hu => cl174 hu a0
    let p5 := of_not_ne (fun hu => cl10 p4 a2 hu)
    let p6 := fun hu => cl179 p5 hu
    cl38 p0 p3 p6
  have cl437 : col 11 ≠ 0 → col 27 ≠ 1 → col 12 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl284 hu a3
    let p1 := fun hu => cl430 hu a0 p0
    let p2 := of_not_ne (fun hu => cl50 a2 hu p1)
    let p3 := fun hu => cl277 p2 hu
    let p4 := fun hu => cl429 hu a3
    let p5 := of_not_ne (fun hu => cl142 hu p3 p4)
    let p6 := fun hu => cl360 hu p5
    let p7 := fun hu => cl259 hu p2
    let p8 := of_not_ne (fun hu => cl46 a0 p7 hu)
    let p9 := fun hu => cl269 p8 hu
    cl110 p6 a1 p9
  have cl438 : col 7 = 2 → col 10 ≠ 0 → col 5 ≠ 2 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl233 a0 hu
    let p1 := fun hu => cl435 hu p0 a3
    let p2 := of_not_ne (fun hu => cl22 p1 hu a2)
    let p3 := fun hu => cl230 a0 hu
    let p4 := of_not_ne (fun hu => cl42 a1 hu p3)
    cl211 p2 p4
  have cl439 : col 30 = 0 → col 28 = 2 → col 1 ≠ 0 → col 21 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl237 hu a0
    let p1 := of_not_ne (fun hu => cl434 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => cl301 p1 hu
    let p3 := fun hu => cl429 hu a4
    let p4 := fun hu => cl432 hu a0 p3
    let p5 := of_not_ne (fun hu => cl437 hu p2 p4 a4)
    let p6 := fun hu => cl264 p5 hu
    let p7 := fun hu => cl295 p1 hu
    let p8 := of_not_ne (fun hu => cl74 p6 p7 hu)
    let p9 := fun hu => cl218 hu p8
    let p10 := fun hu => cl47 p5 hu
    let p11 := fun hu => cl284 hu a4
    let p12 := fun hu => cl392 hu p9 p6 p10 p11
    let p13 := fun hu => cl181 hu p1
    let p14 := fun hu => cl438 hu p12 p9 p13
    let p15 := of_not_ne (fun hu => cl30 p0 hu p14)
    let p16 := fun hu => cl261 p5 hu
    let p17 := of_not_ne (fun hu => cl54 p16 hu p11)
    let p18 := fun hu => cl223 hu p17
    let p19 := fun hu => cl197 hu a4
    let p20 := fun hu => cl391 hu a3 p18 p19
    let p21 := of_not_ne (fun hu => cl42 p12 hu p20)
    cl229 p15 p21
  have cl440 : col 35 = 0 → col 19 ≠ 0 → col 23 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl342 hu a0
    let p1 := of_not_ne (fun hu => cl90 p0 a3 hu)
    let p2 := fun hu => cl326 hu p1
    let p3 := of_not_ne (fun hu => cl78 a1 hu p2)
    let p4 := fun hu => cl328 p3 hu
    let p5 := of_not_ne (fun hu => cl94 hu p4 a2)
    let p6 := fun hu => cl330 hu p5
    let p7 := fun hu => cl373 hu
    let p8 := fun hu => cl207 hu a0
    let p9 := fun hu => cl199 hu p3
    let p10 := of_not_ne (fun hu => cl18 p8 p9 hu)
    let p11 := fun hu => cl203 p10 hu
    cl82 p6 p7 p11
  have cl441 : col 2 ≠ 1 → col 5 = 0 → col 10 ≠ 0 → col 12 ≠ 0 → col 5 ≠ 2 → col 30 = 1 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl374 hu
    let p2 := fun hu => cl238 hu a5
    let p3 := fun hu => cl438 hu a2 a4 a0
    let p4 := of_not_ne (fun hu => cl30 hu p2 p3)
    let p5 := fun hu => cl234 p4 hu
    let p6 := of_not_ne (fun hu => cl435 a1 hu a0)
    let p7 := fun hu => cl287 p6 hu
    let p8 := fun hu => cl340 hu a5
    let p9 := fun hu => cl440 hu p5 p7 p8
    let p10 := of_not_ne (fun hu => cl142 p9 hu a6)
    let p11 := fun hu => cl277 hu p10
    let p12 := of_not_ne (fun hu => cl50 a3 p11 hu)
    let p13 := fun hu => cl272 p12 hu
    let p14 := of_not_ne (fun hu => cl118 hu p1 p13)
    let p15 := fun hu => cl204 hu p14
    let p16 := fun hu => cl208 hu p10
    let p17 := of_not_ne (fun hu => cl18 p15 p16 hu)
    let p18 := fun hu => cl203 p17 hu
    let p19 := of_not_ne (fun hu => cl82 hu p0 p18)
    let p20 := fun hu => cl330 p19 hu
    let p21 := fun hu => cl200 p17 hu
    let p22 := of_not_ne (fun hu => cl78 p5 hu p21)
    let p23 := fun hu => cl328 p22 hu
    cl94 p20 p23 p7
  have cl442 : col 11 = 0 → col 5 ≠ 2 → col 10 ≠ 2 → col 30 = 1 → col 24 ≠ 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl267 a0 hu
    let p1 := fun hu => cl371 hu
    let p2 := fun hu => cl264 a0 hu
    let p3 := fun hu => cl47 a0 hu
    let p4 := fun hu => cl284 hu a6
    let p5 := fun hu => cl392 hu a1 p2 p3 p4
    let p6 := of_not_ne (fun hu => cl42 p5 hu a2)
    let p7 := fun hu => cl211 hu p6
    let p8 := of_not_ne (fun hu => cl22 hu p7 a1)
    let p9 := fun hu => cl258 a0 hu
    let p10 := fun hu => cl429 hu a6
    let p11 := of_not_ne (fun hu => cl441 hu p8 p5 p9 a1 a3 p10)
    let p12 := fun hu => cl184 p11 hu
    let p13 := of_not_ne (fun hu => cl106 p1 p12 hu)
    let p14 := fun hu => cl350 hu p13
    let p15 := of_not_ne (fun hu => cl98 hu a4 p14)
    let p16 := fun hu => cl153 hu p15
    let p17 := of_not_ne (fun hu => cl2 p16 hu a5)
    let p18 := fun hu => cl157 p17 hu
    let p19 := fun hu => cl297 hu p15
    let p20 := fun hu => cl181 p11 hu
    let p21 := of_not_ne (fun hu => cl66 p19 p20 hu)
    let p22 := fun hu => cl302 p21 hu
    cl110 p0 p18 p22
  have cl443 : col 2 = 1 → col 14 ≠ 0 → col 11 ≠ 0 → col 24 ≠ 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl376 hu
    let p2 := fun hu => cl370 hu
    let p3 := fun hu => cl178 a0 hu
    let p4 := of_not_ne (fun hu => cl38 p2 p3 hu)
    let p5 := fun hu => cl254 p4 hu
    let p6 := of_not_ne (fun hu => cl130 hu p1 p5)
    let p7 := fun hu => cl345 hu p6
    let p8 := fun hu => cl251 p4 hu
    let p9 := of_not_ne (fun hu => cl58 a1 hu p8)
    let p10 := fun hu => cl286 p9 hu
    let p11 := of_not_ne (fun hu => cl94 p7 p10 hu)
    let p12 := fun hu => cl332 hu p11
    let p13 := of_not_ne (fun hu => cl82 hu p0 p12)
    let p14 := fun hu => cl201 hu p13
    let p15 := fun hu => cl371 hu
    let p16 := fun hu => cl184 a0 hu
    let p17 := of_not_ne (fun hu => cl106 p15 p16 hu)
    let p18 := fun hu => cl350 hu p17
    let p19 := of_not_ne (fun hu => cl98 hu a3 p18)
    let p20 := fun hu => cl153 hu p19
    let p21 := of_not_ne (fun hu => cl2 p20 hu a4)
    let p22 := fun hu => cl157 p21 hu
    let p23 := of_not_ne (fun hu => cl437 a2 p22 hu a5)
    let p24 := fun hu => cl276 p23 hu
    let p25 := fun hu => cl429 hu a5
    let p26 := of_not_ne (fun hu => cl142 p24 hu p25)
    let p27 := fun hu => cl208 hu p26
    let p28 := fun hu => cl270 p23 hu
    let p29 := fun hu => cl374 hu
    let p30 := of_not_ne (fun hu => cl118 p28 p29 hu)
    let p31 := fun hu => cl206 hu p30
    cl18 p14 p27 p31
  have cl444 : col 18 ≠ 1 → col 18 ≠ 0 → col 6 ≠ 1 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl385 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl74 a1 a0 hu)
    let p2 := fun hu => cl227 hu p1
    cl26 p0 a2 p2
  have cl445 : col 10 ≠ 0 → col 5 ≠ 2 → col 10 ≠ 2 → col 30 = 1 → col 24 ≠ 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl42 a0 hu a2)
    let p1 := fun hu => cl211 hu p0
    let p2 := of_not_ne (fun hu => cl22 hu p1 a1)
    let p3 := fun hu => cl216 p2 hu
    let p4 := fun hu => cl220 hu p0
    let p5 := fun hu => cl442 hu a1 a2 a3 a4 a5 a6
    let p6 := fun hu => cl284 hu a6
    let p7 := of_not_ne (fun hu => cl444 hu p3 p4 p5 p6)
    let p8 := fun hu => cl295 hu p7
    let p9 := fun hu => cl174 hu p2
    let p10 := fun hu => cl213 p2 hu
    let p11 := fun hu => cl443 hu p10 p5 a4 a5 a6
    let p12 := of_not_ne (fun hu => cl10 p9 p11 hu)
    let p13 := fun hu => cl182 p12 hu
    let p14 := of_not_ne (fun hu => cl66 hu p8 p13)
    let p15 := fun hu => cl300 p14 hu
    let p16 := fun hu => cl265 hu p7
    let p17 := of_not_ne (fun hu => cl46 p5 p16 hu)
    let p18 := fun hu => cl269 p17 hu
    let p19 := of_not_ne (fun hu => cl110 p15 hu p18)
    let p20 := fun hu => cl429 hu a6
    let p21 := of_not_ne (fun hu => cl441 p11 p2 a0 hu a1 a3 p20)
    let p22 := fun hu => cl276 p21 hu
    let p23 := of_not_ne (fun hu => cl142 p22 hu p20)
    cl361 p19 p23
  have cl446 : col 12 = 0 → col 7 = 2 → col 35 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl276 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 hu a2)
    let p2 := fun hu => cl208 hu p1
    let p3 := fun hu => cl270 a0 hu
    let p4 := fun hu => cl374 hu
    let p5 := of_not_ne (fun hu => cl118 p3 p4 hu)
    let p6 := fun hu => cl206 hu p5
    let p7 := of_not_ne (fun hu => cl18 hu p2 p6)
    let p8 := of_not_ne (fun hu => cl416 a1 hu p6)
    cl198 p7 p8
  have cl447 : col 5 ≠ 2 → col 10 ≠ 2 → col 30 = 1 → col 24 ≠ 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl442 hu a0 a1 a2 a3 a4 a5
    let p1 := of_not_ne (fun hu => cl445 hu a0 a1 a2 a3 a4 a5)
    let p2 := fun hu => cl228 hu p1
    let p3 := fun hu => cl238 hu a2
    let p4 := of_not_ne (fun hu => cl30 p2 p3 hu)
    let p5 := fun hu => cl429 hu a5
    let p6 := fun hu => cl446 hu p4 p5
    let p7 := of_not_ne (fun hu => cl437 p0 hu p6 a5)
    let p8 := fun hu => cl157 hu p7
    let p9 := of_not_ne (fun hu => cl2 hu p8 a4)
    let p10 := fun hu => cl153 p9 hu
    let p11 := fun hu => cl284 hu a5
    let p12 := fun hu => cl430 hu p0 p11
    let p13 := of_not_ne (fun hu => cl50 p6 hu p12)
    let p14 := fun hu => cl259 hu p13
    let p15 := of_not_ne (fun hu => cl392 p1 a0 hu p14 p11)
    let p16 := fun hu => cl294 hu p15
    let p17 := fun hu => cl301 hu p7
    let p18 := of_not_ne (fun hu => cl66 p16 p17 hu)
    let p19 := fun hu => cl299 p18 hu
    cl98 p10 a3 p19
  have cl448 : col 27 = 1 → col 2 ≠ 2 → col 24 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl157 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu p0 a3)
    let p2 := fun hu => cl153 p1 hu
    let p3 := of_not_ne (fun hu => cl98 p2 a2 hu)
    let p4 := fun hu => cl371 hu
    let p5 := fun hu => cl301 hu a0
    let p6 := fun hu => cl426 hu a1 p5 p2
    let p7 := of_not_ne (fun hu => cl106 p4 p6 hu)
    cl350 p3 p7
  have cl449 : col 11 = 0 → col 27 ≠ 1 → col 18 ≠ 2 → col 2 ≠ 2 → col 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl264 a0 hu
    let p1 := of_not_ne (fun hu => cl74 p0 hu a2)
    let p2 := fun hu => cl295 hu p1
    let p3 := fun hu => cl267 a0 hu
    let p4 := of_not_ne (fun hu => cl110 p3 a1 hu)
    let p5 := fun hu => cl302 hu p4
    let p6 := of_not_ne (fun hu => cl66 hu p2 p5)
    let p7 := fun hu => cl297 p6 hu
    let p8 := of_not_ne (fun hu => cl98 p7 a4 hu)
    let p9 := fun hu => cl371 hu
    let p10 := fun hu => cl426 hu a3 p2 p7
    let p11 := of_not_ne (fun hu => cl106 p9 p10 hu)
    cl350 p8 p11
  have cl450 : col 28 = 2 → col 1 ≠ 0 → col 21 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl439 hu a0 a1 a2 a3
    let p1 := fun hu => cl365 a0 hu
    let p2 := of_not_ne (fun hu => cl122 p0 hu p1)
    let p3 := fun hu => cl238 hu p2
    let p4 := fun hu => cl337 hu p2
    let p5 := of_not_ne (fun hu => cl86 a2 p4 hu)
    let p6 := fun hu => cl257 hu p5
    let p7 := fun hu => cl167 hu a0
    let p8 := of_not_ne (fun hu => cl6 a1 hu p7)
    let p9 := fun hu => cl163 p8 hu
    let p10 := fun hu => cl161 hu a0
    let p11 := of_not_ne (fun hu => cl447 hu p6 p2 p9 p10 a3)
    let p12 := fun hu => cl176 hu p11
    let p13 := fun hu => cl448 hu p12 p9 p10
    let p14 := fun hu => cl218 p11 hu
    let p15 := fun hu => cl449 hu p13 p14 p12 p9
    let p16 := of_not_ne (fun hu => cl437 p15 p13 hu a3)
    let p17 := fun hu => cl429 hu a3
    let p18 := fun hu => cl446 p16 hu p17
    let p19 := of_not_ne (fun hu => cl30 hu p3 p18)
    let p20 := fun hu => cl231 p19 hu
    let p21 := fun hu => cl215 p11 hu
    let p22 := of_not_ne (fun hu => cl58 p20 hu p21)
    let p23 := fun hu => cl270 p16 hu
    let p24 := fun hu => cl374 hu
    let p25 := of_not_ne (fun hu => cl118 p23 p24 hu)
    let p26 := fun hu => cl206 hu p25
    cl406 p22 p18 p26
  have cl451 : col 21 ≠ 2 → col 25 ≠ 0 → col 21 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl410 hu a1 a0
    let p1 := of_not_ne (fun hu => cl86 a2 hu a0)
    let p2 := fun hu => cl193 hu p1
    cl14 p0 p2 a3
  have cl452 : col 12 = 0 → col 7 ≠ 1 → col 10 ≠ 2 → col 0 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl258 hu a0
    let p1 := fun hu => cl429 hu a4
    let p2 := fun hu => cl446 a0 hu p1
    let p3 := fun hu => cl270 a0 hu
    let p4 := fun hu => cl374 hu
    let p5 := of_not_ne (fun hu => cl118 p3 p4 hu)
    let p6 := fun hu => cl206 hu p5
    let p7 := fun hu => cl406 hu p2 p6
    let p8 := of_not_ne (fun hu => cl30 hu a1 p2)
    let p9 := fun hu => cl228 p8 hu
    let p10 := of_not_ne (fun hu => cl42 p9 hu a2)
    let p11 := fun hu => cl220 hu p10
    let p12 := fun hu => cl284 hu a4
    let p13 := of_not_ne (fun hu => cl412 p2 p7 a1 p11 p9 a3 hu p12)
    let p14 := fun hu => cl269 hu p13
    let p15 := of_not_ne (fun hu => cl46 p0 hu p14)
    let p16 := of_not_ne (fun hu => cl382 p10 hu p2 p7)
    let p17 := fun hu => cl216 p16 hu
    let p18 := of_not_ne (fun hu => cl444 hu p17 p11 p0 p12)
    cl265 p15 p18
  have cl453 : col 27 = 1 → col 22 ≠ 1 → col 0 ≠ 0 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl361 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a3)
    let p2 := fun hu => cl342 hu p1
    let p3 := fun hu => cl157 hu a0
    let p4 := of_not_ne (fun hu => cl2 a2 p3 hu)
    let p5 := fun hu => cl152 p4 hu
    cl90 p2 a1 p5
  have cl454 : col 1 ≠ 0 → col 21 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl450 hu a0 a1 a2
    let p1 := fun hu => cl408 hu p0 a0
    let p2 := fun hu => cl197 hu a2
    let p3 := of_not_ne (fun hu => cl451 hu p1 a1 p2)
    let p4 := fun hu => cl335 p3 hu
    let p5 := fun hu => cl338 p3 hu
    let p6 := of_not_ne (fun hu => cl427 p0 a1 hu a0 p2)
    let p7 := fun hu => cl159 hu p6
    let p8 := fun hu => cl415 hu p4 p5 p7 a0
    let p9 := fun hu => cl429 hu a2
    let p10 := fun hu => cl453 hu p8 p7 p9
    let p11 := fun hu => cl363 p6 hu
    let p12 := of_not_ne (fun hu => cl122 p11 hu p5)
    let p13 := fun hu => cl238 hu p12
    let p14 := fun hu => cl257 hu p3
    let p15 := fun hu => cl452 hu p13 p14 p7 a2
    let p16 := of_not_ne (fun hu => cl437 hu p10 p15 a2)
    let p17 := fun hu => cl267 p16 hu
    let p18 := of_not_ne (fun hu => cl110 p17 p10 hu)
    let p19 := fun hu => cl158 hu p18
    let p20 := of_not_ne (fun hu => cl2 p7 hu p19)
    let p21 := fun hu => cl154 p20 hu
    let p22 := of_not_ne (fun hu => cl447 hu p14 p12 p21 p19 a2)
    let p23 := fun hu => cl218 p22 hu
    let p24 := fun hu => cl176 hu p22
    cl449 p16 p10 p23 p24 p21
  have cl455 : col 5 = 2 → col 27 ≠ 1 → col 11 = 0 → col 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl218 a0 hu
    let p1 := fun hu => cl176 hu a0
    cl449 a2 a1 p0 p1 a3
  have cl457 : col 5 ≠ 2 → col 11 = 0 → col 21 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl264 a1 hu
    let p1 := fun hu => cl47 a1 hu
    let p2 := fun hu => cl284 hu a3
    let p3 := fun hu => cl392 hu a0 p0 p1 p2
    let p4 := fun hu => cl261 a1 hu
    let p5 := of_not_ne (fun hu => cl54 p4 hu p2)
    let p6 := fun hu => cl223 hu p5
    let p7 := fun hu => cl197 hu a3
    let p8 := fun hu => cl391 hu a2 p6 p7
    let p9 := of_not_ne (fun hu => cl42 p3 hu p8)
    let p10 := fun hu => cl229 hu p9
    let p11 := fun hu => cl371 hu
    let p12 := of_not_ne (fun hu => cl454 hu a2 a3)
    let p13 := fun hu => cl171 p12 hu
    let p14 := fun hu => cl378 hu
    let p15 := of_not_ne (fun hu => cl138 p13 p14 hu)
    let p16 := fun hu => cl359 hu p15
    let p17 := of_not_ne (fun hu => cl106 p11 hu p16)
    let p18 := fun hu => cl184 hu p17
    let p19 := fun hu => cl438 hu p3 a0 p18
    let p20 := of_not_ne (fun hu => cl30 hu p10 p19)
    let p21 := fun hu => cl211 hu p9
    let p22 := of_not_ne (fun hu => cl22 hu p21 a0)
    let p23 := fun hu => cl258 a1 hu
    let p24 := fun hu => cl429 hu a3
    let p25 := fun hu => cl441 p18 p22 p3 p23 a0 hu p24
    let p26 := fun hu => cl256 p9 hu
    let p27 := of_not_ne (fun hu => cl86 a2 p26 hu)
    let p28 := fun hu => cl338 p27 hu
    let p29 := of_not_ne (fun hu => cl122 hu p25 p28)
    cl237 p20 p29
  have cl458 : col 11 = 0 → col 21 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl371 hu
    let p1 := of_not_ne (fun hu => cl457 hu a0 a1 a2)
    let p2 := fun hu => cl176 hu p1
    let p3 := fun hu => cl264 a0 hu
    let p4 := fun hu => cl218 p1 hu
    let p5 := of_not_ne (fun hu => cl74 p3 hu p4)
    let p6 := fun hu => cl295 hu p5
    let p7 := of_not_ne (fun hu => cl454 hu a1 a2)
    let p8 := fun hu => cl162 p7 hu
    let p9 := fun hu => cl426 hu p2 p6 p8
    let p10 := fun hu => cl171 p7 hu
    let p11 := fun hu => cl378 hu
    let p12 := of_not_ne (fun hu => cl138 p10 p11 hu)
    let p13 := fun hu => cl359 hu p12
    cl106 p0 p9 p13
  have cl459 : col 27 = 1 → col 21 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl458 hu a1 a2
    let p1 := fun hu => cl370 hu
    let p2 := fun hu => cl371 hu
    let p3 := of_not_ne (fun hu => cl454 hu a1 a2)
    let p4 := fun hu => cl171 p3 hu
    let p5 := fun hu => cl378 hu
    let p6 := of_not_ne (fun hu => cl138 p4 p5 hu)
    let p7 := fun hu => cl359 hu p6
    let p8 := of_not_ne (fun hu => cl106 p2 hu p7)
    let p9 := fun hu => cl301 hu a0
    let p10 := fun hu => cl162 p3 hu
    let p11 := of_not_ne (fun hu => cl426 p8 hu p9 p10)
    let p12 := fun hu => cl179 p11 hu
    let p13 := of_not_ne (fun hu => cl38 p1 hu p12)
    let p14 := fun hu => cl250 p13 hu
    let p15 := fun hu => cl176 p11 hu
    let p16 := fun hu => cl182 p11 hu
    let p17 := of_not_ne (fun hu => cl66 hu p9 p16)
    let p18 := fun hu => cl294 p17 hu
    let p19 := fun hu => cl433 p0 p14 p15 p18 hu a1 a2
    let p20 := fun hu => cl349 hu p8
    let p21 := of_not_ne (fun hu => cl384 a0 p16 hu p20)
    let p22 := fun hu => cl113 a0 hu
    let p23 := fun hu => cl284 hu a2
    let p24 := fun hu => cl394 p21 hu p20 p22 p23
    let p25 := fun hu => cl197 hu a2
    let p26 := fun hu => cl391 hu a1 p24 p25
    let p27 := of_not_ne (fun hu => cl98 p10 p20 hu)
    let p28 := fun hu => cl155 hu p27
    let p29 := fun hu => cl447 p15 p26 hu p20 p28 a2
    let p30 := fun hu => cl168 p3 hu
    let p31 := fun hu => cl377 hu
    let p32 := of_not_ne (fun hu => cl134 p30 p31 hu)
    let p33 := fun hu => cl356 hu p32
    let p34 := fun hu => cl386 hu p14 p33 p6 p22 a2
    cl122 p19 p29 p34
  have cl460 : col 30 = 2 → col 22 ≠ 1 → col 0 ≠ 2 → col 28 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl341 hu a0
    let p1 := of_not_ne (fun hu => cl90 hu a1 p0)
    let p2 := fun hu => cl150 hu p1
    let p3 := fun hu => cl365 hu a0
    let p4 := of_not_ne (fun hu => cl114 a3 hu p3)
    let p5 := fun hu => cl160 hu p4
    cl2 p2 p5 a2
  have cl461 : col 21 ≠ 0 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl458 hu a0 a1
    let p1 := fun hu => cl459 hu a0 a1
    let p2 := of_not_ne (fun hu => cl437 p0 p1 hu a1)
    let p3 := fun hu => cl429 hu a1
    let p4 := fun hu => cl432 p2 hu p3
    let p5 := fun hu => cl276 p2 hu
    let p6 := of_not_ne (fun hu => cl142 p5 hu p3)
    let p7 := fun hu => cl343 hu p6
    let p8 := of_not_ne (fun hu => cl454 hu a0 a1)
    let p9 := fun hu => cl162 p8 hu
    let p10 := fun hu => cl371 hu
    let p11 := fun hu => cl171 p8 hu
    let p12 := fun hu => cl378 hu
    let p13 := of_not_ne (fun hu => cl138 p11 p12 hu)
    let p14 := fun hu => cl359 hu p13
    let p15 := of_not_ne (fun hu => cl106 p10 hu p14)
    let p16 := fun hu => cl349 hu p15
    let p17 := of_not_ne (fun hu => cl98 p9 p16 hu)
    let p18 := fun hu => cl155 hu p17
    let p19 := fun hu => cl165 p8 hu
    let p20 := fun hu => cl460 hu p7 p18 p19
    let p21 := of_not_ne (fun hu => cl122 p4 hu p20)
    let p22 := fun hu => cl337 hu p21
    let p23 := of_not_ne (fun hu => cl86 a0 p22 hu)
    let p24 := fun hu => cl257 hu p23
    let p25 := of_not_ne (fun hu => cl447 hu p24 p21 p16 p18 a1)
    let p26 := fun hu => cl238 hu p21
    let p27 := fun hu => cl446 p2 hu p3
    let p28 := of_not_ne (fun hu => cl30 hu p26 p27)
    let p29 := fun hu => cl231 p28 hu
    let p30 := fun hu => cl270 p2 hu
    let p31 := fun hu => cl374 hu
    let p32 := of_not_ne (fun hu => cl118 p30 p31 hu)
    let p33 := fun hu => cl206 hu p32
    let p34 := fun hu => cl406 hu p27 p33
    let p35 := of_not_ne (fun hu => cl58 p29 p34 hu)
    cl215 p25 p35
  have cl462 : col 11 ≠ 0 → col 27 ≠ 1 → col 1 = 0 → col 30 = 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl461 hu a5)
    let p1 := fun hu => cl192 hu p0
    let p2 := fun hu => cl197 hu a5
    let p3 := of_not_ne (fun hu => cl14 p1 hu p2)
    let p4 := fun hu => cl187 p3 hu
    let p5 := fun hu => cl238 hu a3
    let p6 := of_not_ne (fun hu => cl437 a0 a1 hu a5)
    let p7 := fun hu => cl429 hu a5
    let p8 := fun hu => cl446 p6 hu p7
    let p9 := of_not_ne (fun hu => cl30 hu p5 p8)
    let p10 := fun hu => cl231 p9 hu
    let p11 := fun hu => cl270 p6 hu
    let p12 := fun hu => cl374 hu
    let p13 := of_not_ne (fun hu => cl118 p11 p12 hu)
    let p14 := fun hu => cl206 hu p13
    let p15 := fun hu => cl406 hu p8 p14
    let p16 := of_not_ne (fun hu => cl58 p10 p15 hu)
    let p17 := fun hu => cl215 hu p16
    let p18 := fun hu => cl371 hu
    let p19 := fun hu => cl171 a2 hu
    let p20 := fun hu => cl378 hu
    let p21 := of_not_ne (fun hu => cl138 p19 p20 hu)
    let p22 := fun hu => cl359 hu p21
    let p23 := of_not_ne (fun hu => cl106 p18 hu p22)
    let p24 := fun hu => cl349 hu p23
    let p25 := of_not_ne (fun hu => cl447 p17 hu a3 p24 a4 a5)
    let p26 := fun hu => cl221 hu p25
    let p27 := of_not_ne (fun hu => cl26 hu p4 p26)
    let p28 := fun hu => cl284 hu a5
    let p29 := of_not_ne (fun hu => cl385 p27 hu a0 p28)
    let p30 := fun hu => cl295 hu p29
    let p31 := fun hu => cl162 a2 hu
    let p32 := of_not_ne (fun hu => cl98 p31 p24 hu)
    let p33 := fun hu => cl299 hu p32
    let p34 := of_not_ne (fun hu => cl66 hu p30 p33)
    let p35 := fun hu => cl300 p34 hu
    let p36 := fun hu => cl222 p27 hu
    let p37 := of_not_ne (fun hu => cl54 p36 hu p28)
    let p38 := fun hu => cl262 hu p37
    let p39 := of_not_ne (fun hu => cl46 a0 p38 hu)
    let p40 := fun hu => cl269 p39 hu
    cl110 p35 a1 p40
  have cl463 : col 35 = 1 → col 1 = 0 → col 30 = 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl374 hu
    let p2 := fun hu => cl361 hu a0
    let p3 := of_not_ne (fun hu => cl462 hu p2 a1 a2 a3 a4)
    let p4 := fun hu => cl258 p3 hu
    let p5 := fun hu => cl277 hu a0
    let p6 := of_not_ne (fun hu => cl50 p4 p5 hu)
    let p7 := fun hu => cl272 p6 hu
    let p8 := of_not_ne (fun hu => cl118 hu p1 p7)
    let p9 := fun hu => cl204 hu p8
    let p10 := fun hu => cl208 hu a0
    let p11 := of_not_ne (fun hu => cl18 p9 p10 hu)
    let p12 := fun hu => cl203 p11 hu
    let p13 := of_not_ne (fun hu => cl82 hu p0 p12)
    let p14 := fun hu => cl330 p13 hu
    let p15 := fun hu => cl238 hu a2
    let p16 := of_not_ne (fun hu => cl461 hu a4)
    let p17 := fun hu => cl255 hu p16
    let p18 := fun hu => cl371 hu
    let p19 := fun hu => cl171 a1 hu
    let p20 := fun hu => cl378 hu
    let p21 := of_not_ne (fun hu => cl138 p19 p20 hu)
    let p22 := fun hu => cl359 hu p21
    let p23 := of_not_ne (fun hu => cl106 p18 hu p22)
    let p24 := fun hu => cl349 hu p23
    let p25 := fun hu => cl455 hu p2 p3 p24
    let p26 := fun hu => cl184 hu p23
    let p27 := fun hu => cl438 hu p17 p25 p26
    let p28 := of_not_ne (fun hu => cl30 hu p15 p27)
    let p29 := fun hu => cl234 p28 hu
    let p30 := fun hu => cl200 p11 hu
    let p31 := of_not_ne (fun hu => cl78 p29 hu p30)
    let p32 := fun hu => cl328 p31 hu
    let p33 := fun hu => cl231 p28 hu
    let p34 := fun hu => cl145 a0 hu
    let p35 := fun hu => cl441 p26 hu p17 p4 p25 a2 p34
    let p36 := of_not_ne (fun hu => cl22 p35 hu p25)
    let p37 := fun hu => cl214 p36 hu
    let p38 := of_not_ne (fun hu => cl58 p33 p37 hu)
    let p39 := fun hu => cl287 p38 hu
    cl94 p14 p32 p39
  have cl464 : col 5 ≠ 2 → col 35 = 0 → col 2 ≠ 1 → col 30 = 1 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl238 hu a3
    let p1 := of_not_ne (fun hu => cl461 hu a4)
    let p2 := fun hu => cl255 hu p1
    let p3 := fun hu => cl438 hu p2 a0 a2
    let p4 := of_not_ne (fun hu => cl30 hu p0 p3)
    let p5 := fun hu => cl231 p4 hu
    let p6 := fun hu => cl276 hu a1
    let p7 := fun hu => cl144 a1 hu
    let p8 := fun hu => cl441 a2 hu p2 p6 a0 a3 p7
    let p9 := of_not_ne (fun hu => cl22 p8 hu a0)
    let p10 := fun hu => cl214 p9 hu
    let p11 := of_not_ne (fun hu => cl58 p5 p10 hu)
    let p12 := fun hu => cl234 p4 hu
    let p13 := fun hu => cl340 hu a3
    let p14 := of_not_ne (fun hu => cl440 a1 p12 hu p13)
    cl287 p11 p14
  have cl465 : col 1 = 0 → col 30 = 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl463 hu a0 a1 a2 a3
    let p1 := fun hu => cl429 hu a3
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl371 hu
    let p4 := fun hu => cl171 a0 hu
    let p5 := fun hu => cl378 hu
    let p6 := of_not_ne (fun hu => cl138 p4 p5 hu)
    let p7 := fun hu => cl359 hu p6
    let p8 := of_not_ne (fun hu => cl106 p3 hu p7)
    let p9 := fun hu => cl184 hu p8
    let p10 := of_not_ne (fun hu => cl464 hu p2 p9 a1 a3)
    let p11 := fun hu => cl176 hu p10
    let p12 := fun hu => cl349 hu p8
    let p13 := fun hu => cl448 hu p11 p12 a2
    let p14 := fun hu => cl218 p10 hu
    let p15 := fun hu => cl449 hu p13 p14 p11 p12
    cl462 p15 p13 a0 a1 a2 a3
  have cl466 : col 2 = 2 → col 35 = 0 → col 30 = 1 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl176 a0 hu
    let p1 := fun hu => cl13 hu a0
    cl464 p0 a1 p1 a2 a3
  have cl467 : col 35 = 0 → col 24 ≠ 1 → col 30 = 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl466 hu a0 a2 a4
    let p1 := fun hu => cl448 hu p0 a1 a3
    let p2 := fun hu => cl276 hu a0
    let p3 := of_not_ne (fun hu => cl437 hu p1 p2 a4)
    let p4 := fun hu => cl455 hu p1 p3 a1
    let p5 := of_not_ne (fun hu => cl464 p4 a0 hu a2 a4)
    let p6 := fun hu => cl181 p5 hu
    let p7 := fun hu => cl360 hu a0
    let p8 := of_not_ne (fun hu => cl110 p7 p1 hu)
    let p9 := fun hu => cl302 hu p8
    let p10 := of_not_ne (fun hu => cl66 hu p6 p9)
    let p11 := fun hu => cl297 p10 hu
    let p12 := fun hu => cl371 hu
    let p13 := fun hu => cl184 p5 hu
    let p14 := of_not_ne (fun hu => cl106 p12 p13 hu)
    let p15 := fun hu => cl350 hu p14
    cl98 p11 a1 p15
  have cl468 : col 2 = 1 → col 14 ≠ 0 → col 27 ≠ 1 → col 24 ≠ 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl181 a0 hu
    let p1 := of_not_ne (fun hu => cl443 a0 a1 hu a3 a4 a5)
    let p2 := fun hu => cl13 a0 hu
    let p3 := of_not_ne (fun hu => cl449 p1 a2 hu p2 a3)
    let p4 := fun hu => cl296 hu p3
    let p5 := of_not_ne (fun hu => cl66 hu p0 p4)
    let p6 := fun hu => cl371 hu
    let p7 := fun hu => cl184 a0 hu
    let p8 := of_not_ne (fun hu => cl106 p6 p7 hu)
    let p9 := fun hu => cl350 hu p8
    let p10 := of_not_ne (fun hu => cl98 hu a3 p9)
    cl297 p5 p10
  have cl469 : col 5 = 1 → col 19 ≠ 0 → col 14 ≠ 0 → col 6 = 0 → col 35 = 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl374 hu
    let p2 := fun hu => cl217 a0 hu
    let p3 := of_not_ne (fun hu => cl385 a3 p2 hu a5)
    let p4 := fun hu => cl258 p3 hu
    let p5 := fun hu => cl277 hu a4
    let p6 := of_not_ne (fun hu => cl50 p4 p5 hu)
    let p7 := fun hu => cl272 p6 hu
    let p8 := of_not_ne (fun hu => cl118 hu p1 p7)
    let p9 := fun hu => cl204 hu p8
    let p10 := fun hu => cl208 hu a4
    let p11 := of_not_ne (fun hu => cl18 p9 p10 hu)
    let p12 := fun hu => cl203 p11 hu
    let p13 := of_not_ne (fun hu => cl82 hu p0 p12)
    let p14 := fun hu => cl330 p13 hu
    let p15 := fun hu => cl200 p11 hu
    let p16 := of_not_ne (fun hu => cl78 a1 hu p15)
    let p17 := fun hu => cl328 p16 hu
    let p18 := fun hu => cl214 a0 hu
    let p19 := of_not_ne (fun hu => cl58 a2 p18 hu)
    let p20 := fun hu => cl287 p19 hu
    cl94 p14 p17 p20
  have cl470 : col 5 ≠ 2 → col 24 ≠ 1 → col 30 = 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl461 hu a4)
    let p1 := fun hu => cl192 hu p0
    let p2 := fun hu => cl197 hu a4
    let p3 := of_not_ne (fun hu => cl14 p1 hu p2)
    let p4 := fun hu => cl187 p3 hu
    let p5 := of_not_ne (fun hu => cl447 a0 hu a2 a1 a3 a4)
    let p6 := fun hu => cl44 hu p5
    let p7 := fun hu => cl230 hu p5
    let p8 := fun hu => cl238 hu a2
    let p9 := of_not_ne (fun hu => cl30 hu p8 p7)
    let p10 := fun hu => cl234 p9 hu
    let p11 := fun hu => cl231 p9 hu
    let p12 := fun hu => cl221 hu p5
    let p13 := of_not_ne (fun hu => cl26 hu p4 p12)
    let p14 := fun hu => cl467 hu a1 a2 a3 a4
    let p15 := fun hu => cl429 hu a4
    let p16 := of_not_ne (fun hu => cl142 p14 hu p15)
    let p17 := fun hu => cl284 hu a4
    let p18 := fun hu => cl469 hu p10 p11 p13 p16 p17
    let p19 := of_not_ne (fun hu => cl22 hu p18 a0)
    let p20 := fun hu => cl361 hu p16
    let p21 := fun hu => cl468 hu p11 p20 a1 a3 a4
    let p22 := of_not_ne (fun hu => cl435 p19 hu p21)
    let p23 := fun hu => cl61 hu p22
    let p24 := of_not_ne (fun hu => cl441 p21 p19 p6 hu a0 a2 p15)
    let p25 := fun hu => cl258 hu p24
    let p26 := fun hu => cl222 p13 hu
    let p27 := of_not_ne (fun hu => cl54 p26 hu p17)
    let p28 := fun hu => cl262 hu p27
    let p29 := of_not_ne (fun hu => cl46 p25 p28 hu)
    let p30 := fun hu => cl269 p29 hu
    let p31 := of_not_ne (fun hu => cl407 p4 p6 hu p7 p23 p17 p21 p30)
    let p32 := of_not_ne (fun hu => cl110 hu p20 p30)
    cl156 p31 p32
  have cl471 : col 24 ≠ 1 → col 30 = 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl461 hu a3)
    let p1 := fun hu => cl255 hu p0
    let p2 := of_not_ne (fun hu => cl470 hu a0 a1 a2 a3)
    let p3 := fun hu => cl212 p2 hu
    let p4 := of_not_ne (fun hu => cl42 p1 hu p3)
    let p5 := fun hu => cl24 hu p2
    let p6 := fun hu => cl467 hu a0 a1 a2 a3
    let p7 := fun hu => cl429 hu a3
    let p8 := of_not_ne (fun hu => cl142 p6 hu p7)
    let p9 := fun hu => cl361 hu p8
    let p10 := fun hu => cl218 p2 hu
    let p11 := fun hu => cl176 hu p2
    let p12 := fun hu => cl449 hu p9 p10 p11 a0
    let p13 := of_not_ne (fun hu => cl437 p12 p9 hu a3)
    let p14 := fun hu => cl446 p13 hu p7
    let p15 := of_not_ne (fun hu => cl382 p4 p5 p14 hu)
    let p16 := of_not_ne (fun hu => cl406 p15 p14 hu)
    let p17 := fun hu => cl270 p13 hu
    let p18 := fun hu => cl374 hu
    let p19 := of_not_ne (fun hu => cl118 p17 p18 hu)
    cl206 p16 p19
  have cl472 : col 30 = 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl471 hu a0 a1 a2)
    let p1 := fun hu => cl154 hu p0
    let p2 := of_not_ne (fun hu => cl2 hu p1 a1)
    let p3 := fun hu => cl159 p2 hu
    let p4 := fun hu => cl364 hu a0
    let p5 := fun hu => cl465 hu a0 a1 a2
    let p6 := fun hu => cl163 hu p0
    let p7 := of_not_ne (fun hu => cl6 p5 p6 hu)
    let p8 := fun hu => cl167 p7 hu
    cl114 p3 p4 p8
  have cl473 : col 24 = 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl371 hu
    let p1 := fun hu => cl349 a0 hu
    let p2 := of_not_ne (fun hu => cl106 p0 p1 hu)
    let p3 := fun hu => cl185 hu p2
    let p4 := of_not_ne (fun hu => cl461 hu a2)
    let p5 := fun hu => cl255 hu p4
    let p6 := fun hu => cl298 hu a0
    let p7 := fun hu => cl192 hu p4
    let p8 := fun hu => cl197 hu a2
    let p9 := of_not_ne (fun hu => cl14 p7 hu p8)
    let p10 := fun hu => cl187 p9 hu
    let p11 := fun hu => cl336 p4 hu
    let p12 := fun hu => cl472 hu a1 a2
    let p13 := of_not_ne (fun hu => cl122 p11 p12 hu)
    let p14 := fun hu => cl239 hu p13
    let p15 := of_not_ne (fun hu => cl423 p3 p5 p6 p10 p14 hu)
    let p16 := fun hu => cl232 hu p15
    let p17 := of_not_ne (fun hu => cl30 hu p16 p14)
    let p18 := fun hu => cl234 p17 hu
    let p19 := fun hu => cl154 hu a0
    let p20 := of_not_ne (fun hu => cl2 hu p19 a1)
    let p21 := fun hu => cl159 p20 hu
    let p22 := of_not_ne (fun hu => cl460 p13 hu a1 p21)
    let p23 := fun hu => cl325 hu p22
    let p24 := of_not_ne (fun hu => cl406 p15 p14 hu)
    let p25 := fun hu => cl200 p24 hu
    cl78 p18 p23 p25
  have cl474 : col 0 = 0 → col 24 ≠ 1 → col 28 ≠ 2 → col 25 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl159 a0 hu
    let p1 := of_not_ne (fun hu => cl114 p0 hu a2)
    let p2 := fun hu => cl166 hu p1
    let p3 := fun hu => cl153 a0 hu
    let p4 := of_not_ne (fun hu => cl98 p3 a1 hu)
    let p5 := fun hu => cl164 hu p4
    let p6 := of_not_ne (fun hu => cl6 hu p2 p5)
    let p7 := fun hu => cl168 p6 hu
    let p8 := fun hu => cl377 hu
    let p9 := fun hu => cl352 hu p1
    let p10 := of_not_ne (fun hu => cl102 a3 p9 hu)
    let p11 := fun hu => cl356 p10 hu
    cl134 p7 p8 p11
  have cl475 : col 14 = 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl370 hu
    let p1 := fun hu => cl250 hu a0
    let p2 := of_not_ne (fun hu => cl38 p0 p1 hu)
    let p3 := fun hu => cl179 hu p2
    let p4 := fun hu => cl473 hu a1 a2
    let p5 := fun hu => cl448 hu p3 p4 a1
    let p6 := fun hu => cl59 hu a0
    let p7 := fun hu => cl468 hu p6 p5 p4 a1 a2
    let p8 := of_not_ne (fun hu => cl10 hu p7 p3)
    let p9 := fun hu => cl174 p8 hu
    let p10 := fun hu => cl214 hu a0
    let p11 := of_not_ne (fun hu => cl22 p9 p10 hu)
    let p12 := fun hu => cl218 p11 hu
    let p13 := fun hu => cl449 hu p5 p12 p3 p4
    let p14 := fun hu => cl232 hu a0
    let p15 := fun hu => cl212 p11 hu
    let p16 := of_not_ne (fun hu => cl461 hu a2)
    let p17 := fun hu => cl336 p16 hu
    let p18 := fun hu => cl472 hu a1 a2
    let p19 := of_not_ne (fun hu => cl122 p17 p18 hu)
    let p20 := fun hu => cl365 hu p19
    let p21 := fun hu => cl333 p16 hu
    let p22 := fun hu => cl474 hu p4 p20 p21
    let p23 := fun hu => cl452 hu p14 p15 p22 a2
    cl437 p13 p5 p23 a2
  have cl476 : col 4 = 2 → col 14 ≠ 1 → col 19 ≠ 0 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl200 a0 hu
    let p1 := of_not_ne (fun hu => cl78 a2 hu p0)
    let p2 := fun hu => cl235 hu p1
    let p3 := of_not_ne (fun hu => cl30 hu p2 a3)
    let p4 := fun hu => cl231 p3 hu
    let p5 := fun hu => cl373 hu
    let p6 := fun hu => cl203 a0 hu
    let p7 := of_not_ne (fun hu => cl82 hu p5 p6)
    let p8 := fun hu => cl330 p7 hu
    let p9 := fun hu => cl328 p1 hu
    let p10 := of_not_ne (fun hu => cl94 p8 p9 hu)
    let p11 := fun hu => cl287 hu p10
    cl58 p4 a1 p11
  have cl477 : col 18 ≠ 1 → col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl461 hu a2)
    let p1 := fun hu => cl255 hu p0
    let p2 := fun hu => cl192 hu p0
    let p3 := fun hu => cl197 hu a2
    let p4 := of_not_ne (fun hu => cl14 p2 hu p3)
    let p5 := fun hu => cl187 p4 hu
    let p6 := fun hu => cl473 hu a1 a2
    let p7 := fun hu => cl336 p0 hu
    let p8 := fun hu => cl472 hu a1 a2
    let p9 := of_not_ne (fun hu => cl122 p7 p8 hu)
    let p10 := fun hu => cl365 hu p9
    let p11 := fun hu => cl333 p0 hu
    let p12 := fun hu => cl474 hu p6 p10 p11
    let p13 := of_not_ne (fun hu => cl2 p12 hu a1)
    let p14 := fun hu => cl151 p13 hu
    let p15 := fun hu => cl341 hu p9
    let p16 := of_not_ne (fun hu => cl90 hu p14 p15)
    let p17 := fun hu => cl342 p16 hu
    let p18 := fun hu => cl429 hu a2
    let p19 := of_not_ne (fun hu => cl142 p17 hu p18)
    let p20 := fun hu => cl277 hu p19
    let p21 := fun hu => cl208 hu p19
    let p22 := fun hu => cl475 hu a1 a2
    let p23 := fun hu => cl324 hu p16
    let p24 := fun hu => cl239 hu p9
    let p25 := fun hu => cl476 hu p22 p23 p24
    let p26 := of_not_ne (fun hu => cl18 hu p21 p25)
    let p27 := fun hu => cl204 p26 hu
    let p28 := fun hu => cl374 hu
    let p29 := of_not_ne (fun hu => cl118 p27 p28 hu)
    let p30 := fun hu => cl272 hu p29
    let p31 := of_not_ne (fun hu => cl50 hu p20 p30)
    let p32 := fun hu => cl258 hu p31
    let p33 := fun hu => cl284 hu a2
    let p34 := of_not_ne (fun hu => cl444 a0 hu p5 p32 p33)
    let p35 := fun hu => cl216 hu p34
    let p36 := fun hu => cl382 hu p35 p24 p22
    let p37 := fun hu => cl385 hu a0 p32 p33
    let p38 := of_not_ne (fun hu => cl26 p37 p5 hu)
    let p39 := fun hu => cl221 p38 hu
    cl42 p1 p36 p39
  have cl478 : col 0 ≠ 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl473 hu a0 a1
    let p1 := of_not_ne (fun hu => cl461 hu a1)
    let p2 := fun hu => cl336 p1 hu
    let p3 := fun hu => cl472 hu a0 a1
    let p4 := of_not_ne (fun hu => cl122 p2 p3 hu)
    let p5 := fun hu => cl365 hu p4
    let p6 := fun hu => cl333 p1 hu
    let p7 := fun hu => cl474 hu p0 p5 p6
    let p8 := of_not_ne (fun hu => cl2 p7 hu a0)
    let p9 := fun hu => cl151 p8 hu
    let p10 := fun hu => cl341 hu p4
    let p11 := of_not_ne (fun hu => cl90 hu p9 p10)
    let p12 := fun hu => cl342 p11 hu
    let p13 := fun hu => cl429 hu a1
    let p14 := of_not_ne (fun hu => cl142 p12 hu p13)
    let p15 := fun hu => cl208 hu p14
    let p16 := fun hu => cl475 hu a0 a1
    let p17 := fun hu => cl324 hu p11
    let p18 := fun hu => cl239 hu p4
    let p19 := fun hu => cl476 hu p16 p17 p18
    let p20 := of_not_ne (fun hu => cl18 hu p15 p19)
    let p21 := fun hu => cl204 p20 hu
    let p22 := fun hu => cl374 hu
    let p23 := of_not_ne (fun hu => cl477 hu a0 a1)
    let p24 := fun hu => cl265 hu p23
    let p25 := fun hu => cl226 hu p23
    let p26 := fun hu => cl255 hu p1
    let p27 := fun hu => cl284 hu a1
    let p28 := fun hu => cl295 hu p23
    let p29 := of_not_ne (fun hu => cl423 hu p26 p28 p25 p18 p16)
    let p30 := fun hu => cl13 hu p29
    let p31 := of_not_ne (fun hu => cl407 p25 p26 p7 p18 p16 p27 p30 hu)
    let p32 := fun hu => cl269 hu p31
    let p33 := of_not_ne (fun hu => cl46 hu p24 p32)
    let p34 := fun hu => cl258 p33 hu
    let p35 := fun hu => cl277 hu p14
    let p36 := of_not_ne (fun hu => cl50 p34 p35 hu)
    let p37 := fun hu => cl272 p36 hu
    cl118 p21 p22 p37
  have cl479 : col 14 ≠ 1 → col 7 ≠ 2 → col 27 ≠ 2 → col 0 ≠ 0 → col 10 ≠ 0 → col 13 ≠ 2 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl407 a6 a4 a3 a1 a0 a5 hu a2)
    let p1 := fun hu => cl13 p0 hu
    let p2 := fun hu => cl181 p0 hu
    cl423 p1 a4 p2 a6 a1 a0
  have cl480 : col 7 ≠ 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl478 hu a1)
    let p1 := fun hu => cl158 p0 hu
    let p2 := fun hu => cl4 hu p0
    let p3 := of_not_ne (fun hu => cl461 hu a1)
    let p4 := fun hu => cl255 hu p3
    let p5 := fun hu => cl284 hu a1
    let p6 := fun hu => cl192 hu p3
    let p7 := fun hu => cl197 hu a1
    let p8 := of_not_ne (fun hu => cl14 p6 hu p7)
    let p9 := fun hu => cl187 p8 hu
    let p10 := of_not_ne (fun hu => cl479 hu a0 p1 p2 p4 p5 p9)
    let p11 := fun hu => cl232 hu p10
    let p12 := of_not_ne (fun hu => cl30 hu p11 a0)
    let p13 := fun hu => cl234 p12 hu
    let p14 := of_not_ne (fun hu => cl406 p10 a0 hu)
    let p15 := fun hu => cl200 p14 hu
    let p16 := of_not_ne (fun hu => cl78 p13 hu p15)
    let p17 := fun hu => cl325 p16 hu
    let p18 := fun hu => cl429 hu a1
    let p19 := fun hu => cl453 hu p17 p2 p18
    let p20 := of_not_ne (fun hu => cl110 hu p19 p1)
    let p21 := fun hu => cl267 hu p20
    let p22 := fun hu => cl374 hu
    let p23 := fun hu => cl206 p14 hu
    let p24 := of_not_ne (fun hu => cl118 hu p22 p23)
    let p25 := fun hu => cl270 hu p24
    cl437 p21 p19 p25 a1
  have cl481 : col 36 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl461 hu a0)
    let p1 := fun hu => cl336 p0 hu
    let p2 := of_not_ne (fun hu => cl480 hu a0)
    let p3 := fun hu => cl239 p2 hu
    let p4 := of_not_ne (fun hu => cl122 p1 hu p3)
    let p5 := fun hu => cl340 hu p4
    let p6 := of_not_ne (fun hu => cl478 hu a0)
    let p7 := fun hu => cl4 hu p6
    let p8 := fun hu => cl429 hu a0
    let p9 := fun hu => cl453 hu p5 p7 p8
    let p10 := fun hu => cl158 p6 hu
    let p11 := of_not_ne (fun hu => cl110 hu p9 p10)
    let p12 := fun hu => cl267 hu p11
    let p13 := fun hu => cl446 hu p2 p8
    cl437 p12 p9 p13 a0
  have cl482 : col 36 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl379 hu
    let p1 := fun hu => cl481 hu
    cl146 a0 p0 p1
  have cl483 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl195 a0 hu
    cl482 p0
  have cl484 : col 13 = 0 → False := fun a0 =>
    let p0 := fun hu => cl282 a0 hu
    cl482 p0
  have cl485 : col 22 = 1 → col 28 ≠ 2 → col 0 ≠ 0 → col 21 ≠ 1 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl340 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a4)
    let p2 := fun hu => cl336 hu p1
    let p3 := fun hu => cl363 hu p1
    let p4 := fun hu => cl378 hu
    let p5 := fun hu => cl387 a0 a2 a4 hu
    let p6 := of_not_ne (fun hu => cl138 hu p4 p5)
    let p7 := fun hu => cl171 hu p6
    let p8 := of_not_ne (fun hu => cl427 a1 p2 p3 p7 hu)
    let p9 := of_not_ne (fun hu => cl86 p2 a3 hu)
    cl194 p8 p9
  have cl486 : col 27 = 1 → col 0 ≠ 0 → col 21 ≠ 1 → col 7 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl157 hu a0
    let p1 := of_not_ne (fun hu => cl2 a1 p0 hu)
    let p2 := fun hu => cl161 p1 hu
    let p3 := fun hu => cl239 a3 hu
    let p4 := fun hu => cl485 hu p2 a1 a2 p3
    let p5 := fun hu => cl152 p1 hu
    let p6 := of_not_ne (fun hu => cl90 hu p4 p5)
    let p7 := fun hu => cl324 hu p6
    let p8 := of_not_ne (fun hu => cl416 a3 p7 hu)
    let p9 := of_not_ne (fun hu => cl453 a0 p4 a1 hu)
    cl209 p8 p9
  have cl487 : col 35 = 2 → col 22 ≠ 1 → col 7 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl209 hu a0
    let p1 := of_not_ne (fun hu => cl416 a2 hu p0)
    let p2 := fun hu => cl344 hu a0
    let p3 := of_not_ne (fun hu => cl90 hu a1 p2)
    cl324 p1 p3
  have cl488 : col 35 ≠ 2 → col 12 ≠ 2 → col 35 ≠ 0 → col 7 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl446 hu a3 a0
    let p1 := of_not_ne (fun hu => cl142 a2 hu a0)
    let p2 := fun hu => cl277 hu p1
    cl50 p0 p2 a1
  have cl489 : col 22 = 1 → col 0 ≠ 0 → col 21 ≠ 1 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl151 hu a0
    let p1 := of_not_ne (fun hu => cl2 a1 p0 hu)
    let p2 := of_not_ne (fun hu => cl485 a0 hu a1 a2 a3)
    cl161 p1 p2
  have cl490 : col 0 = 2 → col 22 ≠ 1 → col 27 ≠ 1 → col 13 ≠ 2 → col 7 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl487 hu a1 a4
    let p1 := fun hu => cl158 a0 hu
    let p2 := of_not_ne (fun hu => cl110 hu a2 p1)
    let p3 := fun hu => cl267 hu p2
    let p4 := fun hu => cl430 hu p3 a3
    let p5 := fun hu => cl152 a0 hu
    let p6 := of_not_ne (fun hu => cl90 hu a1 p5)
    let p7 := fun hu => cl342 p6 hu
    cl488 p0 p4 p7 a4
  have cl491 : col 27 = 0 → col 35 ≠ 2 → col 13 ≠ 2 → col 7 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl267 hu a0
    let p1 := fun hu => cl430 hu p0 a2
    let p2 := fun hu => cl360 a0 hu
    cl488 a1 p1 p2 a3
  have cl492 : col 0 ≠ 0 → col 13 ≠ 2 → col 10 ≠ 0 → col 7 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl230 a3 hu
    let p1 := of_not_ne (fun hu => cl42 a2 hu p0)
    let p2 := fun hu => cl211 hu p1
    let p3 := fun hu => cl256 p1 hu
    let p4 := fun hu => cl486 hu a0 p3 a3
    let p5 := fun hu => cl484 hu
    let p6 := of_not_ne (fun hu => cl54 p5 hu a1)
    let p7 := fun hu => cl262 hu p6
    let p8 := fun hu => cl239 a3 hu
    let p9 := fun hu => cl489 hu a0 p3 p8
    let p10 := fun hu => cl487 hu p9 a3
    let p11 := fun hu => cl491 hu p10 a1 a3
    let p12 := of_not_ne (fun hu => cl110 p11 p4 hu)
    let p13 := fun hu => cl269 hu p12
    let p14 := of_not_ne (fun hu => cl46 hu p7 p13)
    let p15 := fun hu => cl490 hu p9 p4 a1 a3
    let p16 := of_not_ne (fun hu => cl2 a0 hu p15)
    let p17 := fun hu => cl154 p16 hu
    let p18 := fun hu => cl455 hu p4 p14 p17
    let p19 := of_not_ne (fun hu => cl22 hu p2 p18)
    let p20 := fun hu => cl233 a3 hu
    let p21 := of_not_ne (fun hu => cl435 p19 p20 hu)
    let p22 := fun hu => cl181 p21 hu
    let p23 := fun hu => cl302 hu p12
    let p24 := of_not_ne (fun hu => cl66 hu p22 p23)
    let p25 := fun hu => cl297 p24 hu
    let p26 := fun hu => cl371 hu
    let p27 := fun hu => cl184 p21 hu
    let p28 := of_not_ne (fun hu => cl106 p26 p27 hu)
    let p29 := fun hu => cl350 hu p28
    cl98 p25 p17 p29
  have cl493 : col 26 = 2 → col 0 = 0 → col 21 ≠ 1 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl378 hu
    let p1 := fun hu => cl359 a0 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl171 hu p2
    let p4 := fun hu => cl153 a1 hu
    let p5 := fun hu => cl350 hu a0
    let p6 := of_not_ne (fun hu => cl98 p4 hu p5)
    let p7 := fun hu => cl163 hu p6
    let p8 := of_not_ne (fun hu => cl6 p3 p7 hu)
    let p9 := fun hu => cl167 p8 hu
    let p10 := fun hu => cl159 a1 hu
    let p11 := of_not_ne (fun hu => cl419 p9 hu p10 p3)
    let p12 := fun hu => cl335 hu p11
    let p13 := of_not_ne (fun hu => cl86 hu a2 p12)
    let p14 := of_not_ne (fun hu => cl114 p10 hu p9)
    let p15 := fun hu => cl364 p14 hu
    let p16 := of_not_ne (fun hu => cl122 hu p15 a3)
    cl336 p13 p16
  have cl494 : col 13 ≠ 2 → col 10 ≠ 0 → col 2 ≠ 2 → col 7 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl371 hu
    let p1 := of_not_ne (fun hu => cl492 hu a0 a1 a3)
    let p2 := fun hu => cl230 a3 hu
    let p3 := of_not_ne (fun hu => cl42 a1 hu p2)
    let p4 := fun hu => cl256 p3 hu
    let p5 := fun hu => cl239 a3 hu
    let p6 := fun hu => cl493 hu p1 p4 p5
    let p7 := of_not_ne (fun hu => cl106 p0 hu p6)
    let p8 := fun hu => cl184 hu p7
    let p9 := of_not_ne (fun hu => cl438 a3 a1 hu p8)
    let p10 := fun hu => cl349 hu p7
    let p11 := fun hu => cl4 p1 hu
    let p12 := fun hu => cl448 hu a2 p10 p11
    let p13 := fun hu => cl455 p9 p12 hu p10
    let p14 := fun hu => cl484 hu
    let p15 := of_not_ne (fun hu => cl54 p14 hu a0)
    let p16 := fun hu => cl262 hu p15
    let p17 := of_not_ne (fun hu => cl46 p13 p16 hu)
    let p18 := fun hu => cl156 p1 hu
    let p19 := of_not_ne (fun hu => cl110 p18 p12 hu)
    cl269 p17 p19
  have cl495 : col 0 = 0 → col 10 ≠ 0 → col 2 ≠ 2 → col 7 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl230 a3 hu
    let p1 := of_not_ne (fun hu => cl42 a1 hu p0)
    let p2 := fun hu => cl220 hu p1
    let p3 := of_not_ne (fun hu => cl494 hu a1 a2 a3)
    let p4 := fun hu => cl224 hu p3
    let p5 := of_not_ne (fun hu => cl26 hu p2 p4)
    let p6 := fun hu => cl225 p5 hu
    let p7 := fun hu => cl371 hu
    let p8 := fun hu => cl256 p1 hu
    let p9 := fun hu => cl239 a3 hu
    let p10 := fun hu => cl493 hu a0 p8 p9
    let p11 := of_not_ne (fun hu => cl106 p7 hu p10)
    let p12 := fun hu => cl184 hu p11
    let p13 := of_not_ne (fun hu => cl438 a3 a1 hu p12)
    let p14 := fun hu => cl349 hu p11
    let p15 := fun hu => cl4 a0 hu
    let p16 := fun hu => cl448 hu a2 p14 p15
    let p17 := fun hu => cl455 p13 p16 hu p14
    let p18 := fun hu => cl263 hu p3
    let p19 := of_not_ne (fun hu => cl46 p17 hu p18)
    let p20 := fun hu => cl265 p19 hu
    let p21 := fun hu => cl218 p13 hu
    cl74 p6 p20 p21
  have cl497 : col 2 ≠ 1 → col 10 ≠ 0 → col 2 ≠ 2 → col 7 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl230 a3 hu
    let p1 := of_not_ne (fun hu => cl42 a1 hu p0)
    let p2 := fun hu => cl220 hu p1
    let p3 := of_not_ne (fun hu => cl494 hu a1 a2 a3)
    let p4 := fun hu => cl224 hu p3
    let p5 := of_not_ne (fun hu => cl26 hu p2 p4)
    let p6 := fun hu => cl225 p5 hu
    let p7 := of_not_ne (fun hu => cl438 a3 a1 hu a0)
    let p8 := fun hu => cl218 p7 hu
    let p9 := of_not_ne (fun hu => cl74 p6 hu p8)
    let p10 := fun hu => cl265 hu p9
    let p11 := fun hu => cl263 hu p3
    let p12 := of_not_ne (fun hu => cl46 hu p10 p11)
    let p13 := fun hu => cl267 p12 hu
    let p14 := fun hu => cl495 hu a1 a2 a3
    let p15 := fun hu => cl256 p1 hu
    let p16 := fun hu => cl486 hu p14 p15 a3
    let p17 := of_not_ne (fun hu => cl10 hu a0 a2)
    let p18 := fun hu => cl180 p17 hu
    let p19 := fun hu => cl295 hu p9
    let p20 := of_not_ne (fun hu => cl66 p18 p19 hu)
    let p21 := fun hu => cl302 p20 hu
    cl110 p13 p16 p21
  have cl498 : col 5 = 2 → col 27 ≠ 1 → col 0 ≠ 0 → col 18 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl218 a0 hu
    let p1 := of_not_ne (fun hu => cl74 a3 hu p0)
    let p2 := fun hu => cl265 hu p1
    let p3 := of_not_ne (fun hu => cl46 hu p2 a4)
    let p4 := fun hu => cl176 hu a0
    let p5 := of_not_ne (fun hu => cl449 p3 a1 p0 p4 hu)
    let p6 := fun hu => cl154 hu p5
    let p7 := fun hu => cl267 p3 hu
    let p8 := of_not_ne (fun hu => cl110 p7 a1 hu)
    let p9 := fun hu => cl158 hu p8
    cl2 a2 p6 p9
  have cl499 : col 18 = 1 → col 27 ≠ 1 → col 0 ≠ 0 → col 11 ≠ 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl265 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu p0 a3)
    let p2 := fun hu => cl77 a0 hu
    let p3 := of_not_ne (fun hu => cl449 p1 a1 p2 a4 hu)
    let p4 := fun hu => cl154 hu p3
    let p5 := fun hu => cl267 p1 hu
    let p6 := of_not_ne (fun hu => cl110 p5 a1 hu)
    let p7 := fun hu => cl158 hu p6
    cl2 a2 p4 p7
  have cl500 : col 10 ≠ 0 → col 2 ≠ 2 → col 7 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl495 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl497 hu a0 a1 a2)
    let p2 := fun hu => cl181 p1 hu
    let p3 := fun hu => cl230 a2 hu
    let p4 := of_not_ne (fun hu => cl42 a0 hu p3)
    let p5 := fun hu => cl220 hu p4
    let p6 := of_not_ne (fun hu => cl494 hu a0 a1 a2)
    let p7 := fun hu => cl224 hu p6
    let p8 := of_not_ne (fun hu => cl26 hu p5 p7)
    let p9 := fun hu => cl225 p8 hu
    let p10 := fun hu => cl256 p4 hu
    let p11 := fun hu => cl486 hu p0 p10 a2
    let p12 := fun hu => cl263 hu p6
    let p13 := fun hu => cl499 hu p11 p0 p12 a1
    let p14 := of_not_ne (fun hu => cl74 p9 p13 hu)
    let p15 := fun hu => cl296 hu p14
    let p16 := of_not_ne (fun hu => cl66 hu p2 p15)
    let p17 := fun hu => cl297 p16 hu
    let p18 := fun hu => cl371 hu
    let p19 := fun hu => cl184 p1 hu
    let p20 := of_not_ne (fun hu => cl106 p18 p19 hu)
    let p21 := fun hu => cl350 hu p20
    let p22 := of_not_ne (fun hu => cl98 p17 hu p21)
    let p23 := fun hu => cl154 hu p22
    let p24 := fun hu => cl300 p16 hu
    let p25 := of_not_ne (fun hu => cl110 p24 p11 hu)
    let p26 := fun hu => cl158 hu p25
    cl2 p0 p23 p26
  have cl501 : col 27 = 2 → col 0 ≠ 1 → col 28 ≠ 2 → col 25 ≠ 0 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl158 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a1 p0)
    let p2 := fun hu => cl302 hu a0
    let p3 := of_not_ne (fun hu => cl66 a4 hu p2)
    let p4 := fun hu => cl298 p3 hu
    cl474 p1 p4 a2 a3
  have cl502 : col 11 = 1 → col 27 ≠ 1 → col 16 ≠ 0 → col 10 = 0 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl255 a3 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl219 hu a3
    let p3 := fun hu => cl484 hu
    let p4 := fun hu => cl262 a0 hu
    let p5 := of_not_ne (fun hu => cl54 p3 p4 hu)
    let p6 := fun hu => cl224 hu p5
    let p7 := of_not_ne (fun hu => cl26 p2 hu p6)
    let p8 := fun hu => cl187 hu p7
    let p9 := of_not_ne (fun hu => cl14 p1 p8 hu)
    let p10 := fun hu => cl194 p9 hu
    let p11 := of_not_ne (fun hu => cl86 p0 hu p10)
    let p12 := fun hu => cl337 p11 hu
    let p13 := of_not_ne (fun hu => cl122 hu p12 a4)
    let p14 := fun hu => cl339 hu p13
    let p15 := fun hu => cl363 hu p13
    let p16 := fun hu => cl372 hu
    let p17 := fun hu => cl191 p9 hu
    let p18 := of_not_ne (fun hu => cl62 hu p16 p17)
    let p19 := fun hu => cl291 p18 hu
    let p20 := fun hu => cl334 p11 hu
    let p21 := of_not_ne (fun hu => cl102 p19 p20 hu)
    let p22 := fun hu => cl353 p21 hu
    let p23 := of_not_ne (fun hu => cl114 p15 hu p22)
    let p24 := fun hu => cl160 hu p23
    let p25 := fun hu => cl501 hu p24 p22 p19 a2
    let p26 := of_not_ne (fun hu => cl110 hu a1 p25)
    let p27 := fun hu => cl360 p26 hu
    let p28 := fun hu => cl375 hu
    let p29 := fun hu => cl281 p5 hu
    let p30 := of_not_ne (fun hu => cl126 hu p28 p29)
    let p31 := fun hu => cl273 hu p30
    let p32 := fun hu => cl259 a0 hu
    let p33 := of_not_ne (fun hu => cl50 p31 p32 hu)
    let p34 := fun hu => cl278 p33 hu
    let p35 := of_not_ne (fun hu => cl142 p27 hu p34)
    let p36 := fun hu => cl343 hu p35
    let p37 := fun hu => cl156 hu p26
    let p38 := of_not_ne (fun hu => cl2 p37 p24 hu)
    let p39 := fun hu => cl152 p38 hu
    cl90 p14 p36 p39
  have cl503 : col 27 ≠ 1 → col 18 = 0 → col 10 = 0 → col 7 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl219 hu a2
    let p2 := fun hu => cl484 hu
    let p3 := fun hu => cl264 hu a1
    let p4 := fun hu => cl294 hu a1
    let p5 := fun hu => cl239 a3 hu
    let p6 := fun hu => cl502 hu a0 p4 a2 p5
    let p7 := of_not_ne (fun hu => cl46 p3 p6 hu)
    let p8 := fun hu => cl263 p7 hu
    let p9 := of_not_ne (fun hu => cl54 p2 hu p8)
    let p10 := fun hu => cl223 hu p9
    let p11 := of_not_ne (fun hu => cl26 p1 p10 hu)
    let p12 := fun hu => cl188 hu p11
    let p13 := of_not_ne (fun hu => cl14 p0 hu p12)
    let p14 := fun hu => cl260 p7 hu
    let p15 := fun hu => cl269 p7 hu
    let p16 := of_not_ne (fun hu => cl110 hu a0 p15)
    let p17 := fun hu => cl360 p16 hu
    let p18 := of_not_ne (fun hu => cl488 hu p14 p17 a3)
    let p19 := of_not_ne (fun hu => cl487 p18 hu a3)
    let p20 := fun hu => cl156 hu p16
    let p21 := of_not_ne (fun hu => cl489 p19 p20 hu p5)
    cl193 p13 p21
  have cl504 : col 18 = 0 → col 2 ≠ 2 → col 7 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl371 hu
    let p1 := of_not_ne (fun hu => cl500 hu a1 a2)
    let p2 := of_not_ne (fun hu => cl503 hu a0 p1 a2)
    let p3 := fun hu => cl483 hu
    let p4 := fun hu => cl225 hu a0
    let p5 := fun hu => cl484 hu
    let p6 := fun hu => cl264 hu a0
    let p7 := fun hu => cl268 hu p2
    let p8 := of_not_ne (fun hu => cl46 p6 p7 hu)
    let p9 := fun hu => cl263 p8 hu
    let p10 := of_not_ne (fun hu => cl54 p5 hu p9)
    let p11 := fun hu => cl223 hu p10
    let p12 := of_not_ne (fun hu => cl26 p4 p11 hu)
    let p13 := fun hu => cl188 hu p12
    let p14 := of_not_ne (fun hu => cl14 p3 hu p13)
    let p15 := fun hu => cl193 p14 hu
    let p16 := of_not_ne (fun hu => cl486 p2 hu p15 a2)
    let p17 := fun hu => cl239 a2 hu
    let p18 := fun hu => cl493 hu p16 p15 p17
    let p19 := of_not_ne (fun hu => cl106 p0 hu p18)
    let p20 := fun hu => cl301 hu p2
    let p21 := fun hu => cl153 p16 hu
    cl426 p19 a1 p20 p21
  have cl505 : col 0 = 0 → col 21 ≠ 1 → col 16 ≠ 1 → col 2 ≠ 2 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl371 hu
    let p1 := fun hu => cl153 a0 hu
    let p2 := fun hu => cl426 hu a3 a2 p1
    let p3 := fun hu => cl493 hu a0 a1 a4
    cl106 p0 p2 p3
  have cl506 : col 14 = 1 → col 7 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl370 hu
    let p2 := fun hu => cl250 hu a0
    let p3 := of_not_ne (fun hu => cl38 p1 p2 hu)
    let p4 := fun hu => cl179 hu p3
    let p5 := of_not_ne (fun hu => cl500 hu p4 a1)
    let p6 := fun hu => cl219 hu p5
    let p7 := fun hu => cl504 hu p4 a1
    let p8 := fun hu => cl210 hu p5
    let p9 := fun hu => cl214 hu a0
    let p10 := of_not_ne (fun hu => cl22 p8 p9 hu)
    let p11 := fun hu => cl218 p10 hu
    let p12 := of_not_ne (fun hu => cl74 p7 hu p11)
    let p13 := fun hu => cl226 hu p12
    let p14 := of_not_ne (fun hu => cl26 p6 p13 hu)
    let p15 := fun hu => cl188 hu p14
    let p16 := of_not_ne (fun hu => cl14 p0 hu p15)
    let p17 := fun hu => cl193 p16 hu
    let p18 := fun hu => cl295 hu p12
    let p19 := fun hu => cl239 a1 hu
    let p20 := fun hu => cl505 hu p17 p18 p4 p19
    let p21 := fun hu => cl489 hu p20 p17 p19
    let p22 := fun hu => cl487 hu p21 a1
    let p23 := fun hu => cl224 p14 hu
    let p24 := fun hu => cl491 hu p22 p23 a1
    let p25 := fun hu => cl486 hu p20 p17 a1
    let p26 := of_not_ne (fun hu => cl498 p10 p25 p20 p7 hu)
    let p27 := fun hu => cl269 p26 hu
    cl110 p24 p25 p27
  have cl507 : col 21 ≠ 1 → col 2 ≠ 2 → col 0 ≠ 0 → col 27 ≠ 1 → col 7 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl500 hu a1 a4)
    let p1 := fun hu => cl503 a3 hu p0 a4
    let p2 := fun hu => cl484 hu
    let p3 := fun hu => cl219 hu p0
    let p4 := fun hu => cl483 hu
    let p5 := fun hu => cl255 p0 hu
    let p6 := of_not_ne (fun hu => cl86 p5 a0 hu)
    let p7 := fun hu => cl194 hu p6
    let p8 := of_not_ne (fun hu => cl14 p4 hu p7)
    let p9 := fun hu => cl187 p8 hu
    let p10 := of_not_ne (fun hu => cl26 p3 p9 hu)
    let p11 := fun hu => cl224 p10 hu
    let p12 := of_not_ne (fun hu => cl54 p2 hu p11)
    let p13 := fun hu => cl262 hu p12
    let p14 := of_not_ne (fun hu => cl392 p0 hu p1 p13 p11)
    let p15 := fun hu => cl239 a4 hu
    let p16 := fun hu => cl489 hu a2 a0 p15
    let p17 := fun hu => cl487 hu p16 a4
    let p18 := fun hu => cl491 hu p17 p11 a4
    let p19 := of_not_ne (fun hu => cl110 p18 a3 hu)
    let p20 := fun hu => cl269 hu p19
    cl498 p14 a3 a2 p1 p20
  have cl508 : col 2 ≠ 2 → col 0 ≠ 0 → col 27 ≠ 1 → col 7 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl500 hu a0 a3)
    let p1 := fun hu => cl210 hu p0
    let p2 := fun hu => cl503 a2 hu p0 a3
    let p3 := fun hu => cl219 hu p0
    let p4 := fun hu => cl483 hu
    let p5 := of_not_ne (fun hu => cl507 hu a0 a1 a2 a3)
    let p6 := fun hu => cl193 hu p5
    let p7 := of_not_ne (fun hu => cl14 p4 p6 hu)
    let p8 := fun hu => cl188 p7 hu
    let p9 := of_not_ne (fun hu => cl26 p3 hu p8)
    let p10 := fun hu => cl226 p9 hu
    let p11 := of_not_ne (fun hu => cl74 p2 p10 hu)
    let p12 := fun hu => cl218 hu p11
    let p13 := of_not_ne (fun hu => cl22 p1 hu p12)
    let p14 := fun hu => cl175 hu p13
    let p15 := of_not_ne (fun hu => cl10 hu p14 a0)
    let p16 := fun hu => cl180 p15 hu
    let p17 := fun hu => cl239 a3 hu
    let p18 := fun hu => cl502 hu a2 p16 p0 p17
    let p19 := fun hu => cl484 hu
    let p20 := fun hu => cl223 p9 hu
    let p21 := of_not_ne (fun hu => cl54 p19 p20 hu)
    let p22 := fun hu => cl263 hu p21
    let p23 := of_not_ne (fun hu => cl46 hu p18 p22)
    let p24 := fun hu => cl337 p5 hu
    let p25 := of_not_ne (fun hu => cl122 hu p24 p17)
    let p26 := fun hu => cl363 hu p25
    let p27 := fun hu => cl372 hu
    let p28 := fun hu => cl191 p7 hu
    let p29 := of_not_ne (fun hu => cl62 hu p27 p28)
    let p30 := fun hu => cl291 p29 hu
    let p31 := fun hu => cl334 p5 hu
    let p32 := of_not_ne (fun hu => cl102 p30 p31 hu)
    let p33 := fun hu => cl353 p32 hu
    let p34 := of_not_ne (fun hu => cl114 p26 hu p33)
    let p35 := fun hu => cl160 hu p34
    let p36 := of_not_ne (fun hu => cl2 a1 p35 hu)
    let p37 := fun hu => cl158 p36 hu
    let p38 := of_not_ne (fun hu => cl110 hu a2 p37)
    cl267 p23 p38
  have cl509 : col 0 ≠ 0 → col 27 ≠ 1 → col 7 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl508 hu a0 a1 a2)
    let p1 := fun hu => cl176 p0 hu
    let p2 := fun hu => cl13 hu p0
    let p3 := of_not_ne (fun hu => cl438 a2 hu p1 p2)
    let p4 := fun hu => cl255 p3 hu
    let p5 := fun hu => cl483 hu
    let p6 := fun hu => cl219 hu p3
    let p7 := fun hu => cl503 a1 hu p3 a2
    let p8 := fun hu => cl506 hu a2
    let p9 := fun hu => cl233 a2 hu
    let p10 := of_not_ne (fun hu => cl58 hu p8 p9)
    let p11 := fun hu => cl213 hu p10
    let p12 := of_not_ne (fun hu => cl22 p11 hu p1)
    let p13 := fun hu => cl217 p12 hu
    let p14 := of_not_ne (fun hu => cl74 p7 p13 hu)
    let p15 := fun hu => cl227 hu p14
    let p16 := of_not_ne (fun hu => cl26 p6 hu p15)
    let p17 := fun hu => cl187 hu p16
    let p18 := of_not_ne (fun hu => cl14 p5 p17 hu)
    let p19 := fun hu => cl194 p18 hu
    let p20 := of_not_ne (fun hu => cl86 p4 hu p19)
    let p21 := fun hu => cl337 p20 hu
    let p22 := fun hu => cl239 a2 hu
    let p23 := of_not_ne (fun hu => cl122 hu p21 p22)
    let p24 := fun hu => cl363 hu p23
    let p25 := fun hu => cl372 hu
    let p26 := fun hu => cl191 p18 hu
    let p27 := of_not_ne (fun hu => cl62 hu p25 p26)
    let p28 := fun hu => cl291 p27 hu
    let p29 := fun hu => cl334 p20 hu
    let p30 := of_not_ne (fun hu => cl102 p28 p29 hu)
    let p31 := fun hu => cl353 p30 hu
    let p32 := of_not_ne (fun hu => cl114 p24 hu p31)
    let p33 := fun hu => cl160 hu p32
    let p34 := of_not_ne (fun hu => cl2 a0 p33 hu)
    let p35 := fun hu => cl158 p34 hu
    let p36 := of_not_ne (fun hu => cl110 hu a1 p35)
    let p37 := fun hu => cl267 hu p36
    let p38 := fun hu => cl371 hu
    let p39 := fun hu => cl185 p0 hu
    let p40 := of_not_ne (fun hu => cl106 p38 hu p39)
    let p41 := fun hu => cl349 hu p40
    let p42 := fun hu => cl155 p34 hu
    let p43 := of_not_ne (fun hu => cl98 hu p41 p42)
    let p44 := fun hu => cl297 hu p43
    let p45 := fun hu => cl502 hu a1 p44 p3 p22
    let p46 := fun hu => cl266 hu p14
    cl46 p37 p45 p46
  have cl510 : col 2 = 2 → col 27 ≠ 1 → col 7 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl372 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl176 a0 hu
    let p3 := fun hu => cl13 hu a0
    let p4 := of_not_ne (fun hu => cl438 a2 hu p2 p3)
    let p5 := fun hu => cl219 hu p4
    let p6 := fun hu => cl503 a1 hu p4 a2
    let p7 := fun hu => cl233 a2 hu
    let p8 := fun hu => cl435 hu p7 p3
    let p9 := of_not_ne (fun hu => cl22 p8 hu p2)
    let p10 := fun hu => cl217 p9 hu
    let p11 := of_not_ne (fun hu => cl74 p6 p10 hu)
    let p12 := fun hu => cl227 hu p11
    let p13 := of_not_ne (fun hu => cl26 p5 hu p12)
    let p14 := fun hu => cl187 hu p13
    let p15 := of_not_ne (fun hu => cl14 p1 p14 hu)
    let p16 := fun hu => cl191 p15 hu
    let p17 := of_not_ne (fun hu => cl62 hu p0 p16)
    let p18 := fun hu => cl291 p17 hu
    let p19 := fun hu => cl255 p4 hu
    let p20 := fun hu => cl194 p15 hu
    let p21 := of_not_ne (fun hu => cl86 p19 hu p20)
    let p22 := fun hu => cl334 p21 hu
    let p23 := of_not_ne (fun hu => cl102 p18 p22 hu)
    let p24 := of_not_ne (fun hu => cl509 hu a1 a2)
    let p25 := fun hu => cl371 hu
    let p26 := fun hu => cl185 a0 hu
    let p27 := of_not_ne (fun hu => cl106 p25 hu p26)
    let p28 := fun hu => cl349 hu p27
    let p29 := of_not_ne (fun hu => cl474 p24 p28 hu p18)
    cl353 p23 p29
  have cl511 : col 21 = 1 → col 6 ≠ 0 → col 18 ≠ 0 → col 2 ≠ 2 → col 27 = 2 → col 0 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl372 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl193 hu a0
    let p3 := of_not_ne (fun hu => cl14 p1 p2 hu)
    let p4 := fun hu => cl191 p3 hu
    let p5 := of_not_ne (fun hu => cl62 hu p0 p4)
    let p6 := fun hu => cl291 p5 hu
    let p7 := fun hu => cl334 a0 hu
    let p8 := of_not_ne (fun hu => cl102 p6 p7 hu)
    let p9 := fun hu => cl353 p8 hu
    let p10 := of_not_ne (fun hu => cl501 a4 a5 p9 p6 hu)
    let p11 := fun hu => cl180 hu p10
    let p12 := fun hu => cl188 p3 hu
    let p13 := of_not_ne (fun hu => cl26 a1 hu p12)
    let p14 := fun hu => cl226 p13 hu
    let p15 := of_not_ne (fun hu => cl74 a2 p14 hu)
    let p16 := fun hu => cl218 hu p15
    let p17 := of_not_ne (fun hu => cl22 a6 hu p16)
    let p18 := fun hu => cl175 hu p17
    cl10 p11 p18 a3
  have cl512 : col 27 ≠ 1 → col 7 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl510 hu a0 a1
    let p1 := of_not_ne (fun hu => cl500 hu p0 a1)
    let p2 := fun hu => cl219 hu p1
    let p3 := fun hu => cl483 hu
    let p4 := fun hu => cl255 p1 hu
    let p5 := fun hu => cl503 a0 hu p1 a1
    let p6 := of_not_ne (fun hu => cl509 hu a0 a1)
    let p7 := fun hu => cl156 p6 hu
    let p8 := of_not_ne (fun hu => cl110 p7 a0 hu)
    let p9 := fun hu => cl3 p6 hu
    let p10 := fun hu => cl506 hu a1
    let p11 := fun hu => cl233 a1 hu
    let p12 := of_not_ne (fun hu => cl58 hu p10 p11)
    let p13 := fun hu => cl213 hu p12
    let p14 := fun hu => cl511 hu p2 p5 p0 p8 p9 p13
    let p15 := of_not_ne (fun hu => cl86 p4 p14 hu)
    let p16 := fun hu => cl194 hu p15
    let p17 := of_not_ne (fun hu => cl14 p3 hu p16)
    let p18 := fun hu => cl187 p17 hu
    let p19 := of_not_ne (fun hu => cl26 p2 p18 hu)
    let p20 := fun hu => cl239 a1 hu
    let p21 := of_not_ne (fun hu => cl505 p6 p14 hu p0 p20)
    let p22 := fun hu => cl295 p21 hu
    let p23 := of_not_ne (fun hu => cl74 p5 p22 hu)
    cl227 p19 p23
  have cl513 : col 2 ≠ 2 → col 0 = 0 → col 7 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl512 hu a2)
    let p1 := fun hu => cl301 hu p0
    let p2 := fun hu => cl504 hu a0 a2
    let p3 := of_not_ne (fun hu => cl500 hu a0 a2)
    let p4 := fun hu => cl219 hu p3
    let p5 := fun hu => cl483 hu
    let p6 := fun hu => cl239 a2 hu
    let p7 := of_not_ne (fun hu => cl505 a1 hu p1 a0 p6)
    let p8 := fun hu => cl193 hu p7
    let p9 := of_not_ne (fun hu => cl14 p5 p8 hu)
    let p10 := fun hu => cl188 p9 hu
    let p11 := of_not_ne (fun hu => cl26 p4 hu p10)
    let p12 := fun hu => cl226 p11 hu
    let p13 := of_not_ne (fun hu => cl74 p2 p12 hu)
    let p14 := fun hu => cl296 hu p13
    let p15 := of_not_ne (fun hu => cl66 hu p1 p14)
    let p16 := fun hu => cl180 hu p15
    let p17 := fun hu => cl210 hu p3
    let p18 := fun hu => cl218 hu p13
    let p19 := of_not_ne (fun hu => cl22 p17 hu p18)
    let p20 := fun hu => cl175 hu p19
    cl10 p16 p20 a0
  have cl514 : col 0 = 0 → col 7 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl372 hu
    let p1 := fun hu => cl483 hu
    let p2 := of_not_ne (fun hu => cl513 hu a0 a1)
    let p3 := fun hu => cl176 p2 hu
    let p4 := fun hu => cl13 hu p2
    let p5 := of_not_ne (fun hu => cl438 a1 hu p3 p4)
    let p6 := fun hu => cl219 hu p5
    let p7 := of_not_ne (fun hu => cl512 hu a1)
    let p8 := fun hu => cl301 hu p7
    let p9 := fun hu => cl182 p2 hu
    let p10 := of_not_ne (fun hu => cl66 hu p8 p9)
    let p11 := fun hu => cl294 p10 hu
    let p12 := fun hu => cl268 hu p7
    let p13 := of_not_ne (fun hu => cl392 p5 p3 p11 p12 hu)
    let p14 := fun hu => cl224 hu p13
    let p15 := of_not_ne (fun hu => cl26 p6 hu p14)
    let p16 := fun hu => cl187 hu p15
    let p17 := of_not_ne (fun hu => cl14 p1 p16 hu)
    let p18 := fun hu => cl191 p17 hu
    let p19 := of_not_ne (fun hu => cl62 hu p0 p18)
    let p20 := fun hu => cl291 p19 hu
    let p21 := fun hu => cl255 p5 hu
    let p22 := fun hu => cl194 p17 hu
    let p23 := of_not_ne (fun hu => cl86 p21 hu p22)
    let p24 := fun hu => cl334 p23 hu
    let p25 := of_not_ne (fun hu => cl102 p20 p24 hu)
    let p26 := fun hu => cl371 hu
    let p27 := fun hu => cl185 p2 hu
    let p28 := of_not_ne (fun hu => cl106 p26 hu p27)
    let p29 := fun hu => cl349 hu p28
    let p30 := of_not_ne (fun hu => cl474 a0 p29 hu p20)
    cl353 p25 p30
  have cl515 : col 7 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl512 hu a0)
    let p1 := fun hu => cl301 hu p0
    let p2 := fun hu => cl268 hu p0
    let p3 := fun hu => cl484 hu
    let p4 := fun hu => cl514 hu a0
    let p5 := of_not_ne (fun hu => cl486 p0 p4 hu a0)
    let p6 := fun hu => cl256 hu p5
    let p7 := fun hu => cl230 a0 hu
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl219 hu p8
    let p10 := fun hu => cl483 hu
    let p11 := fun hu => cl193 hu p5
    let p12 := of_not_ne (fun hu => cl14 p10 p11 hu)
    let p13 := fun hu => cl188 p12 hu
    let p14 := of_not_ne (fun hu => cl26 p9 hu p13)
    let p15 := fun hu => cl223 p14 hu
    let p16 := of_not_ne (fun hu => cl54 p3 p15 hu)
    let p17 := fun hu => cl263 hu p16
    let p18 := of_not_ne (fun hu => cl46 hu p2 p17)
    let p19 := fun hu => cl264 p18 hu
    let p20 := fun hu => cl226 p14 hu
    let p21 := of_not_ne (fun hu => cl74 p19 p20 hu)
    let p22 := fun hu => cl296 hu p21
    let p23 := of_not_ne (fun hu => cl66 hu p1 p22)
    let p24 := fun hu => cl180 hu p23
    let p25 := fun hu => cl506 hu a0
    let p26 := fun hu => cl233 a0 hu
    let p27 := of_not_ne (fun hu => cl58 hu p25 p26)
    let p28 := fun hu => cl213 hu p27
    let p29 := fun hu => cl218 hu p21
    let p30 := of_not_ne (fun hu => cl22 p28 hu p29)
    let p31 := fun hu => cl175 hu p30
    let p32 := of_not_ne (fun hu => cl10 p24 p31 hu)
    let p33 := fun hu => cl371 hu
    let p34 := of_not_ne (fun hu => cl384 p0 p22 p4 hu)
    let p35 := fun hu => cl349 p34 hu
    let p36 := of_not_ne (fun hu => cl106 p33 p35 hu)
    cl185 p32 p36
  have cl516 : col 16 = 0 → col 12 ≠ 0 → col 21 = 1 → col 2 = 2 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl297 a0 hu
    let p1 := fun hu => cl371 hu
    let p2 := fun hu => cl185 a3 hu
    let p3 := of_not_ne (fun hu => cl106 p1 hu p2)
    let p4 := fun hu => cl349 hu p3
    let p5 := of_not_ne (fun hu => cl98 p0 p4 hu)
    let p6 := fun hu => cl155 hu p5
    let p7 := of_not_ne (fun hu => cl2 a4 hu p6)
    let p8 := fun hu => cl151 p7 hu
    let p9 := fun hu => cl160 p7 hu
    let p10 := fun hu => cl372 hu
    let p11 := fun hu => cl483 hu
    let p12 := fun hu => cl193 hu a2
    let p13 := of_not_ne (fun hu => cl14 p11 p12 hu)
    let p14 := fun hu => cl191 p13 hu
    let p15 := of_not_ne (fun hu => cl62 hu p10 p14)
    let p16 := fun hu => cl291 p15 hu
    let p17 := fun hu => cl334 a2 hu
    let p18 := of_not_ne (fun hu => cl102 p16 p17 hu)
    let p19 := fun hu => cl353 p18 hu
    let p20 := of_not_ne (fun hu => cl114 hu p9 p19)
    let p21 := fun hu => cl363 p20 hu
    let p22 := fun hu => cl337 a2 hu
    let p23 := of_not_ne (fun hu => cl122 p21 p22 hu)
    let p24 := fun hu => cl341 hu p23
    let p25 := of_not_ne (fun hu => cl90 hu p8 p24)
    let p26 := fun hu => cl342 p25 hu
    let p27 := fun hu => cl300 a0 hu
    let p28 := fun hu => cl68 a0 hu
    let p29 := fun hu => cl384 hu p28 a4 p4
    let p30 := of_not_ne (fun hu => cl110 p27 p29 hu)
    let p31 := fun hu => cl362 p30 hu
    let p32 := of_not_ne (fun hu => cl142 p26 hu p31)
    let p33 := fun hu => cl208 hu p32
    let p34 := fun hu => cl370 hu
    let p35 := fun hu => cl179 a3 hu
    let p36 := of_not_ne (fun hu => cl38 p34 hu p35)
    let p37 := fun hu => cl250 p36 hu
    let p38 := fun hu => cl324 hu p25
    let p39 := fun hu => cl515 hu
    let p40 := fun hu => cl476 hu p37 p38 p39
    let p41 := of_not_ne (fun hu => cl18 hu p33 p40)
    let p42 := fun hu => cl204 p41 hu
    let p43 := fun hu => cl374 hu
    let p44 := fun hu => cl277 hu p32
    let p45 := of_not_ne (fun hu => cl50 a1 p44 hu)
    let p46 := fun hu => cl272 p45 hu
    cl118 p42 p43 p46
  have cl517 : col 27 = 2 → col 22 ≠ 2 → col 16 ≠ 0 → col 12 ≠ 0 → col 21 = 1 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl372 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl193 hu a4
    let p3 := of_not_ne (fun hu => cl14 p1 p2 hu)
    let p4 := fun hu => cl191 p3 hu
    let p5 := of_not_ne (fun hu => cl62 hu p0 p4)
    let p6 := fun hu => cl291 p5 hu
    let p7 := fun hu => cl334 a4 hu
    let p8 := of_not_ne (fun hu => cl102 p6 p7 hu)
    let p9 := fun hu => cl353 p8 hu
    let p10 := of_not_ne (fun hu => cl501 a0 hu p9 p6 a2)
    let p11 := fun hu => cl151 p10 hu
    let p12 := of_not_ne (fun hu => cl90 hu p11 a1)
    let p13 := fun hu => cl342 p12 hu
    let p14 := fun hu => cl362 a0 hu
    let p15 := of_not_ne (fun hu => cl142 p13 hu p14)
    let p16 := fun hu => cl208 hu p15
    let p17 := fun hu => cl324 hu p12
    let p18 := fun hu => cl113 hu a0
    let p19 := fun hu => cl512 p18 hu
    let p20 := fun hu => cl476 hu a5 p17 p19
    let p21 := of_not_ne (fun hu => cl18 hu p16 p20)
    let p22 := fun hu => cl204 p21 hu
    let p23 := fun hu => cl374 hu
    let p24 := fun hu => cl277 hu p15
    let p25 := of_not_ne (fun hu => cl50 a3 p24 hu)
    let p26 := fun hu => cl272 p25 hu
    cl118 p22 p23 p26
  have cl518 : col 22 ≠ 2 → col 16 ≠ 0 → col 12 ≠ 0 → col 11 ≠ 2 → col 21 = 1 → col 27 ≠ 1 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl374 hu
    let p1 := fun hu => cl517 hu a0 a1 a2 a4 a6
    let p2 := of_not_ne (fun hu => cl110 hu a5 p1)
    let p3 := fun hu => cl267 hu p2
    let p4 := of_not_ne (fun hu => cl46 p3 hu a3)
    let p5 := fun hu => cl259 p4 hu
    let p6 := of_not_ne (fun hu => cl50 a2 p5 hu)
    let p7 := fun hu => cl272 p6 hu
    let p8 := of_not_ne (fun hu => cl118 hu p0 p7)
    let p9 := fun hu => cl204 hu p8
    let p10 := fun hu => cl360 p2 hu
    let p11 := fun hu => cl278 p6 hu
    let p12 := of_not_ne (fun hu => cl142 p10 hu p11)
    let p13 := fun hu => cl208 hu p12
    let p14 := of_not_ne (fun hu => cl18 p9 p13 hu)
    let p15 := fun hu => cl343 hu p12
    let p16 := of_not_ne (fun hu => cl90 hu p15 a0)
    let p17 := fun hu => cl324 hu p16
    let p18 := fun hu => cl512 a5 hu
    cl476 p14 a6 p17 p18
  have cl519 : col 22 = 2 → col 21 = 1 → col 0 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl372 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl193 hu a1
    let p3 := of_not_ne (fun hu => cl14 p1 p2 hu)
    let p4 := fun hu => cl191 p3 hu
    let p5 := of_not_ne (fun hu => cl62 hu p0 p4)
    let p6 := fun hu => cl291 p5 hu
    let p7 := fun hu => cl334 a1 hu
    let p8 := fun hu => cl337 a1 hu
    let p9 := fun hu => cl341 a0 hu
    let p10 := of_not_ne (fun hu => cl122 hu p8 p9)
    let p11 := fun hu => cl363 hu p10
    let p12 := fun hu => cl152 hu a0
    let p13 := of_not_ne (fun hu => cl2 a2 hu p12)
    let p14 := fun hu => cl160 p13 hu
    let p15 := of_not_ne (fun hu => cl114 p11 p14 hu)
    let p16 := fun hu => cl353 hu p15
    cl102 p6 p7 p16
  have cl520 : col 12 = 0 → col 11 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl484 hu
    let p1 := fun hu => cl258 hu a0
    let p2 := of_not_ne (fun hu => cl46 p1 hu a1)
    let p3 := fun hu => cl262 p2 hu
    let p4 := fun hu => cl273 a0 hu
    let p5 := fun hu => cl375 hu
    let p6 := of_not_ne (fun hu => cl126 p4 p5 hu)
    let p7 := fun hu => cl281 hu p6
    cl54 p0 p3 p7
  have cl521 : col 11 ≠ 2 → col 21 = 1 → col 2 = 2 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl519 hu a1 a3
    let p1 := fun hu => cl520 hu a0
    let p2 := fun hu => cl516 hu p1 a1 a2 a3
    let p3 := fun hu => cl182 a2 hu
    let p4 := fun hu => cl371 hu
    let p5 := fun hu => cl185 a2 hu
    let p6 := of_not_ne (fun hu => cl106 p4 hu p5)
    let p7 := fun hu => cl349 hu p6
    let p8 := fun hu => cl384 hu p3 a3 p7
    let p9 := fun hu => cl370 hu
    let p10 := fun hu => cl179 a2 hu
    let p11 := of_not_ne (fun hu => cl38 p9 hu p10)
    let p12 := fun hu => cl250 p11 hu
    cl518 p0 p2 p1 a0 a1 p8 p12
  have cl522 : col 21 = 1 → col 2 = 2 → col 0 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl484 hu
    let p1 := of_not_ne (fun hu => cl521 hu a0 a1 a2)
    let p2 := fun hu => cl263 p1 hu
    let p3 := of_not_ne (fun hu => cl54 p0 hu p2)
    let p4 := fun hu => cl223 hu p3
    let p5 := fun hu => cl483 hu
    let p6 := fun hu => cl193 hu a0
    let p7 := of_not_ne (fun hu => cl14 p5 p6 hu)
    let p8 := fun hu => cl188 p7 hu
    let p9 := of_not_ne (fun hu => cl26 hu p4 p8)
    let p10 := fun hu => cl370 hu
    let p11 := fun hu => cl179 a1 hu
    let p12 := of_not_ne (fun hu => cl38 p10 hu p11)
    let p13 := fun hu => cl250 p12 hu
    let p14 := fun hu => cl515 hu
    let p15 := fun hu => cl269 p1 hu
    let p16 := of_not_ne (fun hu => cl479 p13 p14 p15 a2 hu p2 p4)
    cl219 p9 p16
  have cl523 : col 11 = 2 → col 2 = 2 → col 0 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl370 hu
    let p1 := fun hu => cl179 a1 hu
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl250 p2 hu
    let p4 := fun hu => cl515 hu
    let p5 := fun hu => cl269 a0 hu
    let p6 := fun hu => cl263 a0 hu
    let p7 := fun hu => cl484 hu
    let p8 := of_not_ne (fun hu => cl54 p7 hu p6)
    let p9 := fun hu => cl223 hu p8
    let p10 := of_not_ne (fun hu => cl479 p3 p4 p5 a2 hu p6 p9)
    let p11 := fun hu => cl228 hu p10
    let p12 := of_not_ne (fun hu => cl30 p11 hu p4)
    let p13 := fun hu => cl238 p12 hu
    let p14 := fun hu => cl255 p10 hu
    let p15 := fun hu => cl522 hu a1 a2
    let p16 := of_not_ne (fun hu => cl86 p14 p15 hu)
    let p17 := fun hu => cl338 p16 hu
    let p18 := of_not_ne (fun hu => cl122 hu p13 p17)
    let p19 := fun hu => cl339 hu p18
    let p20 := fun hu => cl489 hu a2 p15 p17
    let p21 := of_not_ne (fun hu => cl90 p19 p20 hu)
    let p22 := fun hu => cl344 p21 hu
    let p23 := fun hu => cl432 hu p18 p22
    let p24 := fun hu => cl260 a0 hu
    let p25 := of_not_ne (fun hu => cl50 p23 hu p24)
    let p26 := fun hu => cl182 a1 hu
    let p27 := fun hu => cl371 hu
    let p28 := fun hu => cl185 a1 hu
    let p29 := of_not_ne (fun hu => cl106 p27 hu p28)
    let p30 := fun hu => cl349 hu p29
    let p31 := fun hu => cl384 hu p26 a2 p30
    let p32 := of_not_ne (fun hu => cl110 hu p31 p5)
    let p33 := fun hu => cl360 p32 hu
    let p34 := of_not_ne (fun hu => cl142 p33 hu p22)
    cl277 p25 p34
  have cl524 : col 30 = 0 → col 10 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl237 hu a0
    let p1 := fun hu => cl515 hu
    let p2 := of_not_ne (fun hu => cl30 p0 hu p1)
    let p3 := fun hu => cl229 p2 hu
    let p4 := fun hu => cl336 hu a0
    let p5 := of_not_ne (fun hu => cl86 p4 a2 hu)
    let p6 := fun hu => cl257 hu p5
    cl42 a1 p3 p6
  have cl525 : col 30 = 1 → col 22 ≠ 1 → col 35 ≠ 2 → col 10 ≠ 0 → col 13 ≠ 2 → col 12 ≠ 0 → col 14 ≠ 1 → col 5 ≠ 2 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl441 a8 hu a3 a5 a7 a0 a2
    let p1 := of_not_ne (fun hu => cl22 p0 hu a7)
    let p2 := fun hu => cl238 hu a0
    let p3 := fun hu => cl438 hu a3 a7 a8
    let p4 := of_not_ne (fun hu => cl30 hu p2 p3)
    let p5 := fun hu => cl234 p4 hu
    let p6 := fun hu => cl231 p4 hu
    let p7 := fun hu => cl484 hu
    let p8 := of_not_ne (fun hu => cl54 p7 hu a4)
    let p9 := fun hu => cl223 hu p8
    let p10 := fun hu => cl211 p1 hu
    let p11 := of_not_ne (fun hu => cl42 a3 p10 hu)
    let p12 := fun hu => cl221 hu p11
    let p13 := of_not_ne (fun hu => cl26 hu p9 p12)
    let p14 := of_not_ne (fun hu => cl58 p6 a6 hu)
    let p15 := fun hu => cl287 p14 hu
    let p16 := fun hu => cl440 hu p5 p15 a1
    let p17 := of_not_ne (fun hu => cl142 p16 hu a2)
    cl469 p1 p5 p6 p13 p17 a4
  have cl526 : col 13 ≠ 2 → col 2 = 2 → col 0 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl370 hu
    let p1 := fun hu => cl179 a1 hu
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl250 p2 hu
    let p4 := fun hu => cl515 hu
    let p5 := fun hu => cl176 a1 hu
    let p6 := fun hu => cl484 hu
    let p7 := of_not_ne (fun hu => cl54 p6 hu a0)
    let p8 := fun hu => cl262 hu p7
    let p9 := fun hu => cl523 hu a1 a2
    let p10 := of_not_ne (fun hu => cl46 hu p8 p9)
    let p11 := fun hu => cl264 p10 hu
    let p12 := fun hu => cl392 hu p5 p11 p8 a0
    let p13 := fun hu => cl223 hu p7
    let p14 := of_not_ne (fun hu => cl479 p3 p4 hu a2 p12 a0 p13)
    let p15 := fun hu => cl158 hu p14
    let p16 := of_not_ne (fun hu => cl2 a2 hu p15)
    let p17 := fun hu => cl151 p16 hu
    let p18 := fun hu => cl522 hu a1 a2
    let p19 := fun hu => cl524 hu p12 p18
    let p20 := fun hu => cl362 p14 hu
    let p21 := fun hu => cl520 hu p9
    let p22 := fun hu => cl13 hu a1
    let p23 := fun hu => cl525 hu p17 p20 p12 a0 p21 p3 p5 p22
    let p24 := of_not_ne (fun hu => cl122 p19 p23 hu)
    let p25 := fun hu => cl341 hu p24
    let p26 := of_not_ne (fun hu => cl90 hu p17 p25)
    let p27 := fun hu => cl342 p26 hu
    let p28 := of_not_ne (fun hu => cl142 p27 hu p20)
    let p29 := fun hu => cl208 hu p28
    let p30 := fun hu => cl324 hu p26
    let p31 := fun hu => cl476 hu p3 p30 p4
    let p32 := of_not_ne (fun hu => cl18 hu p29 p31)
    let p33 := fun hu => cl204 p32 hu
    let p34 := fun hu => cl374 hu
    let p35 := fun hu => cl277 hu p28
    let p36 := of_not_ne (fun hu => cl50 p21 p35 hu)
    let p37 := fun hu => cl272 p36 hu
    cl118 p33 p34 p37
  have cl527 : col 27 = 2 → col 22 ≠ 2 → col 2 = 2 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl158 hu a0
    let p1 := of_not_ne (fun hu => cl2 a3 hu p0)
    let p2 := fun hu => cl151 p1 hu
    let p3 := of_not_ne (fun hu => cl90 hu p2 a1)
    let p4 := fun hu => cl342 p3 hu
    let p5 := fun hu => cl362 a0 hu
    let p6 := of_not_ne (fun hu => cl142 p4 hu p5)
    let p7 := fun hu => cl208 hu p6
    let p8 := fun hu => cl370 hu
    let p9 := fun hu => cl179 a2 hu
    let p10 := of_not_ne (fun hu => cl38 p8 hu p9)
    let p11 := fun hu => cl250 p10 hu
    let p12 := fun hu => cl324 hu p3
    let p13 := fun hu => cl113 hu a0
    let p14 := fun hu => cl512 p13 hu
    let p15 := fun hu => cl476 hu p11 p12 p14
    let p16 := of_not_ne (fun hu => cl18 hu p7 p15)
    let p17 := fun hu => cl204 p16 hu
    let p18 := fun hu => cl374 hu
    let p19 := fun hu => cl269 hu a0
    let p20 := fun hu => cl520 hu p19
    let p21 := fun hu => cl277 hu p6
    let p22 := of_not_ne (fun hu => cl50 p20 p21 hu)
    let p23 := fun hu => cl272 p22 hu
    cl118 p17 p18 p23
  have cl528 : col 22 ≠ 2 → col 2 = 2 → col 0 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl374 hu
    let p1 := fun hu => cl523 hu a1 a2
    let p2 := fun hu => cl520 hu p1
    let p3 := fun hu => cl182 a1 hu
    let p4 := fun hu => cl371 hu
    let p5 := fun hu => cl185 a1 hu
    let p6 := of_not_ne (fun hu => cl106 p4 hu p5)
    let p7 := fun hu => cl349 hu p6
    let p8 := fun hu => cl384 hu p3 a2 p7
    let p9 := fun hu => cl527 hu a0 a1 a2
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl267 hu p10
    let p12 := of_not_ne (fun hu => cl46 p11 hu p1)
    let p13 := fun hu => cl259 p12 hu
    let p14 := of_not_ne (fun hu => cl50 p2 p13 hu)
    let p15 := fun hu => cl272 p14 hu
    let p16 := of_not_ne (fun hu => cl118 hu p0 p15)
    let p17 := fun hu => cl204 hu p16
    let p18 := fun hu => cl360 p10 hu
    let p19 := fun hu => cl278 p14 hu
    let p20 := of_not_ne (fun hu => cl142 p18 hu p19)
    let p21 := fun hu => cl208 hu p20
    let p22 := of_not_ne (fun hu => cl18 p17 p21 hu)
    let p23 := fun hu => cl370 hu
    let p24 := fun hu => cl179 a1 hu
    let p25 := of_not_ne (fun hu => cl38 p23 hu p24)
    let p26 := fun hu => cl250 p25 hu
    let p27 := fun hu => cl343 hu p20
    let p28 := of_not_ne (fun hu => cl90 hu p27 a0)
    let p29 := fun hu => cl324 hu p28
    let p30 := fun hu => cl515 hu
    cl476 p22 p26 p29 p30
  have cl529 : col 7 = 0 → col 35 ≠ 2 → col 19 ≠ 2 → col 22 ≠ 1 → col 12 ≠ 0 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl234 a0 hu
    let p1 := fun hu => cl231 a0 hu
    let p2 := of_not_ne (fun hu => cl58 p1 a5 hu)
    let p3 := fun hu => cl287 p2 hu
    let p4 := fun hu => cl440 hu p0 p3 a3
    let p5 := of_not_ne (fun hu => cl142 p4 hu a1)
    let p6 := fun hu => cl277 hu p5
    let p7 := of_not_ne (fun hu => cl50 a4 p6 hu)
    let p8 := of_not_ne (fun hu => cl78 p0 hu a2)
    let p9 := fun hu => cl199 hu p8
    let p10 := fun hu => cl32 a0 hu
    let p11 := fun hu => cl476 hu a5 p0 p10
    let p12 := of_not_ne (fun hu => cl18 hu p9 p11)
    let p13 := fun hu => cl204 p12 hu
    let p14 := fun hu => cl374 hu
    let p15 := of_not_ne (fun hu => cl118 p13 p14 hu)
    cl272 p7 p15
  have cl530 : col 2 = 2 → col 0 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl483 hu
    let p1 := of_not_ne (fun hu => cl528 hu a0 a1)
    let p2 := fun hu => cl344 p1 hu
    let p3 := fun hu => cl326 hu p1
    let p4 := fun hu => cl93 hu p1
    let p5 := fun hu => cl523 hu a0 a1
    let p6 := fun hu => cl520 hu p5
    let p7 := fun hu => cl370 hu
    let p8 := fun hu => cl179 a0 hu
    let p9 := of_not_ne (fun hu => cl38 p7 hu p8)
    let p10 := fun hu => cl250 p9 hu
    let p11 := fun hu => cl529 hu p2 p3 p4 p6 p10
    let p12 := fun hu => cl515 hu
    let p13 := of_not_ne (fun hu => cl30 p11 hu p12)
    let p14 := fun hu => cl238 p13 hu
    let p15 := fun hu => cl341 p1 hu
    let p16 := of_not_ne (fun hu => cl122 hu p14 p15)
    let p17 := fun hu => cl336 hu p16
    let p18 := fun hu => cl522 hu a0 a1
    let p19 := of_not_ne (fun hu => cl86 p17 p18 hu)
    let p20 := fun hu => cl194 hu p19
    let p21 := of_not_ne (fun hu => cl14 p0 hu p20)
    let p22 := of_not_ne (fun hu => cl524 p16 hu p18)
    let p23 := fun hu => cl219 hu p22
    let p24 := of_not_ne (fun hu => cl526 hu a0 a1)
    let p25 := fun hu => cl224 hu p24
    let p26 := of_not_ne (fun hu => cl26 p23 hu p25)
    cl187 p21 p26
  have cl531 : col 22 = 2 → col 35 ≠ 2 → col 22 ≠ 1 → col 12 ≠ 0 → col 14 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl453 hu a2 a5 a1
    let p1 := fun hu => cl326 hu a0
    let p2 := fun hu => cl529 hu a1 p1 a2 a3 a4
    let p3 := fun hu => cl512 p0 hu
    let p4 := of_not_ne (fun hu => cl30 p2 hu p3)
    let p5 := fun hu => cl238 p4 hu
    let p6 := fun hu => cl341 a0 hu
    let p7 := of_not_ne (fun hu => cl122 hu p5 p6)
    let p8 := fun hu => cl519 a0 hu a5
    let p9 := of_not_ne (fun hu => cl524 p7 hu p8)
    let p10 := fun hu => cl219 hu p9
    let p11 := fun hu => cl483 hu
    let p12 := fun hu => cl336 hu p7
    let p13 := of_not_ne (fun hu => cl86 p12 p8 hu)
    let p14 := fun hu => cl194 hu p13
    let p15 := of_not_ne (fun hu => cl14 p11 hu p14)
    let p16 := fun hu => cl187 p15 hu
    let p17 := of_not_ne (fun hu => cl26 p10 p16 hu)
    let p18 := fun hu => cl227 p17 hu
    let p19 := fun hu => cl530 hu a5
    let p20 := fun hu => cl152 hu a0
    let p21 := of_not_ne (fun hu => cl2 a5 hu p20)
    let p22 := fun hu => cl154 p21 hu
    let p23 := fun hu => cl449 hu p0 p18 p19 p22
    let p24 := fun hu => cl484 hu
    let p25 := fun hu => cl224 p17 hu
    let p26 := of_not_ne (fun hu => cl54 p24 hu p25)
    let p27 := fun hu => cl262 hu p26
    let p28 := of_not_ne (fun hu => cl46 p23 p27 hu)
    let p29 := fun hu => cl269 p28 hu
    let p30 := of_not_ne (fun hu => cl110 hu p0 p29)
    let p31 := fun hu => cl430 hu p23 p25
    let p32 := of_not_ne (fun hu => cl50 a3 hu p31)
    let p33 := fun hu => cl277 p32 hu
    let p34 := of_not_ne (fun hu => cl142 hu p33 a1)
    cl360 p30 p34
  have cl532 : col 35 ≠ 2 → col 22 ≠ 1 → col 0 ≠ 0 → col 12 ≠ 0 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl531 hu a0 a1 a3 a4 a2
    let p1 := of_not_ne (fun hu => cl90 hu a1 p0)
    let p2 := fun hu => cl342 p1 hu
    let p3 := of_not_ne (fun hu => cl142 p2 hu a0)
    let p4 := fun hu => cl208 hu p3
    let p5 := fun hu => cl324 hu p1
    let p6 := fun hu => cl453 hu a1 a2 a0
    let p7 := fun hu => cl512 p6 hu
    let p8 := fun hu => cl476 hu a4 p5 p7
    let p9 := of_not_ne (fun hu => cl18 hu p4 p8)
    let p10 := fun hu => cl204 p9 hu
    let p11 := fun hu => cl374 hu
    let p12 := fun hu => cl277 hu p3
    let p13 := of_not_ne (fun hu => cl50 a3 p12 hu)
    let p14 := fun hu => cl272 p13 hu
    cl118 p10 p11 p14
  have cl533 : col 13 ≠ 2 → col 21 ≠ 2 → col 27 ≠ 2 → col 14 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl515 hu
    let p2 := fun hu => cl484 hu
    let p3 := of_not_ne (fun hu => cl54 p2 hu a0)
    let p4 := fun hu => cl223 hu p3
    let p5 := of_not_ne (fun hu => cl479 a3 p1 a2 a4 hu a0 p4)
    let p6 := fun hu => cl255 p5 hu
    let p7 := of_not_ne (fun hu => cl86 p6 hu a1)
    let p8 := fun hu => cl193 hu p7
    let p9 := fun hu => cl219 hu p5
    let p10 := of_not_ne (fun hu => cl26 p9 p4 hu)
    let p11 := fun hu => cl188 hu p10
    cl14 p0 p8 p11
  have cl534 : col 10 = 0 → col 6 ≠ 2 → col 16 ≠ 1 → col 18 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl219 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 hu a1)
    let p2 := fun hu => cl226 p1 hu
    let p3 := of_not_ne (fun hu => cl74 a3 p2 hu)
    let p4 := fun hu => cl296 hu p3
    let p5 := of_not_ne (fun hu => cl66 hu a2 p4)
    let p6 := fun hu => cl180 hu p5
    let p7 := fun hu => cl210 hu a0
    let p8 := fun hu => cl218 hu p3
    let p9 := of_not_ne (fun hu => cl22 p7 hu p8)
    let p10 := fun hu => cl175 hu p9
    cl10 p6 p10 a4
  have cl535 : col 7 = 1 → col 11 = 0 → col 30 ≠ 0 → col 27 ≠ 2 → col 14 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl267 a1 hu
    let p1 := of_not_ne (fun hu => cl110 p0 hu a3)
    let p2 := fun hu => cl301 hu p1
    let p3 := fun hu => cl264 a1 hu
    let p4 := fun hu => cl530 hu a5
    let p5 := fun hu => cl238 a0 hu
    let p6 := of_not_ne (fun hu => cl122 a2 p5 hu)
    let p7 := fun hu => cl338 hu p6
    let p8 := of_not_ne (fun hu => cl533 hu p7 a3 a4 a5)
    let p9 := fun hu => cl224 hu p8
    let p10 := fun hu => cl534 hu p9 p2 p3 p4
    let p11 := fun hu => cl33 a0 hu
    let p12 := of_not_ne (fun hu => cl423 p4 p10 p2 hu p11 a4)
    let p13 := fun hu => cl226 p12 hu
    let p14 := of_not_ne (fun hu => cl74 p3 p13 hu)
    let p15 := fun hu => cl296 hu p14
    let p16 := of_not_ne (fun hu => cl66 hu p2 p15)
    let p17 := fun hu => cl180 hu p16
    let p18 := of_not_ne (fun hu => cl10 p17 hu p4)
    let p19 := fun hu => cl175 p18 hu
    let p20 := fun hu => cl229 a0 hu
    let p21 := of_not_ne (fun hu => cl42 p10 p20 hu)
    let p22 := fun hu => cl212 hu p21
    let p23 := of_not_ne (fun hu => cl22 hu p19 p22)
    let p24 := fun hu => cl213 p23 hu
    let p25 := fun hu => cl370 hu
    let p26 := fun hu => cl178 p18 hu
    let p27 := of_not_ne (fun hu => cl38 p25 p26 hu)
    let p28 := fun hu => cl251 p27 hu
    cl58 p24 a4 p28
  have cl536 : col 11 = 0 → col 30 ≠ 0 → col 27 ≠ 2 → col 14 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl370 hu
    let p1 := fun hu => cl535 hu a0 a1 a2 a3 a4
    let p2 := fun hu => cl515 hu
    let p3 := of_not_ne (fun hu => cl30 hu p1 p2)
    let p4 := fun hu => cl231 p3 hu
    let p5 := of_not_ne (fun hu => cl58 p4 a3 hu)
    let p6 := fun hu => cl251 hu p5
    let p7 := of_not_ne (fun hu => cl38 p0 hu p6)
    let p8 := fun hu => cl178 hu p7
    let p9 := fun hu => cl530 hu a4
    let p10 := of_not_ne (fun hu => cl10 hu p8 p9)
    let p11 := fun hu => cl267 a0 hu
    let p12 := of_not_ne (fun hu => cl110 p11 hu a2)
    let p13 := fun hu => cl301 hu p12
    let p14 := fun hu => cl264 a0 hu
    let p15 := fun hu => cl228 p3 hu
    let p16 := of_not_ne (fun hu => cl423 p9 p15 p13 hu p2 a3)
    let p17 := fun hu => cl226 p16 hu
    let p18 := of_not_ne (fun hu => cl74 p14 p17 hu)
    let p19 := fun hu => cl296 hu p18
    let p20 := of_not_ne (fun hu => cl66 hu p13 p19)
    cl180 p10 p20
  have cl537 : col 22 ≠ 1 → col 12 ≠ 0 → col 0 ≠ 0 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl515 hu
    let p1 := of_not_ne (fun hu => cl532 hu a0 a2 a1 a3)
    let p2 := fun hu => cl362 hu p1
    let p3 := fun hu => cl344 hu p1
    let p4 := of_not_ne (fun hu => cl90 hu a0 p3)
    let p5 := fun hu => cl339 p4 hu
    let p6 := fun hu => cl536 hu p5 p2 a3 a2
    let p7 := fun hu => cl278 hu p1
    let p8 := of_not_ne (fun hu => cl50 a1 hu p7)
    let p9 := fun hu => cl259 hu p8
    let p10 := of_not_ne (fun hu => cl46 p6 p9 hu)
    let p11 := fun hu => cl263 p10 hu
    let p12 := fun hu => cl484 hu
    let p13 := of_not_ne (fun hu => cl54 p12 hu p11)
    let p14 := fun hu => cl223 hu p13
    let p15 := of_not_ne (fun hu => cl479 a3 p0 p2 a2 hu p11 p14)
    let p16 := fun hu => cl228 hu p15
    let p17 := of_not_ne (fun hu => cl533 p11 hu p2 a3 a2)
    let p18 := fun hu => cl338 p17 hu
    let p19 := of_not_ne (fun hu => cl122 p5 hu p18)
    let p20 := fun hu => cl238 hu p19
    cl30 p16 p20 p0
  have cl538 : col 6 = 2 → col 22 = 1 → col 14 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl224 a0 hu
    let p1 := fun hu => cl151 hu a1
    let p2 := of_not_ne (fun hu => cl2 a3 p1 hu)
    let p3 := fun hu => cl158 p2 hu
    let p4 := of_not_ne (fun hu => cl533 p0 hu p3 a2 a3)
    let p5 := fun hu => cl483 hu
    let p6 := fun hu => cl188 hu a0
    let p7 := of_not_ne (fun hu => cl14 p5 hu p6)
    let p8 := fun hu => cl193 p7 hu
    let p9 := of_not_ne (fun hu => cl489 a1 a3 p8 hu)
    cl338 p4 p9
  have cl540 : col 11 = 0 → col 10 = 0 → col 6 ≠ 2 → col 27 ≠ 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl264 a0 hu
    let p1 := of_not_ne (fun hu => cl534 a1 a2 hu p0 a4)
    let p2 := fun hu => cl267 a0 hu
    let p3 := of_not_ne (fun hu => cl110 p2 hu a3)
    cl301 p1 p3
  have cl541 : col 10 = 0 → col 6 ≠ 2 → col 27 ≠ 2 → col 22 ≠ 2 → col 12 ≠ 0 → col 14 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl484 hu
    let p1 := fun hu => cl219 hu a0
    let p2 := of_not_ne (fun hu => cl26 p1 hu a1)
    let p3 := fun hu => cl223 p2 hu
    let p4 := of_not_ne (fun hu => cl54 p0 p3 hu)
    let p5 := fun hu => cl263 hu p4
    let p6 := fun hu => cl255 a0 hu
    let p7 := fun hu => cl483 hu
    let p8 := fun hu => cl187 hu p2
    let p9 := of_not_ne (fun hu => cl14 p7 p8 hu)
    let p10 := fun hu => cl194 p9 hu
    let p11 := of_not_ne (fun hu => cl86 p6 hu p10)
    let p12 := fun hu => cl540 hu a0 a1 a2 a6
    let p13 := of_not_ne (fun hu => cl46 p12 hu p5)
    let p14 := fun hu => cl268 p13 hu
    let p15 := of_not_ne (fun hu => cl518 a3 hu a4 p5 p11 p14 a5)
    let p16 := of_not_ne (fun hu => cl110 hu p14 a2)
    cl300 p15 p16
  have cl542 : col 11 = 1 → col 27 ≠ 2 → col 35 ≠ 1 → col 12 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl268 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu p0 a1)
    let p2 := fun hu => cl360 p1 hu
    let p3 := fun hu => cl259 a0 hu
    let p4 := of_not_ne (fun hu => cl50 a3 p3 hu)
    let p5 := fun hu => cl278 p4 hu
    cl142 p2 a2 p5
  have cl543 : col 13 ≠ 2 → col 12 ≠ 0 → col 14 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl515 hu
    let p1 := of_not_ne (fun hu => cl537 hu a1 a3 a2)
    let p2 := fun hu => cl151 hu p1
    let p3 := of_not_ne (fun hu => cl2 a3 p2 hu)
    let p4 := fun hu => cl158 p3 hu
    let p5 := fun hu => cl484 hu
    let p6 := of_not_ne (fun hu => cl54 p5 hu a0)
    let p7 := fun hu => cl223 hu p6
    let p8 := fun hu => cl538 hu p1 a2 a3
    let p9 := of_not_ne (fun hu => cl26 hu p7 p8)
    let p10 := fun hu => cl219 p9 hu
    cl479 a2 p0 p4 a3 p10 a0 p7
  have cl544 : col 12 ≠ 0 → col 14 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl537 hu a0 a2 a1)
    let p1 := fun hu => cl151 hu p0
    let p2 := of_not_ne (fun hu => cl2 a2 p1 hu)
    let p3 := fun hu => cl158 p2 hu
    let p4 := fun hu => cl343 p0 hu
    let p5 := fun hu => cl542 hu p3 p4 a0
    let p6 := of_not_ne (fun hu => cl543 hu a0 a1 a2)
    let p7 := fun hu => cl263 hu p6
    let p8 := of_not_ne (fun hu => cl46 hu p5 p7)
    let p9 := fun hu => cl267 p8 hu
    let p10 := of_not_ne (fun hu => cl110 p9 hu p3)
    let p11 := fun hu => cl301 hu p10
    let p12 := fun hu => cl264 p8 hu
    let p13 := fun hu => cl530 hu a2
    let p14 := fun hu => cl538 hu p0 a1 a2
    let p15 := fun hu => cl93 p0 hu
    let p16 := fun hu => cl541 hu p14 p3 p15 a0 a1 p13
    let p17 := fun hu => cl515 hu
    let p18 := of_not_ne (fun hu => cl423 p13 p16 p11 hu p17 a1)
    let p19 := fun hu => cl226 p18 hu
    let p20 := of_not_ne (fun hu => cl74 p12 p19 hu)
    let p21 := fun hu => cl296 hu p20
    let p22 := of_not_ne (fun hu => cl66 hu p11 p21)
    let p23 := fun hu => cl180 hu p22
    let p24 := of_not_ne (fun hu => cl10 p23 hu p13)
    let p25 := fun hu => cl175 p24 hu
    let p26 := fun hu => cl220 p18 hu
    let p27 := of_not_ne (fun hu => cl42 p16 p26 hu)
    let p28 := fun hu => cl212 hu p27
    let p29 := of_not_ne (fun hu => cl22 hu p25 p28)
    let p30 := fun hu => cl213 p29 hu
    let p31 := fun hu => cl370 hu
    let p32 := fun hu => cl178 p24 hu
    let p33 := of_not_ne (fun hu => cl38 p31 p32 hu)
    let p34 := fun hu => cl251 p33 hu
    cl58 p30 a1 p34
  have cl545 : col 14 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl515 hu
    let p1 := of_not_ne (fun hu => cl544 hu a0 a1)
    let p2 := of_not_ne (fun hu => cl520 p1 hu)
    let p3 := fun hu => cl269 p2 hu
    let p4 := fun hu => cl263 p2 hu
    let p5 := fun hu => cl484 hu
    let p6 := of_not_ne (fun hu => cl54 p5 hu p4)
    let p7 := fun hu => cl223 hu p6
    let p8 := of_not_ne (fun hu => cl479 a0 p0 p3 a1 hu p4 p7)
    let p9 := fun hu => cl228 hu p8
    let p10 := of_not_ne (fun hu => cl30 p9 hu p0)
    let p11 := fun hu => cl238 p10 hu
    let p12 := of_not_ne (fun hu => cl533 p4 hu p3 a0 a1)
    let p13 := fun hu => cl338 p12 hu
    let p14 := of_not_ne (fun hu => cl122 hu p11 p13)
    let p15 := fun hu => cl339 hu p14
    let p16 := fun hu => cl89 hu p12
    let p17 := fun hu => cl489 hu a1 p16 p13
    let p18 := of_not_ne (fun hu => cl90 p15 p17 hu)
    let p19 := of_not_ne (fun hu => cl432 p1 p14 hu)
    cl344 p18 p19
  have cl546 : col 18 ≠ 0 → col 27 = 0 → col 0 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl545 hu a2)
    let p1 := fun hu => cl214 hu p0
    let p2 := fun hu => cl111 a1 hu
    let p3 := fun hu => cl374 hu
    let p4 := fun hu => cl512 p2 hu
    let p5 := of_not_ne (fun hu => cl406 p0 p4 hu)
    let p6 := fun hu => cl206 p5 hu
    let p7 := of_not_ne (fun hu => cl118 hu p3 p6)
    let p8 := fun hu => cl270 hu p7
    let p9 := fun hu => cl360 a1 hu
    let p10 := fun hu => cl209 p5 hu
    let p11 := of_not_ne (fun hu => cl142 p9 hu p10)
    let p12 := fun hu => cl277 hu p11
    let p13 := of_not_ne (fun hu => cl50 p8 p12 hu)
    let p14 := fun hu => cl260 hu p13
    let p15 := fun hu => cl498 hu p2 a2 a0 p14
    let p16 := of_not_ne (fun hu => cl22 hu p1 p15)
    let p17 := fun hu => cl61 p0 hu
    let p18 := of_not_ne (fun hu => cl435 p16 p17 hu)
    let p19 := fun hu => cl300 hu a1
    let p20 := fun hu => cl530 hu a2
    let p21 := fun hu => cl499 hu p2 a2 p14 p20
    let p22 := of_not_ne (fun hu => cl74 a0 p21 hu)
    let p23 := fun hu => cl296 hu p22
    let p24 := of_not_ne (fun hu => cl66 p19 hu p23)
    cl181 p18 p24
  have cl547 : col 27 = 0 → col 0 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl374 hu
    let p1 := of_not_ne (fun hu => cl545 hu a1)
    let p2 := fun hu => cl111 a0 hu
    let p3 := fun hu => cl512 p2 hu
    let p4 := of_not_ne (fun hu => cl406 p1 p3 hu)
    let p5 := fun hu => cl206 p4 hu
    let p6 := of_not_ne (fun hu => cl118 hu p0 p5)
    let p7 := fun hu => cl270 hu p6
    let p8 := fun hu => cl360 a0 hu
    let p9 := fun hu => cl209 p4 hu
    let p10 := of_not_ne (fun hu => cl142 p8 hu p9)
    let p11 := fun hu => cl277 hu p10
    let p12 := of_not_ne (fun hu => cl50 p7 p11 hu)
    let p13 := fun hu => cl267 hu a0
    let p14 := of_not_ne (fun hu => cl546 hu a0 a1)
    let p15 := fun hu => cl225 hu p14
    let p16 := fun hu => cl232 hu p1
    let p17 := of_not_ne (fun hu => cl30 hu p16 p3)
    let p18 := fun hu => cl228 p17 hu
    let p19 := fun hu => cl216 hu p14
    let p20 := fun hu => cl214 hu p1
    let p21 := of_not_ne (fun hu => cl22 p19 p20 hu)
    let p22 := fun hu => cl212 p21 hu
    let p23 := of_not_ne (fun hu => cl42 p18 hu p22)
    let p24 := fun hu => cl220 hu p23
    let p25 := of_not_ne (fun hu => cl26 p15 p24 hu)
    let p26 := fun hu => cl224 p25 hu
    cl430 p12 p13 p26
  have cl548 : col 18 = 0 → col 0 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl264 hu a0
    let p1 := fun hu => cl547 hu a1
    let p2 := of_not_ne (fun hu => cl545 hu a1)
    let p3 := fun hu => cl232 hu p2
    let p4 := fun hu => cl515 hu
    let p5 := of_not_ne (fun hu => cl30 hu p3 p4)
    let p6 := fun hu => cl234 p5 hu
    let p7 := of_not_ne (fun hu => cl406 p2 p4 hu)
    let p8 := fun hu => cl200 p7 hu
    let p9 := of_not_ne (fun hu => cl78 p6 hu p8)
    let p10 := fun hu => cl325 p9 hu
    let p11 := fun hu => cl209 p7 hu
    let p12 := fun hu => cl453 hu p10 a1 p11
    let p13 := of_not_ne (fun hu => cl110 p1 p12 hu)
    let p14 := fun hu => cl269 hu p13
    let p15 := of_not_ne (fun hu => cl46 p0 hu p14)
    let p16 := fun hu => cl374 hu
    let p17 := fun hu => cl206 p7 hu
    let p18 := of_not_ne (fun hu => cl118 hu p16 p17)
    let p19 := fun hu => cl270 hu p18
    let p20 := fun hu => cl225 hu a0
    let p21 := fun hu => cl228 p5 hu
    let p22 := fun hu => cl216 hu a0
    let p23 := fun hu => cl214 hu p2
    let p24 := of_not_ne (fun hu => cl22 p22 p23 hu)
    let p25 := fun hu => cl212 p24 hu
    let p26 := of_not_ne (fun hu => cl42 p21 hu p25)
    let p27 := fun hu => cl220 hu p26
    let p28 := of_not_ne (fun hu => cl26 p20 p27 hu)
    let p29 := fun hu => cl224 p28 hu
    let p30 := fun hu => cl430 hu p0 p29
    let p31 := of_not_ne (fun hu => cl50 p19 hu p30)
    cl259 p15 p31
  have cl549 : col 0 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl545 hu a0)
    let p1 := fun hu => cl214 hu p0
    let p2 := fun hu => cl232 hu p0
    let p3 := fun hu => cl515 hu
    let p4 := of_not_ne (fun hu => cl30 hu p2 p3)
    let p5 := fun hu => cl234 p4 hu
    let p6 := of_not_ne (fun hu => cl406 p0 p3 hu)
    let p7 := fun hu => cl200 p6 hu
    let p8 := of_not_ne (fun hu => cl78 p5 hu p7)
    let p9 := fun hu => cl325 p8 hu
    let p10 := fun hu => cl209 p6 hu
    let p11 := fun hu => cl453 hu p9 a0 p10
    let p12 := fun hu => cl548 hu a0
    let p13 := fun hu => cl547 hu a0
    let p14 := of_not_ne (fun hu => cl110 p13 p11 hu)
    let p15 := fun hu => cl269 hu p14
    let p16 := fun hu => cl498 hu p11 a0 p12 p15
    let p17 := of_not_ne (fun hu => cl22 hu p1 p16)
    let p18 := fun hu => cl61 p0 hu
    let p19 := of_not_ne (fun hu => cl435 p17 p18 hu)
    let p20 := fun hu => cl181 p19 hu
    let p21 := fun hu => cl302 hu p14
    let p22 := of_not_ne (fun hu => cl66 hu p20 p21)
    let p23 := fun hu => cl297 p22 hu
    let p24 := fun hu => cl158 hu p14
    let p25 := of_not_ne (fun hu => cl2 a0 hu p24)
    let p26 := fun hu => cl154 p25 hu
    let p27 := fun hu => cl371 hu
    let p28 := fun hu => cl184 p19 hu
    let p29 := of_not_ne (fun hu => cl106 p27 p28 hu)
    let p30 := fun hu => cl350 hu p29
    cl98 p23 p26 p30
  have cl551 : col 0 = 2 → False := fun a0 =>
    let p0 := fun hu => cl4 hu a0
    cl549 p0
  have cl552 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl150 hu a0
    cl549 p0
  have cl554 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl156 hu a0
    cl547 a0 p0
  have cl555 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl159 hu a0
    cl549 p0
  have cl556 : col 2 ≠ 2 → col 19 ≠ 0 → col 16 ≠ 1 → col 21 ≠ 1 → col 6 ≠ 1 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl549 hu)
    let p1 := of_not_ne (fun hu => cl505 p0 a3 a2 a0 hu)
    let p2 := fun hu => cl551 hu
    let p3 := fun hu => cl555 hu
    let p4 := of_not_ne (fun hu => cl460 p1 hu p2 p3)
    let p5 := fun hu => cl325 hu p4
    let p6 := fun hu => cl500 a5 a0 hu
    let p7 := of_not_ne (fun hu => cl423 a0 a5 a2 a4 p6 hu)
    let p8 := of_not_ne (fun hu => cl406 p7 p6 hu)
    let p9 := fun hu => cl200 p8 hu
    cl78 a1 p5 p9
  have cl557 : col 30 = 2 → col 24 ≠ 1 → col 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl549 hu)
    let p1 := fun hu => cl365 hu a0
    let p2 := fun hu => cl338 hu a0
    let p3 := of_not_ne (fun hu => cl86 hu a2 p2)
    let p4 := fun hu => cl333 p3 hu
    cl474 p0 a1 p1 p4
  have cl558 : col 6 ≠ 1 → col 6 ≠ 0 → col 5 = 0 → col 5 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl554 hu
    let p1 := fun hu => cl210 a2 hu
    let p2 := of_not_ne (fun hu => cl26 a1 a0 hu)
    let p3 := fun hu => cl221 p2 hu
    let p4 := of_not_ne (fun hu => cl42 p1 hu p3)
    let p5 := fun hu => cl229 hu p4
    let p6 := fun hu => cl515 hu
    let p7 := of_not_ne (fun hu => cl30 hu p5 p6)
    let p8 := fun hu => cl234 p7 hu
    let p9 := fun hu => cl227 p2 hu
    let p10 := of_not_ne (fun hu => cl74 a4 hu p9)
    let p11 := fun hu => cl295 hu p10
    let p12 := fun hu => cl483 hu
    let p13 := fun hu => cl188 hu p2
    let p14 := of_not_ne (fun hu => cl14 p12 hu p13)
    let p15 := fun hu => cl193 p14 hu
    let p16 := of_not_ne (fun hu => cl556 hu p8 p11 p15 a0 p1)
    let p17 := fun hu => cl13 hu p16
    let p18 := of_not_ne (fun hu => cl435 a2 hu p17)
    let p19 := fun hu => cl287 p18 hu
    let p20 := fun hu => cl524 hu p1 p15
    let p21 := fun hu => cl371 hu
    let p22 := fun hu => cl185 p16 hu
    let p23 := of_not_ne (fun hu => cl106 p21 hu p22)
    let p24 := fun hu => cl349 hu p23
    let p25 := fun hu => cl557 hu p24 p15
    let p26 := of_not_ne (fun hu => cl122 p20 hu p25)
    let p27 := fun hu => cl340 hu p26
    let p28 := fun hu => cl440 hu p8 p19 p27
    let p29 := fun hu => cl552 hu
    let p30 := of_not_ne (fun hu => cl90 p29 p27 hu)
    let p31 := fun hu => cl344 p30 hu
    let p32 := of_not_ne (fun hu => cl142 p28 hu p31)
    let p33 := fun hu => cl361 hu p32
    let p34 := of_not_ne (fun hu => cl441 p17 a2 p1 hu a3 p26 p31)
    let p35 := of_not_ne (fun hu => cl520 p34 hu)
    let p36 := fun hu => cl269 p35 hu
    cl110 p0 p33 p36
  have cl559 : col 30 ≠ 2 → col 21 ≠ 1 → col 12 ≠ 0 → col 5 = 0 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl371 hu
    let p1 := of_not_ne (fun hu => cl549 hu)
    let p2 := fun hu => cl493 hu p1 a1 a0
    let p3 := of_not_ne (fun hu => cl106 p0 hu p2)
    let p4 := fun hu => cl184 hu p3
    let p5 := fun hu => cl210 a3 hu
    let p6 := fun hu => cl524 hu p5 a1
    let p7 := of_not_ne (fun hu => cl122 p6 hu a0)
    let p8 := fun hu => cl552 hu
    let p9 := fun hu => cl340 hu p7
    let p10 := of_not_ne (fun hu => cl90 p8 p9 hu)
    let p11 := fun hu => cl344 p10 hu
    cl441 p4 a3 p5 a2 a4 p7 p11
  have cl560 : col 21 ≠ 1 → col 12 ≠ 0 → col 5 = 0 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl213 a2 hu
    let p1 := fun hu => cl370 hu
    let p2 := fun hu => cl174 hu a2
    let p3 := fun hu => cl371 hu
    let p4 := of_not_ne (fun hu => cl559 hu a0 a1 a2 a3)
    let p5 := of_not_ne (fun hu => cl557 p4 hu a0)
    let p6 := fun hu => cl349 p5 hu
    let p7 := of_not_ne (fun hu => cl106 p3 p6 hu)
    let p8 := fun hu => cl185 hu p7
    let p9 := of_not_ne (fun hu => cl10 p2 hu p8)
    let p10 := fun hu => cl178 p9 hu
    let p11 := of_not_ne (fun hu => cl38 p1 p10 hu)
    let p12 := fun hu => cl251 p11 hu
    let p13 := of_not_ne (fun hu => cl58 p0 hu p12)
    let p14 := fun hu => cl232 hu p13
    let p15 := fun hu => cl515 hu
    let p16 := of_not_ne (fun hu => cl30 hu p14 p15)
    let p17 := fun hu => cl234 p16 hu
    let p18 := fun hu => cl551 hu
    let p19 := fun hu => cl555 hu
    let p20 := of_not_ne (fun hu => cl460 p4 hu p18 p19)
    let p21 := fun hu => cl325 hu p20
    let p22 := of_not_ne (fun hu => cl406 p13 p15 hu)
    let p23 := fun hu => cl200 p22 hu
    cl78 p17 p21 p23
  have cl561 : col 6 = 1 → col 5 = 0 → col 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl213 a1 hu
    let p1 := fun hu => cl370 hu
    let p2 := fun hu => cl174 hu a1
    let p3 := fun hu => cl371 hu
    let p4 := of_not_ne (fun hu => cl549 hu)
    let p5 := fun hu => cl372 hu
    let p6 := fun hu => cl483 hu
    let p7 := fun hu => cl187 hu a0
    let p8 := of_not_ne (fun hu => cl14 p6 p7 hu)
    let p9 := fun hu => cl191 p8 hu
    let p10 := of_not_ne (fun hu => cl62 hu p5 p9)
    let p11 := fun hu => cl291 p10 hu
    let p12 := fun hu => cl484 hu
    let p13 := fun hu => cl223 a0 hu
    let p14 := of_not_ne (fun hu => cl54 p12 p13 hu)
    let p15 := fun hu => cl263 hu p14
    let p16 := fun hu => cl520 hu p15
    let p17 := of_not_ne (fun hu => cl560 hu p16 a1 a2)
    let p18 := fun hu => cl334 p17 hu
    let p19 := of_not_ne (fun hu => cl102 p11 p18 hu)
    let p20 := fun hu => cl353 p19 hu
    let p21 := of_not_ne (fun hu => cl474 p4 hu p20 p11)
    let p22 := fun hu => cl349 p21 hu
    let p23 := of_not_ne (fun hu => cl106 p3 p22 hu)
    let p24 := fun hu => cl185 hu p23
    let p25 := of_not_ne (fun hu => cl10 p2 hu p24)
    let p26 := fun hu => cl178 p25 hu
    let p27 := of_not_ne (fun hu => cl38 p1 p26 hu)
    let p28 := fun hu => cl251 p27 hu
    let p29 := of_not_ne (fun hu => cl58 p0 hu p28)
    let p30 := fun hu => cl232 hu p29
    let p31 := fun hu => cl515 hu
    let p32 := of_not_ne (fun hu => cl30 hu p30 p31)
    let p33 := fun hu => cl237 p32 hu
    let p34 := fun hu => cl337 p17 hu
    let p35 := of_not_ne (fun hu => cl122 p33 p34 hu)
    let p36 := fun hu => cl234 p32 hu
    let p37 := of_not_ne (fun hu => cl406 p29 p31 hu)
    let p38 := fun hu => cl200 p37 hu
    let p39 := of_not_ne (fun hu => cl78 p36 hu p38)
    let p40 := fun hu => cl325 p39 hu
    let p41 := fun hu => cl551 hu
    let p42 := fun hu => cl555 hu
    cl460 p35 p40 p41 p42
  have cl562 : col 21 = 1 → col 6 ≠ 1 → col 10 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl371 hu
    let p1 := of_not_ne (fun hu => cl549 hu)
    let p2 := fun hu => cl372 hu
    let p3 := fun hu => cl483 hu
    let p4 := fun hu => cl193 hu a0
    let p5 := of_not_ne (fun hu => cl14 p3 p4 hu)
    let p6 := fun hu => cl191 p5 hu
    let p7 := of_not_ne (fun hu => cl62 hu p2 p6)
    let p8 := fun hu => cl291 p7 hu
    let p9 := fun hu => cl334 a0 hu
    let p10 := of_not_ne (fun hu => cl102 p8 p9 hu)
    let p11 := fun hu => cl353 p10 hu
    let p12 := of_not_ne (fun hu => cl474 p1 hu p11 p8)
    let p13 := fun hu => cl349 p12 hu
    let p14 := of_not_ne (fun hu => cl106 p0 p13 hu)
    let p15 := fun hu => cl185 hu p14
    let p16 := fun hu => cl298 hu p12
    let p17 := fun hu => cl515 hu
    let p18 := of_not_ne (fun hu => cl423 p15 a2 p16 a1 p17 hu)
    let p19 := fun hu => cl232 hu p18
    let p20 := of_not_ne (fun hu => cl30 hu p19 p17)
    let p21 := fun hu => cl237 p20 hu
    let p22 := fun hu => cl337 a0 hu
    let p23 := of_not_ne (fun hu => cl122 p21 p22 hu)
    let p24 := fun hu => cl234 p20 hu
    let p25 := of_not_ne (fun hu => cl406 p18 p17 hu)
    let p26 := fun hu => cl200 p25 hu
    let p27 := of_not_ne (fun hu => cl78 p24 hu p26)
    let p28 := fun hu => cl325 p27 hu
    let p29 := fun hu => cl551 hu
    let p30 := fun hu => cl555 hu
    cl460 p23 p28 p29 p30
  have cl563 : col 5 = 0 → col 5 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl210 a0 hu
    let p1 := fun hu => cl561 hu a0 a1
    let p2 := fun hu => cl562 hu p1 p0
    let p3 := fun hu => cl524 hu p0 p2
    let p4 := fun hu => cl552 hu
    let p5 := of_not_ne (fun hu => cl560 p2 hu a0 a1)
    let p6 := fun hu => cl276 p5 hu
    let p7 := fun hu => cl554 hu
    let p8 := of_not_ne (fun hu => cl520 p5 hu)
    let p9 := fun hu => cl269 p8 hu
    let p10 := of_not_ne (fun hu => cl110 p7 hu p9)
    let p11 := fun hu => cl361 p10 hu
    let p12 := of_not_ne (fun hu => cl142 p6 p11 hu)
    let p13 := fun hu => cl344 hu p12
    let p14 := of_not_ne (fun hu => cl90 p4 hu p13)
    let p15 := fun hu => cl340 p14 hu
    let p16 := fun hu => cl371 hu
    let p17 := of_not_ne (fun hu => cl558 p1 hu a0 a1 a2)
    let p18 := fun hu => cl258 hu p5
    let p19 := fun hu => cl263 p8 hu
    let p20 := of_not_ne (fun hu => cl385 p17 hu p18 p19)
    let p21 := fun hu => cl295 hu p20
    let p22 := fun hu => cl515 hu
    let p23 := fun hu => cl270 p5 hu
    let p24 := fun hu => cl374 hu
    let p25 := of_not_ne (fun hu => cl118 p23 p24 hu)
    let p26 := fun hu => cl206 hu p25
    let p27 := fun hu => cl406 hu p22 p26
    let p28 := of_not_ne (fun hu => cl423 hu p0 p21 p1 p22 p27)
    let p29 := fun hu => cl185 p28 hu
    let p30 := of_not_ne (fun hu => cl106 p16 hu p29)
    let p31 := fun hu => cl349 hu p30
    let p32 := fun hu => cl557 hu p31 p2
    cl122 p3 p15 p32
  have cl564 : col 30 = 0 → col 21 ≠ 1 → col 6 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl336 hu a0
    let p2 := of_not_ne (fun hu => cl86 p1 a1 hu)
    let p3 := fun hu => cl194 hu p2
    let p4 := of_not_ne (fun hu => cl14 p0 hu p3)
    let p5 := of_not_ne (fun hu => cl524 a0 hu a1)
    let p6 := fun hu => cl219 hu p5
    let p7 := of_not_ne (fun hu => cl26 p6 hu a2)
    cl187 p4 p7
  have cl565 : col 30 = 1 → col 12 ≠ 0 → col 14 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl238 hu a0
    let p1 := fun hu => cl515 hu
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl552 hu
    let p4 := fun hu => cl340 hu a0
    let p5 := of_not_ne (fun hu => cl90 p3 p4 hu)
    let p6 := fun hu => cl344 p5 hu
    let p7 := fun hu => cl326 hu p5
    cl529 p2 p6 p7 p4 a1 a2
  have cl566 : col 24 = 1 → col 16 ≠ 2 → col 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl298 hu a0
    let p1 := of_not_ne (fun hu => cl66 hu p0 a1)
    let p2 := fun hu => cl180 hu p1
    let p3 := fun hu => cl371 hu
    let p4 := fun hu => cl349 a0 hu
    let p5 := of_not_ne (fun hu => cl106 p3 p4 hu)
    let p6 := fun hu => cl185 hu p5
    cl10 p2 a2 p6
  have cl567 : col 30 = 2 → col 24 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl549 hu)
    let p1 := fun hu => cl365 hu a0
    let p2 := of_not_ne (fun hu => cl474 p0 a1 p1 hu)
    let p3 := fun hu => cl291 hu p2
    let p4 := fun hu => cl372 hu
    let p5 := fun hu => cl483 hu
    let p6 := of_not_ne (fun hu => cl557 a0 a1 hu)
    let p7 := fun hu => cl193 hu p6
    let p8 := of_not_ne (fun hu => cl14 p5 p7 hu)
    let p9 := fun hu => cl191 p8 hu
    cl62 p3 p4 p9
  have cl568 : col 5 = 1 → col 18 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl372 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl217 a0 hu
    let p3 := of_not_ne (fun hu => cl74 a1 p2 hu)
    let p4 := fun hu => cl266 hu p3
    let p5 := fun hu => cl520 hu p4
    let p6 := fun hu => cl214 a0 hu
    let p7 := fun hu => cl565 hu p5 p6
    let p8 := fun hu => cl296 hu p3
    let p9 := fun hu => cl175 hu a0
    let p10 := fun hu => cl566 hu p8 p9
    let p11 := fun hu => cl567 hu p10
    let p12 := of_not_ne (fun hu => cl122 hu p7 p11)
    let p13 := fun hu => cl227 hu p3
    let p14 := of_not_ne (fun hu => cl564 p12 hu p13)
    let p15 := fun hu => cl193 hu p14
    let p16 := of_not_ne (fun hu => cl14 p1 p15 hu)
    let p17 := fun hu => cl191 p16 hu
    let p18 := of_not_ne (fun hu => cl62 hu p0 p17)
    let p19 := fun hu => cl291 p18 hu
    let p20 := fun hu => cl334 p14 hu
    let p21 := of_not_ne (fun hu => cl102 p19 p20 hu)
    let p22 := of_not_ne (fun hu => cl545 p6 hu)
    let p23 := of_not_ne (fun hu => cl474 p22 p10 hu p19)
    cl353 p21 p23
  have cl569 : col 21 = 1 → col 18 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl193 hu a0
    let p2 := of_not_ne (fun hu => cl14 p0 p1 hu)
    let p3 := fun hu => cl188 p2 hu
    let p4 := of_not_ne (fun hu => cl549 hu)
    let p5 := fun hu => cl372 hu
    let p6 := fun hu => cl191 p2 hu
    let p7 := of_not_ne (fun hu => cl62 hu p5 p6)
    let p8 := fun hu => cl291 p7 hu
    let p9 := fun hu => cl334 a0 hu
    let p10 := of_not_ne (fun hu => cl102 p8 p9 hu)
    let p11 := fun hu => cl353 p10 hu
    let p12 := of_not_ne (fun hu => cl474 p4 hu p11 p8)
    let p13 := fun hu => cl298 hu p12
    let p14 := fun hu => cl371 hu
    let p15 := fun hu => cl349 p12 hu
    let p16 := of_not_ne (fun hu => cl106 p14 p15 hu)
    let p17 := fun hu => cl185 hu p16
    let p18 := fun hu => cl534 hu p3 p13 a1 p17
    let p19 := of_not_ne (fun hu => cl562 a0 hu p18)
    let p20 := fun hu => cl256 hu a0
    let p21 := of_not_ne (fun hu => cl42 p18 p20 hu)
    let p22 := fun hu => cl212 hu p21
    let p23 := fun hu => cl561 p19 hu p22
    let p24 := fun hu => cl568 hu a1
    cl22 p23 p24 p22
  have cl570 : col 5 = 2 → col 30 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl549 hu)
    let p1 := fun hu => cl569 hu a2
    let p2 := fun hu => cl218 a0 hu
    let p3 := of_not_ne (fun hu => cl74 a2 hu p2)
    let p4 := fun hu => cl295 hu p3
    let p5 := fun hu => cl176 hu a0
    cl505 p0 p1 p4 p5 a1
  have cl571 : col 5 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl563 hu a0 a1
    let p1 := fun hu => cl568 hu a1
    cl22 p0 p1 a0
  have cl572 : col 18 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl571 hu a0)
    let p1 := fun hu => cl176 hu p0
    let p2 := fun hu => cl218 p0 hu
    let p3 := of_not_ne (fun hu => cl74 a0 hu p2)
    let p4 := fun hu => cl295 hu p3
    let p5 := fun hu => cl569 hu a0
    let p6 := fun hu => cl226 hu p3
    let p7 := of_not_ne (fun hu => cl570 p0 hu a0)
    let p8 := fun hu => cl338 hu p7
    let p9 := of_not_ne (fun hu => cl86 hu p5 p8)
    let p10 := fun hu => cl255 hu p9
    let p11 := of_not_ne (fun hu => cl556 p1 hu p4 p5 p6 p10)
    let p12 := fun hu => cl234 hu p11
    let p13 := fun hu => cl212 p0 hu
    let p14 := of_not_ne (fun hu => cl42 p10 hu p13)
    let p15 := fun hu => cl229 hu p14
    let p16 := fun hu => cl515 hu
    cl30 p12 p15 p16
  have cl575 : col 5 = 0 → False := fun a0 =>
    let p0 := fun hu => cl24 a0 hu
    let p1 := fun hu => cl216 a0 hu
    cl571 p0 p1
  have cl576 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl225 a0 hu
    cl572 p0
  have cl577 : col 11 = 0 → False := fun a0 =>
    let p0 := fun hu => cl264 a0 hu
    cl572 p0
  have cl578 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl294 a0 hu
    cl572 p0
  have cl579 : col 30 = 2 → col 5 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl176 hu a1
    let p1 := of_not_ne (fun hu => cl567 a0 hu)
    let p2 := fun hu => cl298 hu p1
    let p3 := fun hu => cl365 hu a0
    let p4 := fun hu => cl555 hu
    let p5 := fun hu => cl378 hu
    let p6 := fun hu => cl371 hu
    let p7 := fun hu => cl349 p1 hu
    let p8 := of_not_ne (fun hu => cl106 p6 p7 hu)
    let p9 := fun hu => cl359 p8 hu
    let p10 := of_not_ne (fun hu => cl138 hu p5 p9)
    let p11 := fun hu => cl171 hu p10
    let p12 := fun hu => cl576 hu
    let p13 := fun hu => cl484 hu
    let p14 := fun hu => cl577 hu
    let p15 := fun hu => cl554 hu
    let p16 := fun hu => cl578 hu
    let p17 := of_not_ne (fun hu => cl66 p16 p2 hu)
    let p18 := fun hu => cl302 p17 hu
    let p19 := of_not_ne (fun hu => cl110 p15 hu p18)
    let p20 := fun hu => cl268 hu p19
    let p21 := of_not_ne (fun hu => cl46 p14 p20 hu)
    let p22 := fun hu => cl263 p21 hu
    let p23 := of_not_ne (fun hu => cl54 p13 hu p22)
    let p24 := fun hu => cl223 hu p23
    let p25 := of_not_ne (fun hu => cl26 p12 p24 hu)
    let p26 := fun hu => cl188 hu p25
    let p27 := of_not_ne (fun hu => cl427 p3 hu p4 p11 p26)
    let p28 := fun hu => cl87 p27 hu
    let p29 := fun hu => cl255 hu p27
    let p30 := of_not_ne (fun hu => cl556 p0 hu p2 p28 p24 p29)
    let p31 := fun hu => cl234 hu p30
    let p32 := fun hu => cl212 a1 hu
    let p33 := of_not_ne (fun hu => cl42 p29 hu p32)
    let p34 := fun hu => cl229 hu p33
    let p35 := fun hu => cl239 hu a0
    cl30 p31 p34 p35
  have cl580 : col 27 ≠ 1 → col 5 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl576 hu
    let p1 := fun hu => cl577 hu
    let p2 := fun hu => cl554 hu
    let p3 := of_not_ne (fun hu => cl110 p2 a0 hu)
    let p4 := fun hu => cl269 hu p3
    let p5 := of_not_ne (fun hu => cl46 p1 hu p4)
    let p6 := fun hu => cl578 hu
    let p7 := fun hu => cl579 hu a1
    let p8 := fun hu => cl502 p5 a0 p6 hu p7
    let p9 := fun hu => cl212 a1 hu
    let p10 := of_not_ne (fun hu => cl42 p8 hu p9)
    let p11 := fun hu => cl220 hu p10
    let p12 := fun hu => cl484 hu
    let p13 := fun hu => cl262 p5 hu
    let p14 := of_not_ne (fun hu => cl54 p12 p13 hu)
    let p15 := fun hu => cl224 hu p14
    cl26 p0 p11 p15
  have cl581 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl576 hu
    let p1 := fun hu => cl484 hu
    let p2 := fun hu => cl577 hu
    let p3 := of_not_ne (fun hu => cl580 hu a0)
    let p4 := fun hu => cl268 hu p3
    let p5 := of_not_ne (fun hu => cl46 p2 p4 hu)
    let p6 := fun hu => cl263 p5 hu
    let p7 := of_not_ne (fun hu => cl54 p1 hu p6)
    let p8 := fun hu => cl223 hu p7
    let p9 := fun hu => cl483 hu
    let p10 := of_not_ne (fun hu => cl549 hu)
    let p11 := fun hu => cl301 hu p3
    let p12 := fun hu => cl176 hu a0
    let p13 := fun hu => cl579 hu a0
    let p14 := of_not_ne (fun hu => cl505 p10 hu p11 p12 p13)
    let p15 := fun hu => cl193 hu p14
    let p16 := of_not_ne (fun hu => cl14 p9 p15 hu)
    let p17 := fun hu => cl188 p16 hu
    cl26 p0 p8 p17
  have cl582 : col 5 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl575 hu
    let p1 := fun hu => cl581 hu
    cl22 p0 a0 p1
  have cl584 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl211 hu a0
    cl582 p0
  have cl585 : col 14 = 1 → False := fun a0 =>
    let p0 := fun hu => cl214 hu a0
    cl582 p0
  have cl586 : col 16 ≠ 1 → col 30 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl576 hu
    let p1 := fun hu => cl483 hu
    let p2 := of_not_ne (fun hu => cl549 hu)
    let p3 := fun hu => cl578 hu
    let p4 := of_not_ne (fun hu => cl66 p3 a0 hu)
    let p5 := fun hu => cl182 hu p4
    let p6 := of_not_ne (fun hu => cl505 p2 hu a0 p5 a1)
    let p7 := fun hu => cl193 hu p6
    let p8 := of_not_ne (fun hu => cl14 p1 p7 hu)
    let p9 := fun hu => cl188 p8 hu
    let p10 := of_not_ne (fun hu => cl26 p0 hu p9)
    let p11 := fun hu => cl484 hu
    let p12 := fun hu => cl577 hu
    let p13 := fun hu => cl554 hu
    let p14 := fun hu => cl302 p4 hu
    let p15 := of_not_ne (fun hu => cl110 p13 hu p14)
    let p16 := fun hu => cl268 hu p15
    let p17 := of_not_ne (fun hu => cl46 p12 p16 hu)
    let p18 := fun hu => cl263 p17 hu
    let p19 := of_not_ne (fun hu => cl54 p11 hu p18)
    cl223 p10 p19
  have cl587 : col 30 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl372 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl554 hu
    let p3 := of_not_ne (fun hu => cl586 hu a0)
    let p4 := fun hu => cl301 p3 hu
    let p5 := of_not_ne (fun hu => cl110 p2 p4 hu)
    let p6 := fun hu => cl269 hu p5
    let p7 := fun hu => cl520 hu p6
    let p8 := fun hu => cl585 hu
    let p9 := fun hu => cl565 hu p7 p8
    let p10 := of_not_ne (fun hu => cl122 hu p9 a0)
    let p11 := fun hu => cl577 hu
    let p12 := of_not_ne (fun hu => cl46 p11 hu p6)
    let p13 := fun hu => cl578 hu
    let p14 := fun hu => cl502 p12 p4 p13 hu a0
    let p15 := of_not_ne (fun hu => cl524 p10 p14 hu)
    let p16 := of_not_ne (fun hu => cl562 p15 hu p14)
    let p17 := fun hu => cl187 hu p16
    let p18 := of_not_ne (fun hu => cl14 p1 p17 hu)
    let p19 := fun hu => cl191 p18 hu
    let p20 := of_not_ne (fun hu => cl62 hu p0 p19)
    let p21 := fun hu => cl291 p20 hu
    let p22 := fun hu => cl334 p15 hu
    let p23 := of_not_ne (fun hu => cl102 p21 p22 hu)
    let p24 := of_not_ne (fun hu => cl549 hu)
    let p25 := fun hu => cl298 p3 hu
    let p26 := of_not_ne (fun hu => cl474 p24 p25 hu p21)
    cl353 p23 p26
  have cl590 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl338 a0 hu
    cl587 p0
  have cl600 : col 16 = 1 → False := fun a0 =>
    let p0 := fun hu => cl298 a0 hu
    let p1 := fun hu => cl567 hu p0
    cl587 p1
  have cl602 : col 16 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl578 hu
    let p1 := fun hu => cl600 hu
    cl66 p0 p1 a0
  have cl606 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl302 hu a0
    cl602 p0
  have cl609 : col 27 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl554 hu
    let p1 := fun hu => cl606 hu
    cl110 p0 a0 p1
  have cl611 : col 11 = 1 → False := fun a0 =>
    let p0 := fun hu => cl268 a0 hu
    cl609 p0
  have cl613 : col 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl577 hu
    let p1 := fun hu => cl611 hu
    cl46 p0 p1 a0
  have cl618 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl263 hu a0
    cl613 p0
  have cl621 : col 13 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl484 hu
    let p1 := fun hu => cl618 hu
    cl54 p0 a0 p1
  have cl624 : col 6 = 1 → False := fun a0 =>
    let p0 := fun hu => cl223 a0 hu
    cl621 p0
  have cl625 : col 6 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl576 hu
    let p1 := fun hu => cl624 hu
    cl26 p0 p1 a0
  have cl626 : col 10 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl625 hu)
    let p1 := fun hu => cl584 hu
    let p2 := of_not_ne (fun hu => cl42 a0 p1 hu)
    cl221 p0 p2
  have cl627 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl188 a0 hu
    cl625 p0
  have cl630 : col 21 = 0 → False := fun a0 =>
    let p0 := fun hu => cl255 hu a0
    cl626 p0
  have cl631 : col 3 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl627 hu
    cl14 p0 a0 p1
  have cl632 : False := 
    let p0 := of_not_ne (fun hu => cl631 hu)
    let p1 := fun hu => cl630 hu
    let p2 := fun hu => cl590 hu
    let p3 := of_not_ne (fun hu => cl86 p1 hu p2)
    cl193 p0 p3
  exact cl632
