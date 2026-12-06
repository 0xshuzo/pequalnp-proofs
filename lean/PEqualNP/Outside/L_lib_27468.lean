import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27468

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

end PEqualNP.Outside.L_lib_27468

open PEqualNP.Outside.L_lib_27468 in
theorem PEqualNP.Outside.L_lib_27468 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 25), (0, 32), (0, 37), (1, 5), (1, 24), (1, 33), (2, 4), (2, 26), (2, 35), (3, 5), (3, 8), (3, 31), (3, 34), (3, 36), (4, 15), (4, 22), (4, 34), (5, 24), (5, 34), (5, 36), (6, 12), (6, 23), (6, 29), (6, 35), (7, 11), (7, 25), (7, 30), (7, 38), (8, 28), (8, 33), (9, 22), (9, 26), (9, 29), (10, 27), (10, 30), (10, 37), (11, 13), (11, 15), (11, 27), (12, 18), (12, 26), (13, 16), (13, 20), (13, 38), (14, 22), (14, 26), (14, 34), (15, 19), (15, 32), (16, 32), (16, 37), (17, 26), (17, 29), (17, 35), (18, 22), (18, 25), (18, 29), (19, 27), (19, 30), (19, 38), (20, 27), (20, 37), (21, 25), (21, 30), (21, 37), (23, 24), (23, 26), (24, 28), (24, 33), (25, 26), (28, 31), (31, 36), (32, 38), (34, 35)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 3) (col0 5) (col0 n)
  have h : ∀ e ∈ [(0, 25), (0, 32), (0, 37), (1, 5), (1, 24), (1, 33), (2, 4), (2, 26), (2, 35), (3, 5), (3, 8), (3, 31), (3, 34), (3, 36), (4, 15), (4, 22), (4, 34), (5, 24), (5, 34), (5, 36), (6, 12), (6, 23), (6, 29), (6, 35), (7, 11), (7, 25), (7, 30), (7, 38), (8, 28), (8, 33), (9, 22), (9, 26), (9, 29), (10, 27), (10, 30), (10, 37), (11, 13), (11, 15), (11, 27), (12, 18), (12, 26), (13, 16), (13, 20), (13, 38), (14, 22), (14, 26), (14, 34), (15, 19), (15, 32), (16, 32), (16, 37), (17, 26), (17, 29), (17, 35), (18, 22), (18, 25), (18, 29), (19, 27), (19, 30), (19, 38), (20, 27), (20, 37), (21, 25), (21, 30), (21, 37), (23, 24), (23, 26), (24, 28), (24, 33), (25, 26), (28, 31), (31, 36), (32, 38), (34, 35)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 3) (col0 5) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 3 = 0 := perm_left (col0 3) (col0 5)
  have cv0 : col 5 = 1 := perm_right (col0 3) (col0 5) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨e7, h⟩ := peel h
  have ⟨e8, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e73 := (peel h).1
  have cl0 : col 3 ≠ 0 → False := fun h => h cu0
  have cl1 : col 5 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl40 : col 9 = 0 → col 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl47 : col 11 = 0 → col 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl55 : col 13 = 0 → col 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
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
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl108 : col 26 = 0 → col 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl111 : col 27 = 0 → col 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl125 : col 30 = 1 → col 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 0 = 0 → col 25 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl159 : col 0 = 1 → col 25 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl160 : col 0 = 2 → col 25 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl161 : col 0 = 0 → col 32 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl162 : col 0 = 1 → col 32 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl163 : col 0 = 2 → col 32 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl164 : col 0 = 0 → col 37 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl165 : col 0 = 1 → col 37 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl166 : col 0 = 2 → col 37 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl168 : col 1 = 1 → col 5 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl170 : col 1 = 0 → col 24 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl172 : col 1 = 2 → col 24 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl173 : col 1 = 0 → col 33 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl175 : col 1 = 2 → col 33 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl176 : col 2 = 0 → col 4 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl177 : col 2 = 1 → col 4 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl181 : col 2 = 2 → col 26 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl182 : col 2 = 0 → col 35 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl183 : col 2 = 1 → col 35 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl188 : col 3 = 0 → col 8 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl191 : col 3 = 0 → col 31 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl194 : col 3 = 0 → col 34 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl197 : col 3 = 0 → col 36 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl200 : col 4 = 0 → col 15 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl201 : col 4 = 1 → col 15 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl203 : col 4 = 0 → col 22 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl204 : col 4 = 1 → col 22 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl208 : col 4 = 2 → col 34 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl210 : col 5 = 1 → col 24 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl213 : col 5 = 1 → col 34 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl216 : col 5 = 1 → col 36 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl218 : col 6 = 0 → col 12 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl219 : col 6 = 1 → col 12 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl220 : col 6 = 2 → col 12 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl221 : col 6 = 0 → col 23 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl222 : col 6 = 1 → col 23 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl224 : col 6 = 0 → col 29 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl225 : col 6 = 1 → col 29 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl226 : col 6 = 2 → col 29 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl227 : col 6 = 0 → col 35 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl228 : col 6 = 1 → col 35 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl230 : col 7 = 0 → col 11 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl231 : col 7 = 1 → col 11 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl232 : col 7 = 2 → col 11 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl233 : col 7 = 0 → col 25 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl234 : col 7 = 1 → col 25 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl236 : col 7 = 0 → col 30 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl237 : col 7 = 1 → col 30 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl238 : col 7 = 2 → col 30 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl239 : col 7 = 0 → col 38 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl240 : col 7 = 1 → col 38 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl241 : col 7 = 2 → col 38 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl244 : col 8 = 2 → col 28 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl246 : col 8 = 1 → col 33 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl248 : col 9 = 0 → col 22 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl249 : col 9 = 1 → col 22 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl250 : col 9 = 2 → col 22 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl251 : col 9 = 0 → col 26 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl252 : col 9 = 1 → col 26 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl253 : col 9 = 2 → col 26 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl254 : col 9 = 0 → col 29 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl255 : col 9 = 1 → col 29 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl257 : col 10 = 0 → col 27 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl258 : col 10 = 1 → col 27 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl259 : col 10 = 2 → col 27 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl260 : col 10 = 0 → col 30 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl261 : col 10 = 1 → col 30 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl262 : col 10 = 2 → col 30 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl263 : col 10 = 0 → col 37 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl264 : col 10 = 1 → col 37 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl265 : col 10 = 2 → col 37 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl266 : col 11 = 0 → col 13 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl267 : col 11 = 1 → col 13 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl268 : col 11 = 2 → col 13 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl269 : col 11 = 0 → col 15 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl270 : col 11 = 1 → col 15 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl271 : col 11 = 2 → col 15 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl272 : col 11 = 0 → col 27 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl273 : col 11 = 1 → col 27 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl274 : col 11 = 2 → col 27 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl275 : col 12 = 0 → col 18 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl276 : col 12 = 1 → col 18 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl278 : col 12 = 0 → col 26 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl279 : col 12 = 1 → col 26 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl280 : col 12 = 2 → col 26 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl281 : col 13 = 0 → col 16 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl282 : col 13 = 1 → col 16 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl283 : col 13 = 2 → col 16 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl284 : col 13 = 0 → col 20 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl285 : col 13 = 1 → col 20 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl286 : col 13 = 2 → col 20 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl287 : col 13 = 0 → col 38 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl288 : col 13 = 1 → col 38 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl289 : col 13 = 2 → col 38 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl290 : col 14 = 0 → col 22 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl291 : col 14 = 1 → col 22 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl293 : col 14 = 0 → col 26 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl294 : col 14 = 1 → col 26 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl298 : col 14 = 2 → col 34 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl299 : col 15 = 0 → col 19 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl300 : col 15 = 1 → col 19 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl301 : col 15 = 2 → col 19 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl302 : col 15 = 0 → col 32 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl303 : col 15 = 1 → col 32 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl304 : col 15 = 2 → col 32 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl305 : col 16 = 0 → col 32 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl306 : col 16 = 1 → col 32 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl307 : col 16 = 2 → col 32 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl308 : col 16 = 0 → col 37 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl309 : col 16 = 1 → col 37 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl310 : col 16 = 2 → col 37 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl311 : col 17 = 0 → col 26 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl312 : col 17 = 1 → col 26 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl313 : col 17 = 2 → col 26 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl314 : col 17 = 0 → col 29 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl315 : col 17 = 1 → col 29 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl316 : col 17 = 2 → col 29 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl317 : col 17 = 0 → col 35 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl318 : col 17 = 1 → col 35 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl320 : col 18 = 0 → col 22 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl321 : col 18 = 1 → col 22 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl322 : col 18 = 2 → col 22 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl323 : col 18 = 0 → col 25 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl324 : col 18 = 1 → col 25 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl325 : col 18 = 2 → col 25 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl326 : col 18 = 0 → col 29 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl327 : col 18 = 1 → col 29 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl328 : col 18 = 2 → col 29 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl329 : col 19 = 0 → col 27 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl330 : col 19 = 1 → col 27 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl331 : col 19 = 2 → col 27 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl332 : col 19 = 0 → col 30 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl333 : col 19 = 1 → col 30 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl334 : col 19 = 2 → col 30 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl335 : col 19 = 0 → col 38 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl336 : col 19 = 1 → col 38 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl337 : col 19 = 2 → col 38 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl338 : col 20 = 0 → col 27 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl339 : col 20 = 1 → col 27 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl340 : col 20 = 2 → col 27 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl341 : col 20 = 0 → col 37 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl342 : col 20 = 1 → col 37 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl343 : col 20 = 2 → col 37 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl344 : col 21 = 0 → col 25 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl345 : col 21 = 1 → col 25 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl347 : col 21 = 0 → col 30 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl348 : col 21 = 1 → col 30 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl349 : col 21 = 2 → col 30 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl350 : col 21 = 0 → col 37 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl351 : col 21 = 1 → col 37 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl352 : col 21 = 2 → col 37 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl355 : col 23 = 2 → col 24 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl356 : col 23 = 0 → col 26 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl357 : col 23 = 1 → col 26 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl359 : col 24 = 0 → col 28 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl362 : col 24 = 0 → col 33 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl364 : col 24 = 2 → col 33 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl365 : col 25 = 0 → col 26 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl366 : col 25 = 1 → col 26 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl367 : col 25 = 2 → col 26 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl369 : col 28 = 1 → col 31 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl373 : col 31 = 2 → col 36 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl374 : col 32 = 0 → col 38 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl375 : col 32 = 1 → col 38 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl376 : col 32 = 2 → col 38 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl379 : col 34 = 2 → col 35 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl384 : col 1 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl168 a0 p0
  have cl385 : col 8 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl188 p0 a0
  have cl386 : col 31 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl191 p0 a0
  have cl387 : col 34 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl194 p0 a0
  have cl388 : col 36 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl197 p0 a0
  have cl389 : col 24 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl210 p0 a0
  have cl390 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl213 p0 a0
  have cl391 : col 34 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl390 hu
    cl138 p0 p1 a0
  have cl392 : col 4 = 2 → False := fun a0 =>
    let p0 := fun hu => cl208 a0 hu
    cl391 p0
  have cl393 : col 36 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl216 p0 a0
  have cl394 : col 36 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl393 hu
    cl146 p0 p1 a0
  have cl395 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl298 a0 hu
    cl391 p0
  have cl396 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl373 a0 hu
    cl394 p0
  have cl397 : col 31 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl386 hu
    let p1 := fun hu => cl396 hu
    cl126 p0 a0 p1
  have cl398 : col 28 = 1 → False := fun a0 =>
    let p0 := fun hu => cl369 a0 hu
    cl397 p0
  have cl399 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl379 hu a0
    cl391 p0
  have cl400 : col 33 = 2 → False := fun a0 =>
    let p0 := fun hu => cl384 hu
    let p1 := fun hu => cl175 hu a0
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl389 hu
    let p4 := fun hu => cl364 hu a0
    let p5 := of_not_ne (fun hu => cl98 hu p3 p4)
    cl170 p2 p5
  have cl401 : col 33 = 0 → False := fun a0 =>
    let p0 := fun hu => cl173 hu a0
    let p1 := fun hu => cl384 hu
    let p2 := of_not_ne (fun hu => cl6 p0 p1 hu)
    let p3 := fun hu => cl362 hu a0
    let p4 := fun hu => cl389 hu
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    cl172 p2 p5
  have cl402 : col 33 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl401 hu
    let p1 := fun hu => cl400 hu
    cl134 p0 a0 p1
  have cl403 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl246 a0 hu
    cl402 p0
  have cl404 : col 8 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl385 hu
    let p1 := fun hu => cl403 hu
    cl34 p0 p1 a0
  have cl405 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl244 hu a0
    cl404 p0
  have cl406 : col 28 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl398 hu
    let p1 := fun hu => cl405 hu
    cl114 a0 p0 p1
  have cl407 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl359 a0 hu
    cl406 p0
  have cl408 : col 24 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl407 hu
    let p1 := fun hu => cl389 hu
    cl98 p0 p1 a0
  have cl410 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl355 a0 hu
    cl408 p0
  have cl412 : col 11 = 2 → col 27 ≠ 0 → col 15 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl271 a0 hu
    let p1 := of_not_ne (fun hu => cl62 hu a2 p0)
    let p2 := fun hu => cl299 p1 hu
    let p3 := fun hu => cl274 a0 hu
    let p4 := of_not_ne (fun hu => cl110 a1 hu p3)
    let p5 := fun hu => cl330 hu p4
    cl78 p2 p5 a3
  have cl413 : col 29 = 2 → col 26 ≠ 2 → col 35 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl228 hu a2
    let p1 := fun hu => cl226 hu a0
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl221 p2 hu
    let p4 := fun hu => cl410 hu
    let p5 := of_not_ne (fun hu => cl94 p3 hu p4)
    let p6 := fun hu => cl318 hu a2
    let p7 := fun hu => cl316 hu a0
    let p8 := of_not_ne (fun hu => cl70 hu p6 p7)
    let p9 := fun hu => cl311 p8 hu
    let p10 := of_not_ne (fun hu => cl106 p9 hu a1)
    cl357 p5 p10
  have cl414 : col 26 = 1 → col 29 ≠ 2 → col 18 ≠ 2 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl279 hu a0
    let p1 := fun hu => cl357 hu a0
    let p2 := fun hu => cl410 hu
    let p3 := of_not_ne (fun hu => cl94 hu p1 p2)
    let p4 := fun hu => cl221 hu p3
    let p5 := of_not_ne (fun hu => cl26 p4 a3 hu)
    let p6 := fun hu => cl220 p5 hu
    let p7 := of_not_ne (fun hu => cl50 hu p0 p6)
    let p8 := fun hu => cl275 p7 hu
    let p9 := of_not_ne (fun hu => cl74 p8 hu a2)
    let p10 := fun hu => cl327 p9 hu
    let p11 := of_not_ne (fun hu => cl118 hu p10 a1)
    let p12 := fun hu => cl254 hu p11
    let p13 := fun hu => cl252 hu a0
    let p14 := fun hu => cl294 hu a0
    let p15 := fun hu => cl395 hu
    let p16 := of_not_ne (fun hu => cl58 hu p14 p15)
    let p17 := fun hu => cl290 p16 hu
    let p18 := fun hu => cl321 p9 hu
    let p19 := of_not_ne (fun hu => cl90 p17 p18 hu)
    let p20 := fun hu => cl250 hu p19
    cl38 p12 p13 p20
  have cl415 : col 18 = 0 → col 22 ≠ 1 → col 9 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl326 a0 hu
    let p1 := of_not_ne (fun hu => cl118 p0 hu a3)
    let p2 := fun hu => cl255 hu p1
    let p3 := fun hu => cl320 a0 hu
    let p4 := of_not_ne (fun hu => cl90 p3 a1 hu)
    let p5 := fun hu => cl250 hu p4
    cl38 a2 p2 p5
  have cl416 : col 25 = 2 → col 35 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl367 a0 hu
    let p1 := fun hu => cl413 hu p0 a1
    let p2 := fun hu => cl325 hu a0
    let p3 := fun hu => cl228 hu a1
    let p4 := fun hu => cl414 hu p1 p2 p3
    let p5 := of_not_ne (fun hu => cl106 hu p4 p0)
    let p6 := fun hu => cl293 hu p5
    let p7 := fun hu => cl395 hu
    let p8 := of_not_ne (fun hu => cl58 p6 hu p7)
    let p9 := fun hu => cl291 p8 hu
    let p10 := fun hu => cl251 hu p5
    let p11 := fun hu => cl415 hu p9 p10 p1
    let p12 := of_not_ne (fun hu => cl74 p11 hu p2)
    let p13 := fun hu => cl327 p12 hu
    let p14 := of_not_ne (fun hu => cl118 hu p13 p1)
    let p15 := fun hu => cl224 hu p14
    let p16 := fun hu => cl278 hu p5
    let p17 := fun hu => cl276 hu p12
    let p18 := of_not_ne (fun hu => cl50 p16 p17 hu)
    let p19 := fun hu => cl220 hu p18
    cl26 p15 p3 p19
  have cl417 : col 18 ≠ 2 → col 29 = 0 → col 26 ≠ 2 → col 29 ≠ 2 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl414 hu a3 a0 a4
    let p1 := of_not_ne (fun hu => cl106 hu p0 a2)
    let p2 := fun hu => cl278 hu p1
    let p3 := fun hu => cl326 hu a1
    let p4 := of_not_ne (fun hu => cl74 p3 hu a0)
    let p5 := fun hu => cl276 hu p4
    let p6 := fun hu => cl224 hu a1
    let p7 := of_not_ne (fun hu => cl26 p6 a4 hu)
    let p8 := fun hu => cl220 p7 hu
    cl50 p2 p5 p8
  have cl418 : col 22 = 0 → col 26 ≠ 2 → col 25 ≠ 2 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl290 hu a0
    let p1 := fun hu => cl395 hu
    let p2 := of_not_ne (fun hu => cl58 p0 hu p1)
    let p3 := fun hu => cl294 p2 hu
    let p4 := of_not_ne (fun hu => cl106 hu p3 a1)
    let p5 := fun hu => cl365 hu p4
    let p6 := of_not_ne (fun hu => cl102 p5 hu a2)
    let p7 := fun hu => cl234 hu p6
    let p8 := fun hu => cl241 hu a4
    let p9 := of_not_ne (fun hu => cl30 hu p7 p8)
    let p10 := fun hu => cl230 p9 hu
    let p11 := fun hu => cl159 hu p6
    let p12 := fun hu => cl166 hu a3
    let p13 := of_not_ne (fun hu => cl2 hu p11 p12)
    let p14 := fun hu => cl161 p13 hu
    let p15 := fun hu => cl376 hu a4
    let p16 := of_not_ne (fun hu => cl130 p14 hu p15)
    let p17 := fun hu => cl306 hu p16
    let p18 := fun hu => cl310 hu a3
    let p19 := of_not_ne (fun hu => cl66 hu p17 p18)
    let p20 := fun hu => cl281 hu p19
    let p21 := fun hu => cl289 hu a4
    let p22 := of_not_ne (fun hu => cl54 p20 hu p21)
    let p23 := fun hu => cl267 hu p22
    let p24 := of_not_ne (fun hu => cl46 p10 p23 hu)
    let p25 := fun hu => cl285 p22 hu
    let p26 := fun hu => cl343 hu a3
    let p27 := of_not_ne (fun hu => cl82 hu p25 p26)
    let p28 := fun hu => cl338 p27 hu
    let p29 := fun hu => cl203 hu a0
    let p30 := fun hu => cl392 hu
    let p31 := of_not_ne (fun hu => cl18 p29 hu p30)
    let p32 := fun hu => cl201 p31 hu
    let p33 := fun hu => cl337 hu a4
    cl412 p24 p28 p32 p33
  have cl419 : col 22 = 1 → col 26 ≠ 2 → col 25 ≠ 2 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl291 hu a0
    let p1 := fun hu => cl395 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl293 p2 hu
    let p4 := of_not_ne (fun hu => cl106 p3 hu a1)
    let p5 := fun hu => cl366 hu p4
    let p6 := of_not_ne (fun hu => cl102 hu p5 a2)
    let p7 := fun hu => cl158 hu p6
    let p8 := fun hu => cl166 hu a3
    let p9 := of_not_ne (fun hu => cl2 p7 hu p8)
    let p10 := fun hu => cl162 p9 hu
    let p11 := fun hu => cl376 hu a4
    let p12 := of_not_ne (fun hu => cl130 hu p10 p11)
    let p13 := fun hu => cl305 hu p12
    let p14 := fun hu => cl310 hu a3
    let p15 := of_not_ne (fun hu => cl66 p13 hu p14)
    let p16 := fun hu => cl282 hu p15
    let p17 := fun hu => cl289 hu a4
    let p18 := of_not_ne (fun hu => cl54 hu p16 p17)
    let p19 := fun hu => cl284 p18 hu
    let p20 := fun hu => cl343 hu a3
    let p21 := of_not_ne (fun hu => cl82 p19 hu p20)
    let p22 := fun hu => cl339 p21 hu
    let p23 := fun hu => cl266 hu p18
    let p24 := fun hu => cl233 hu p6
    let p25 := fun hu => cl241 hu a4
    let p26 := of_not_ne (fun hu => cl30 p24 hu p25)
    let p27 := fun hu => cl231 p26 hu
    let p28 := of_not_ne (fun hu => cl46 p23 p27 hu)
    let p29 := fun hu => cl274 p28 hu
    let p30 := of_not_ne (fun hu => cl110 hu p22 p29)
    let p31 := fun hu => cl329 hu p30
    let p32 := fun hu => cl204 hu a0
    let p33 := fun hu => cl392 hu
    let p34 := of_not_ne (fun hu => cl18 hu p32 p33)
    let p35 := fun hu => cl200 p34 hu
    let p36 := fun hu => cl271 p28 hu
    let p37 := of_not_ne (fun hu => cl62 p35 hu p36)
    let p38 := fun hu => cl300 p37 hu
    let p39 := fun hu => cl337 hu a4
    cl78 p31 p38 p39
  have cl420 : col 26 ≠ 2 → col 29 ≠ 2 → col 35 = 1 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl416 hu a2
    let p1 := fun hu => cl418 hu a0 p0 a3 a4
    let p2 := fun hu => cl419 hu a0 p0 a3 a4
    let p3 := of_not_ne (fun hu => cl90 p1 p2 hu)
    let p4 := fun hu => cl322 hu p3
    let p5 := fun hu => cl228 hu a2
    let p6 := fun hu => cl414 hu a1 p4 p5
    let p7 := of_not_ne (fun hu => cl106 hu p6 a0)
    let p8 := fun hu => cl251 hu p7
    let p9 := fun hu => cl417 p4 hu a0 a1 p5
    let p10 := of_not_ne (fun hu => cl118 p9 hu a1)
    let p11 := fun hu => cl255 hu p10
    let p12 := fun hu => cl250 hu p3
    cl38 p8 p11 p12
  have cl421 : col 29 ≠ 2 → col 35 = 1 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl318 hu a1
    let p1 := of_not_ne (fun hu => cl420 hu a0 a1 a2 a3)
    let p2 := fun hu => cl313 hu p1
    let p3 := of_not_ne (fun hu => cl70 hu p0 p2)
    let p4 := fun hu => cl314 p3 hu
    let p5 := of_not_ne (fun hu => cl118 p4 hu a0)
    let p6 := fun hu => cl327 hu p5
    let p7 := fun hu => cl255 hu p5
    let p8 := fun hu => cl253 hu p1
    let p9 := of_not_ne (fun hu => cl38 hu p7 p8)
    let p10 := fun hu => cl248 p9 hu
    let p11 := fun hu => cl183 hu a1
    let p12 := fun hu => cl181 hu p1
    let p13 := of_not_ne (fun hu => cl10 hu p11 p12)
    let p14 := fun hu => cl176 p13 hu
    let p15 := fun hu => cl392 hu
    let p16 := of_not_ne (fun hu => cl18 p14 hu p15)
    let p17 := fun hu => cl204 p16 hu
    let p18 := of_not_ne (fun hu => cl90 p10 p17 hu)
    let p19 := fun hu => cl322 hu p18
    let p20 := of_not_ne (fun hu => cl74 hu p6 p19)
    let p21 := fun hu => cl323 p20 hu
    let p22 := fun hu => cl416 hu a1
    let p23 := of_not_ne (fun hu => cl102 p21 hu p22)
    let p24 := fun hu => cl234 hu p23
    let p25 := fun hu => cl241 hu a3
    let p26 := of_not_ne (fun hu => cl30 hu p24 p25)
    let p27 := fun hu => cl230 p26 hu
    let p28 := fun hu => cl159 hu p23
    let p29 := fun hu => cl166 hu a2
    let p30 := of_not_ne (fun hu => cl2 hu p28 p29)
    let p31 := fun hu => cl161 p30 hu
    let p32 := fun hu => cl376 hu a3
    let p33 := of_not_ne (fun hu => cl130 p31 hu p32)
    let p34 := fun hu => cl306 hu p33
    let p35 := fun hu => cl310 hu a2
    let p36 := of_not_ne (fun hu => cl66 hu p34 p35)
    let p37 := fun hu => cl281 hu p36
    let p38 := fun hu => cl289 hu a3
    let p39 := of_not_ne (fun hu => cl54 p37 hu p38)
    let p40 := fun hu => cl267 hu p39
    let p41 := of_not_ne (fun hu => cl46 p27 p40 hu)
    let p42 := fun hu => cl285 p39 hu
    let p43 := fun hu => cl343 hu a2
    let p44 := of_not_ne (fun hu => cl82 hu p42 p43)
    let p45 := fun hu => cl338 p44 hu
    let p46 := fun hu => cl201 p16 hu
    let p47 := fun hu => cl337 hu a3
    cl412 p41 p45 p46 p47
  have cl422 : col 35 = 1 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl228 hu a0
    let p1 := of_not_ne (fun hu => cl421 hu a0 a1 a2)
    let p2 := fun hu => cl226 hu p1
    let p3 := of_not_ne (fun hu => cl26 hu p0 p2)
    let p4 := fun hu => cl218 p3 hu
    let p5 := of_not_ne (fun hu => cl413 p1 hu a0)
    let p6 := fun hu => cl280 hu p5
    let p7 := of_not_ne (fun hu => cl50 p4 hu p6)
    let p8 := fun hu => cl276 p7 hu
    let p9 := fun hu => cl328 hu p1
    let p10 := of_not_ne (fun hu => cl74 hu p8 p9)
    let p11 := fun hu => cl323 p10 hu
    let p12 := fun hu => cl416 hu a0
    let p13 := of_not_ne (fun hu => cl102 p11 hu p12)
    let p14 := fun hu => cl234 hu p13
    let p15 := fun hu => cl241 hu a2
    let p16 := of_not_ne (fun hu => cl30 hu p14 p15)
    let p17 := fun hu => cl230 p16 hu
    let p18 := fun hu => cl159 hu p13
    let p19 := fun hu => cl166 hu a1
    let p20 := of_not_ne (fun hu => cl2 hu p18 p19)
    let p21 := fun hu => cl161 p20 hu
    let p22 := fun hu => cl376 hu a2
    let p23 := of_not_ne (fun hu => cl130 p21 hu p22)
    let p24 := fun hu => cl306 hu p23
    let p25 := fun hu => cl310 hu a1
    let p26 := of_not_ne (fun hu => cl66 hu p24 p25)
    let p27 := fun hu => cl281 hu p26
    let p28 := fun hu => cl289 hu a2
    let p29 := of_not_ne (fun hu => cl54 p27 hu p28)
    let p30 := fun hu => cl267 hu p29
    let p31 := of_not_ne (fun hu => cl46 p17 p30 hu)
    let p32 := fun hu => cl285 p29 hu
    let p33 := fun hu => cl343 hu a1
    let p34 := of_not_ne (fun hu => cl82 hu p32 p33)
    let p35 := fun hu => cl338 p34 hu
    let p36 := fun hu => cl183 hu a0
    let p37 := fun hu => cl181 hu p5
    let p38 := of_not_ne (fun hu => cl10 hu p36 p37)
    let p39 := fun hu => cl176 p38 hu
    let p40 := fun hu => cl392 hu
    let p41 := of_not_ne (fun hu => cl18 p39 hu p40)
    let p42 := fun hu => cl201 p41 hu
    let p43 := fun hu => cl337 hu a2
    cl412 p31 p35 p42 p43
  have cl423 : col 25 = 0 → col 15 ≠ 0 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl158 hu a0
    let p1 := fun hu => cl166 hu a2
    let p2 := of_not_ne (fun hu => cl2 p0 hu p1)
    let p3 := fun hu => cl162 p2 hu
    let p4 := fun hu => cl376 hu a3
    let p5 := of_not_ne (fun hu => cl130 hu p3 p4)
    let p6 := fun hu => cl305 hu p5
    let p7 := fun hu => cl310 hu a2
    let p8 := of_not_ne (fun hu => cl66 p6 hu p7)
    let p9 := fun hu => cl282 hu p8
    let p10 := fun hu => cl289 hu a3
    let p11 := of_not_ne (fun hu => cl54 hu p9 p10)
    let p12 := fun hu => cl284 p11 hu
    let p13 := fun hu => cl343 hu a2
    let p14 := of_not_ne (fun hu => cl82 p12 hu p13)
    let p15 := fun hu => cl339 p14 hu
    let p16 := fun hu => cl266 hu p11
    let p17 := fun hu => cl233 hu a0
    let p18 := fun hu => cl241 hu a3
    let p19 := of_not_ne (fun hu => cl30 p17 hu p18)
    let p20 := fun hu => cl231 p19 hu
    let p21 := of_not_ne (fun hu => cl46 p16 p20 hu)
    let p22 := fun hu => cl274 p21 hu
    let p23 := of_not_ne (fun hu => cl110 hu p15 p22)
    let p24 := fun hu => cl329 hu p23
    let p25 := fun hu => cl271 p21 hu
    let p26 := of_not_ne (fun hu => cl62 a1 hu p25)
    let p27 := fun hu => cl300 p26 hu
    let p28 := fun hu => cl337 hu a3
    cl78 p24 p27 p28
  have cl424 : col 26 = 2 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl422 hu a1 a2
    let p1 := fun hu => cl399 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl182 hu p2
    let p4 := fun hu => cl181 hu a0
    let p5 := of_not_ne (fun hu => cl10 p3 hu p4)
    let p6 := fun hu => cl177 p5 hu
    let p7 := fun hu => cl392 hu
    let p8 := of_not_ne (fun hu => cl18 hu p6 p7)
    let p9 := fun hu => cl200 p8 hu
    let p10 := fun hu => cl423 hu p9 a1 a2
    let p11 := fun hu => cl367 hu a0
    let p12 := of_not_ne (fun hu => cl102 p10 hu p11)
    let p13 := fun hu => cl234 hu p12
    let p14 := fun hu => cl241 hu a2
    let p15 := of_not_ne (fun hu => cl30 hu p13 p14)
    let p16 := fun hu => cl230 p15 hu
    let p17 := fun hu => cl159 hu p12
    let p18 := fun hu => cl166 hu a1
    let p19 := of_not_ne (fun hu => cl2 hu p17 p18)
    let p20 := fun hu => cl161 p19 hu
    let p21 := fun hu => cl376 hu a2
    let p22 := of_not_ne (fun hu => cl130 p20 hu p21)
    let p23 := fun hu => cl303 hu p22
    let p24 := of_not_ne (fun hu => cl62 p9 p23 hu)
    let p25 := fun hu => cl271 hu p24
    let p26 := of_not_ne (fun hu => cl46 p16 hu p25)
    let p27 := fun hu => cl306 hu p22
    let p28 := fun hu => cl310 hu a1
    let p29 := of_not_ne (fun hu => cl66 hu p27 p28)
    let p30 := fun hu => cl281 hu p29
    let p31 := fun hu => cl289 hu a2
    let p32 := of_not_ne (fun hu => cl54 p30 hu p31)
    cl267 p26 p32
  have cl425 : col 25 = 1 → col 18 ≠ 2 → col 22 ≠ 1 → col 26 ≠ 2 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl366 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu p0 a3)
    let p2 := fun hu => cl356 hu p1
    let p3 := fun hu => cl410 hu
    let p4 := of_not_ne (fun hu => cl94 p2 hu p3)
    let p5 := fun hu => cl222 hu p4
    let p6 := fun hu => cl324 hu a0
    let p7 := of_not_ne (fun hu => cl74 hu p6 a1)
    let p8 := fun hu => cl251 hu p1
    let p9 := of_not_ne (fun hu => cl415 p7 a2 p8 hu)
    let p10 := fun hu => cl226 hu p9
    cl26 a4 p5 p10
  have cl426 : col 25 = 0 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl423 a0 hu a1 a2)
    let p1 := fun hu => cl302 p0 hu
    let p2 := fun hu => cl158 hu a0
    let p3 := fun hu => cl166 hu a1
    let p4 := of_not_ne (fun hu => cl2 p2 hu p3)
    let p5 := fun hu => cl162 p4 hu
    let p6 := fun hu => cl376 hu a2
    cl130 p1 p5 p6
  have cl427 : col 25 ≠ 2 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl426 hu a1 a2
    let p1 := of_not_ne (fun hu => cl102 p0 hu a0)
    let p2 := fun hu => cl424 hu a1 a2
    let p3 := fun hu => cl419 hu p2 a0 a1 a2
    let p4 := fun hu => cl422 hu a1 a2
    let p5 := fun hu => cl399 hu
    let p6 := of_not_ne (fun hu => cl142 hu p4 p5)
    let p7 := fun hu => cl227 hu p6
    let p8 := of_not_ne (fun hu => cl425 p1 hu p3 p2 p7)
    let p9 := fun hu => cl418 hu p2 a0 a1 a2
    let p10 := of_not_ne (fun hu => cl90 p9 p3 hu)
    cl322 p8 p10
  have cl428 : col 29 = 2 → col 26 ≠ 2 → col 17 ≠ 0 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl226 hu a0
    let p1 := of_not_ne (fun hu => cl26 a3 hu p0)
    let p2 := fun hu => cl222 p1 hu
    let p3 := fun hu => cl410 hu
    let p4 := of_not_ne (fun hu => cl94 hu p2 p3)
    let p5 := fun hu => cl316 hu a0
    let p6 := of_not_ne (fun hu => cl70 a2 hu p5)
    let p7 := fun hu => cl312 p6 hu
    let p8 := of_not_ne (fun hu => cl106 hu p7 a1)
    cl356 p4 p8
  have cl429 : col 6 = 1 → col 9 ≠ 2 → col 29 ≠ 2 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl225 a0 hu
    let p1 := of_not_ne (fun hu => cl118 hu p0 a2)
    let p2 := fun hu => cl254 hu p1
    let p3 := of_not_ne (fun hu => cl38 p2 hu a1)
    let p4 := fun hu => cl222 a0 hu
    let p5 := fun hu => cl410 hu
    let p6 := of_not_ne (fun hu => cl94 hu p4 p5)
    let p7 := fun hu => cl356 p6 hu
    let p8 := of_not_ne (fun hu => cl106 p7 hu a3)
    cl252 p3 p8
  have cl430 : col 9 ≠ 2 → col 29 ≠ 2 → col 18 ≠ 2 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl429 hu a0 a1 a3
    let p1 := fun hu => cl414 hu a1 a2 p0
    let p2 := of_not_ne (fun hu => cl106 hu p1 a3)
    let p3 := fun hu => cl251 hu p2
    let p4 := fun hu => cl417 a2 hu a3 a1 p0
    let p5 := of_not_ne (fun hu => cl118 p4 hu a1)
    let p6 := fun hu => cl255 hu p5
    cl38 p3 p6 a0
  have cl431 : col 22 ≠ 1 → col 29 ≠ 2 → col 18 ≠ 2 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl430 hu a1 a2 a3)
    let p1 := fun hu => cl250 p0 hu
    let p2 := of_not_ne (fun hu => cl90 hu a0 p1)
    let p3 := fun hu => cl290 hu p2
    let p4 := fun hu => cl395 hu
    let p5 := of_not_ne (fun hu => cl58 p3 hu p4)
    let p6 := fun hu => cl294 p5 hu
    let p7 := of_not_ne (fun hu => cl106 hu p6 a3)
    let p8 := fun hu => cl356 hu p7
    let p9 := fun hu => cl40 hu p0
    let p10 := fun hu => cl415 hu a0 p9 a1
    let p11 := of_not_ne (fun hu => cl74 p10 hu a2)
    let p12 := fun hu => cl327 p11 hu
    let p13 := of_not_ne (fun hu => cl118 hu p12 a1)
    let p14 := of_not_ne (fun hu => cl417 a2 p13 a3 a1 hu)
    let p15 := fun hu => cl222 p14 hu
    let p16 := fun hu => cl410 hu
    cl94 p8 p15 p16
  have cl432 : col 29 ≠ 2 → col 26 ≠ 2 → col 18 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl431 hu a0 a2 a1)
    let p1 := fun hu => cl291 hu p0
    let p2 := fun hu => cl395 hu
    let p3 := of_not_ne (fun hu => cl58 hu p1 p2)
    let p4 := fun hu => cl293 p3 hu
    let p5 := of_not_ne (fun hu => cl106 p4 hu a1)
    let p6 := fun hu => cl321 hu p0
    let p7 := of_not_ne (fun hu => cl74 hu p6 a2)
    let p8 := fun hu => cl326 p7 hu
    let p9 := of_not_ne (fun hu => cl118 p8 hu a0)
    let p10 := fun hu => cl225 hu p9
    cl414 p5 a0 a2 p10
  have cl433 : col 37 = 2 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl424 hu a0 a1
    let p1 := fun hu => cl422 hu a0 a1
    let p2 := fun hu => cl399 hu
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl317 hu p3
    let p5 := fun hu => cl227 hu p3
    let p6 := fun hu => cl428 hu p0 p4 p5
    let p7 := of_not_ne (fun hu => cl427 hu a0 a1)
    let p8 := fun hu => cl325 hu p7
    cl432 p6 p0 p8
  have cl434 : col 27 = 1 → col 10 ≠ 0 → col 30 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl330 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu p0 a3)
    let p2 := fun hu => cl332 p1 hu
    let p3 := fun hu => cl258 hu a0
    let p4 := of_not_ne (fun hu => cl42 a1 p3 hu)
    let p5 := fun hu => cl262 p4 hu
    cl122 p2 a2 p5
  have cl435 : col 27 = 2 → col 20 ≠ 0 → col 11 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl274 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a2 p0)
    let p2 := fun hu => cl266 p1 hu
    let p3 := fun hu => cl340 hu a0
    let p4 := of_not_ne (fun hu => cl82 a1 hu p3)
    let p5 := fun hu => cl285 hu p4
    cl54 p2 p5 a3
  have cl436 : col 27 = 0 → col 15 ≠ 0 → col 11 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl329 hu a0
    let p1 := of_not_ne (fun hu => cl78 p0 hu a3)
    let p2 := fun hu => cl300 hu p1
    let p3 := fun hu => cl272 hu a0
    let p4 := of_not_ne (fun hu => cl46 p3 a2 hu)
    let p5 := fun hu => cl271 p4 hu
    cl62 a1 p2 p5
  have cl437 : col 10 = 0 → col 30 ≠ 1 → col 21 ≠ 0 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl263 a0 hu
    let p1 := of_not_ne (fun hu => cl150 p0 hu a3)
    let p2 := fun hu => cl351 hu p1
    let p3 := fun hu => cl260 a0 hu
    let p4 := of_not_ne (fun hu => cl122 p3 a1 hu)
    let p5 := fun hu => cl349 hu p4
    cl86 a2 p2 p5
  have cl438 : col 26 = 1 → col 18 = 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl294 hu a0
    let p1 := fun hu => cl395 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl290 p2 hu
    let p4 := fun hu => cl322 a1 hu
    let p5 := of_not_ne (fun hu => cl90 p3 hu p4)
    let p6 := fun hu => cl204 hu p5
    let p7 := fun hu => cl392 hu
    let p8 := of_not_ne (fun hu => cl18 hu p6 p7)
    let p9 := fun hu => cl200 p8 hu
    let p10 := fun hu => cl366 hu a0
    let p11 := fun hu => cl325 a1 hu
    let p12 := of_not_ne (fun hu => cl102 hu p10 p11)
    let p13 := fun hu => cl233 hu p12
    let p14 := fun hu => cl241 hu a2
    let p15 := of_not_ne (fun hu => cl30 p13 hu p14)
    let p16 := fun hu => cl231 p15 hu
    let p17 := fun hu => cl337 hu a2
    let p18 := fun hu => cl436 hu p9 p16 p17
    let p19 := fun hu => cl237 p15 hu
    let p20 := fun hu => cl344 hu p12
    let p21 := fun hu => cl427 p11 hu a2
    let p22 := fun hu => cl437 hu p19 p20 p21
    let p23 := fun hu => cl434 hu p22 p19 p17
    let p24 := of_not_ne (fun hu => cl110 p18 p23 hu)
    let p25 := fun hu => cl289 hu a2
    let p26 := of_not_ne (fun hu => cl435 p24 hu p16 p25)
    let p27 := fun hu => cl341 p26 hu
    let p28 := fun hu => cl259 hu p24
    let p29 := of_not_ne (fun hu => cl42 p22 hu p28)
    let p30 := fun hu => cl264 p29 hu
    cl150 p27 p30 p21
  have cl439 : col 27 ≠ 0 → col 20 ≠ 1 → col 27 ≠ 1 → col 15 ≠ 1 → col 11 ≠ 0 → col 38 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl110 a0 a2 hu)
    let p1 := fun hu => cl340 hu p0
    let p2 := of_not_ne (fun hu => cl82 hu a1 p1)
    let p3 := fun hu => cl284 hu p2
    let p4 := fun hu => cl274 hu p0
    let p5 := of_not_ne (fun hu => cl46 a4 hu p4)
    let p6 := fun hu => cl267 p5 hu
    let p7 := fun hu => cl289 hu a5
    cl54 p3 p6 p7
  have cl440 : col 37 = 1 → col 27 ≠ 1 → col 15 ≠ 1 → col 30 ≠ 0 → col 11 ≠ 0 → col 38 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl342 hu a0
    let p1 := of_not_ne (fun hu => cl439 hu p0 a1 a2 a4 a5)
    let p2 := fun hu => cl329 hu p1
    let p3 := fun hu => cl337 hu a5
    let p4 := of_not_ne (fun hu => cl78 p2 hu p3)
    let p5 := fun hu => cl333 p4 hu
    let p6 := fun hu => cl257 hu p1
    let p7 := fun hu => cl264 hu a0
    let p8 := of_not_ne (fun hu => cl42 p6 p7 hu)
    let p9 := fun hu => cl262 p8 hu
    cl122 a3 p5 p9
  have cl441 : col 27 ≠ 1 → col 15 ≠ 1 → col 30 ≠ 0 → col 11 ≠ 0 → col 21 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl440 hu a0 a1 a2 a3 a5
    let p1 := fun hu => cl433 hu a5
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl350 hu p2
    let p4 := of_not_ne (fun hu => cl86 p3 a4 hu)
    let p5 := fun hu => cl349 p4 hu
    let p6 := of_not_ne (fun hu => cl122 a2 hu p5)
    let p7 := fun hu => cl333 hu p6
    let p8 := fun hu => cl337 hu a5
    let p9 := of_not_ne (fun hu => cl78 hu p7 p8)
    let p10 := fun hu => cl329 p9 hu
    let p11 := fun hu => cl263 hu p2
    let p12 := fun hu => cl261 hu p6
    let p13 := of_not_ne (fun hu => cl42 p11 p12 hu)
    let p14 := fun hu => cl259 p13 hu
    cl110 p10 a0 p14
  have cl442 : col 18 = 2 → col 26 ≠ 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl438 hu a0 a2
    let p1 := of_not_ne (fun hu => cl106 hu p0 a1)
    let p2 := fun hu => cl365 hu p1
    let p3 := fun hu => cl325 a0 hu
    let p4 := of_not_ne (fun hu => cl102 p2 hu p3)
    let p5 := fun hu => cl234 hu p4
    let p6 := fun hu => cl241 hu a2
    let p7 := of_not_ne (fun hu => cl30 hu p5 p6)
    let p8 := fun hu => cl230 p7 hu
    let p9 := fun hu => cl293 hu p1
    let p10 := fun hu => cl395 hu
    let p11 := of_not_ne (fun hu => cl58 p9 hu p10)
    let p12 := fun hu => cl291 p11 hu
    let p13 := fun hu => cl322 a0 hu
    let p14 := of_not_ne (fun hu => cl90 hu p12 p13)
    let p15 := fun hu => cl203 hu p14
    let p16 := fun hu => cl392 hu
    let p17 := of_not_ne (fun hu => cl18 p15 hu p16)
    let p18 := fun hu => cl201 p17 hu
    let p19 := fun hu => cl236 p7 hu
    let p20 := fun hu => cl345 hu p4
    let p21 := of_not_ne (fun hu => cl441 hu p18 p19 p8 p20 a2)
    let p22 := fun hu => cl273 hu p21
    let p23 := fun hu => cl111 hu p21
    let p24 := fun hu => cl337 hu a2
    let p25 := fun hu => cl412 hu p23 p18 p24
    cl46 p8 p22 p25
  have cl443 : col 29 = 2 → col 26 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl413 a0 a1 hu
    let p1 := fun hu => cl399 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl317 hu p2
    let p4 := fun hu => cl227 hu p2
    cl428 a0 a1 p3 p4
  have cl444 : col 18 ≠ 2 → col 26 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl432 hu a1 a0)
    cl443 p0 a1
  have cl445 : col 26 ≠ 2 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl442 hu a0 a1
    cl444 p0 a0
  have cl446 : col 6 = 1 → col 18 ≠ 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl228 a0 hu
    let p1 := fun hu => cl399 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl182 hu p2
    let p4 := of_not_ne (fun hu => cl444 a1 hu)
    let p5 := fun hu => cl181 hu p4
    let p6 := of_not_ne (fun hu => cl10 p3 hu p5)
    let p7 := fun hu => cl177 p6 hu
    let p8 := fun hu => cl392 hu
    let p9 := of_not_ne (fun hu => cl18 hu p7 p8)
    let p10 := fun hu => cl200 p9 hu
    let p11 := fun hu => cl219 a0 hu
    let p12 := fun hu => cl280 hu p4
    let p13 := of_not_ne (fun hu => cl50 hu p11 p12)
    let p14 := fun hu => cl275 p13 hu
    let p15 := of_not_ne (fun hu => cl74 p14 hu a1)
    let p16 := fun hu => cl324 p15 hu
    let p17 := fun hu => cl367 hu p4
    let p18 := of_not_ne (fun hu => cl102 hu p16 p17)
    let p19 := fun hu => cl233 hu p18
    let p20 := fun hu => cl241 hu a2
    let p21 := of_not_ne (fun hu => cl30 p19 hu p20)
    let p22 := fun hu => cl231 p21 hu
    let p23 := fun hu => cl337 hu a2
    let p24 := fun hu => cl436 hu p10 p22 p23
    let p25 := fun hu => cl237 p21 hu
    let p26 := fun hu => cl344 hu p18
    let p27 := fun hu => cl433 hu a2
    let p28 := fun hu => cl437 hu p25 p26 p27
    let p29 := fun hu => cl434 hu p28 p25 p23
    let p30 := of_not_ne (fun hu => cl110 p24 p29 hu)
    let p31 := fun hu => cl289 hu a2
    let p32 := of_not_ne (fun hu => cl435 p30 hu p22 p31)
    let p33 := fun hu => cl341 p32 hu
    let p34 := fun hu => cl259 hu p30
    let p35 := of_not_ne (fun hu => cl42 p28 hu p34)
    let p36 := fun hu => cl264 p35 hu
    cl150 p33 p36 p27
  have cl447 : col 6 = 0 → col 18 ≠ 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl218 a0 hu
    let p1 := of_not_ne (fun hu => cl444 a1 hu)
    let p2 := fun hu => cl280 hu p1
    let p3 := of_not_ne (fun hu => cl50 p0 hu p2)
    let p4 := fun hu => cl276 p3 hu
    let p5 := of_not_ne (fun hu => cl74 hu p4 a1)
    let p6 := fun hu => cl323 p5 hu
    let p7 := fun hu => cl367 hu p1
    let p8 := of_not_ne (fun hu => cl102 p6 hu p7)
    let p9 := fun hu => cl234 hu p8
    let p10 := fun hu => cl241 hu a2
    let p11 := of_not_ne (fun hu => cl30 hu p9 p10)
    let p12 := fun hu => cl230 p11 hu
    let p13 := fun hu => cl227 a0 hu
    let p14 := fun hu => cl399 hu
    let p15 := of_not_ne (fun hu => cl142 p13 hu p14)
    let p16 := fun hu => cl183 hu p15
    let p17 := fun hu => cl181 hu p1
    let p18 := of_not_ne (fun hu => cl10 hu p16 p17)
    let p19 := fun hu => cl176 p18 hu
    let p20 := fun hu => cl392 hu
    let p21 := of_not_ne (fun hu => cl18 p19 hu p20)
    let p22 := fun hu => cl201 p21 hu
    let p23 := fun hu => cl236 p11 hu
    let p24 := fun hu => cl345 hu p8
    let p25 := of_not_ne (fun hu => cl441 hu p22 p23 p12 p24 a2)
    let p26 := fun hu => cl273 hu p25
    let p27 := fun hu => cl111 hu p25
    let p28 := fun hu => cl337 hu a2
    let p29 := fun hu => cl412 hu p27 p22 p28
    cl46 p12 p26 p29
  have cl448 : col 35 = 1 → col 18 ≠ 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl318 hu a0
    let p1 := of_not_ne (fun hu => cl444 a1 hu)
    let p2 := fun hu => cl313 hu p1
    let p3 := of_not_ne (fun hu => cl70 hu p0 p2)
    let p4 := fun hu => cl314 p3 hu
    let p5 := fun hu => cl447 hu a1 a2
    let p6 := fun hu => cl228 hu a0
    let p7 := of_not_ne (fun hu => cl26 p5 p6 hu)
    let p8 := fun hu => cl226 p7 hu
    let p9 := of_not_ne (fun hu => cl118 p4 hu p8)
    let p10 := fun hu => cl327 hu p9
    let p11 := of_not_ne (fun hu => cl74 hu p10 a1)
    let p12 := fun hu => cl323 p11 hu
    let p13 := fun hu => cl416 hu a0
    let p14 := of_not_ne (fun hu => cl102 p12 hu p13)
    let p15 := fun hu => cl234 hu p14
    let p16 := fun hu => cl241 hu a2
    let p17 := of_not_ne (fun hu => cl30 hu p15 p16)
    let p18 := fun hu => cl230 p17 hu
    let p19 := fun hu => cl183 hu a0
    let p20 := fun hu => cl181 hu p1
    let p21 := of_not_ne (fun hu => cl10 hu p19 p20)
    let p22 := fun hu => cl176 p21 hu
    let p23 := fun hu => cl392 hu
    let p24 := of_not_ne (fun hu => cl18 p22 hu p23)
    let p25 := fun hu => cl201 p24 hu
    let p26 := fun hu => cl236 p17 hu
    let p27 := fun hu => cl345 hu p14
    let p28 := of_not_ne (fun hu => cl441 hu p25 p26 p18 p27 a2)
    let p29 := fun hu => cl273 hu p28
    let p30 := fun hu => cl111 hu p28
    let p31 := fun hu => cl337 hu a2
    let p32 := fun hu => cl412 hu p30 p25 p31
    cl46 p18 p29 p32
  have cl449 : col 18 ≠ 2 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl448 hu a0 a1
    let p1 := fun hu => cl399 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl182 hu p2
    let p4 := of_not_ne (fun hu => cl444 a0 hu)
    let p5 := fun hu => cl181 hu p4
    let p6 := of_not_ne (fun hu => cl10 p3 hu p5)
    let p7 := fun hu => cl177 p6 hu
    let p8 := fun hu => cl392 hu
    let p9 := of_not_ne (fun hu => cl18 hu p7 p8)
    let p10 := fun hu => cl200 p9 hu
    let p11 := fun hu => cl317 hu p2
    let p12 := fun hu => cl313 hu p4
    let p13 := of_not_ne (fun hu => cl70 p11 hu p12)
    let p14 := fun hu => cl315 p13 hu
    let p15 := fun hu => cl447 hu a0 a1
    let p16 := fun hu => cl446 hu a0 a1
    let p17 := of_not_ne (fun hu => cl26 p15 p16 hu)
    let p18 := fun hu => cl226 p17 hu
    let p19 := of_not_ne (fun hu => cl118 hu p14 p18)
    let p20 := fun hu => cl326 hu p19
    let p21 := of_not_ne (fun hu => cl74 p20 hu a0)
    let p22 := fun hu => cl324 p21 hu
    let p23 := fun hu => cl367 hu p4
    let p24 := of_not_ne (fun hu => cl102 hu p22 p23)
    let p25 := fun hu => cl233 hu p24
    let p26 := fun hu => cl241 hu a1
    let p27 := of_not_ne (fun hu => cl30 p25 hu p26)
    let p28 := fun hu => cl231 p27 hu
    let p29 := fun hu => cl337 hu a1
    let p30 := fun hu => cl436 hu p10 p28 p29
    let p31 := fun hu => cl237 p27 hu
    let p32 := fun hu => cl344 hu p24
    let p33 := fun hu => cl433 hu a1
    let p34 := fun hu => cl437 hu p31 p32 p33
    let p35 := fun hu => cl434 hu p34 p31 p29
    let p36 := of_not_ne (fun hu => cl110 p30 p35 hu)
    let p37 := fun hu => cl289 hu a1
    let p38 := of_not_ne (fun hu => cl435 p36 hu p28 p37)
    let p39 := fun hu => cl341 p38 hu
    let p40 := fun hu => cl259 hu p36
    let p41 := of_not_ne (fun hu => cl42 p34 hu p40)
    let p42 := fun hu => cl264 p41 hu
    cl150 p39 p42 p33
  have cl450 : col 35 = 0 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl317 hu a0
    let p1 := of_not_ne (fun hu => cl445 hu a1)
    let p2 := fun hu => cl313 hu p1
    let p3 := of_not_ne (fun hu => cl70 p0 hu p2)
    let p4 := fun hu => cl315 p3 hu
    let p5 := of_not_ne (fun hu => cl449 hu a1)
    let p6 := fun hu => cl328 p5 hu
    let p7 := of_not_ne (fun hu => cl118 hu p4 p6)
    let p8 := fun hu => cl254 hu p7
    let p9 := fun hu => cl253 hu p1
    let p10 := of_not_ne (fun hu => cl38 p8 hu p9)
    let p11 := fun hu => cl182 hu a0
    let p12 := fun hu => cl181 hu p1
    let p13 := of_not_ne (fun hu => cl10 p11 hu p12)
    let p14 := fun hu => cl177 p13 hu
    let p15 := fun hu => cl392 hu
    let p16 := of_not_ne (fun hu => cl18 hu p14 p15)
    let p17 := fun hu => cl203 p16 hu
    let p18 := fun hu => cl322 p5 hu
    let p19 := of_not_ne (fun hu => cl90 p17 hu p18)
    cl249 p10 p19
  have cl451 : col 38 = 2 → False := fun a0 =>
    let p0 := fun hu => cl450 hu a0
    let p1 := fun hu => cl399 hu
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl318 hu p2
    let p4 := of_not_ne (fun hu => cl445 hu a0)
    let p5 := fun hu => cl313 hu p4
    let p6 := of_not_ne (fun hu => cl70 hu p3 p5)
    let p7 := fun hu => cl314 p6 hu
    let p8 := of_not_ne (fun hu => cl449 hu a0)
    let p9 := fun hu => cl328 p8 hu
    let p10 := of_not_ne (fun hu => cl118 p7 hu p9)
    let p11 := fun hu => cl255 hu p10
    let p12 := fun hu => cl253 hu p4
    let p13 := of_not_ne (fun hu => cl38 hu p11 p12)
    let p14 := fun hu => cl183 hu p2
    let p15 := fun hu => cl181 hu p4
    let p16 := of_not_ne (fun hu => cl10 hu p14 p15)
    let p17 := fun hu => cl176 p16 hu
    let p18 := fun hu => cl392 hu
    let p19 := of_not_ne (fun hu => cl18 p17 hu p18)
    let p20 := fun hu => cl204 p19 hu
    let p21 := fun hu => cl322 p8 hu
    let p22 := of_not_ne (fun hu => cl90 hu p20 p21)
    cl248 p13 p22
  have cl452 : col 22 = 0 → col 9 ≠ 1 → col 26 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl290 hu a0
    let p1 := fun hu => cl395 hu
    let p2 := of_not_ne (fun hu => cl58 p0 hu p1)
    let p3 := fun hu => cl294 p2 hu
    let p4 := fun hu => cl248 hu a0
    let p5 := of_not_ne (fun hu => cl38 p4 a1 hu)
    let p6 := fun hu => cl253 p5 hu
    cl106 a2 p3 p6
  have cl453 : col 10 = 1 → col 32 ≠ 2 → col 11 ≠ 1 → col 30 ≠ 2 → col 27 = 2 → col 19 ≠ 2 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl264 a0 hu
    let p1 := fun hu => cl261 a0 hu
    let p2 := of_not_ne (fun hu => cl122 hu p1 a3)
    let p3 := fun hu => cl347 hu p2
    let p4 := of_not_ne (fun hu => cl86 p3 a6 hu)
    let p5 := fun hu => cl352 p4 hu
    let p6 := of_not_ne (fun hu => cl150 hu p0 p5)
    let p7 := fun hu => cl308 hu p6
    let p8 := fun hu => cl332 hu p2
    let p9 := of_not_ne (fun hu => cl78 p8 hu a5)
    let p10 := fun hu => cl336 p9 hu
    let p11 := fun hu => cl451 hu
    let p12 := of_not_ne (fun hu => cl154 hu p10 p11)
    let p13 := fun hu => cl374 hu p12
    let p14 := of_not_ne (fun hu => cl130 p13 hu a1)
    let p15 := fun hu => cl306 hu p14
    let p16 := fun hu => cl341 hu p6
    let p17 := of_not_ne (fun hu => cl435 a4 p16 a2 hu)
    let p18 := fun hu => cl283 p17 hu
    cl66 p7 p15 p18
  have cl454 : col 11 ≠ 1 → col 30 ≠ 2 → col 27 = 2 → col 11 ≠ 2 → col 19 ≠ 2 → col 25 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl46 hu a0 a3)
    let p1 := fun hu => cl269 p0 hu
    let p2 := of_not_ne (fun hu => cl62 p1 a6 hu)
    let p3 := fun hu => cl304 p2 hu
    let p4 := fun hu => cl345 hu a5
    let p5 := fun hu => cl453 hu p3 a0 a1 a2 a4 p4
    let p6 := fun hu => cl259 hu a2
    let p7 := of_not_ne (fun hu => cl42 hu p5 p6)
    let p8 := fun hu => cl263 p7 hu
    let p9 := fun hu => cl260 p7 hu
    let p10 := of_not_ne (fun hu => cl122 p9 hu a1)
    let p11 := fun hu => cl333 hu p10
    let p12 := of_not_ne (fun hu => cl78 hu p11 a4)
    let p13 := fun hu => cl335 p12 hu
    let p14 := fun hu => cl451 hu
    let p15 := of_not_ne (fun hu => cl154 p13 hu p14)
    let p16 := fun hu => cl375 hu p15
    let p17 := of_not_ne (fun hu => cl130 hu p16 p3)
    let p18 := fun hu => cl305 hu p17
    let p19 := fun hu => cl266 p0 hu
    let p20 := fun hu => cl288 hu p15
    let p21 := of_not_ne (fun hu => cl54 p19 p20 hu)
    let p22 := fun hu => cl283 p21 hu
    let p23 := of_not_ne (fun hu => cl66 p18 hu p22)
    let p24 := fun hu => cl309 p23 hu
    let p25 := fun hu => cl161 hu p17
    let p26 := fun hu => cl159 hu a5
    let p27 := of_not_ne (fun hu => cl2 p25 p26 hu)
    let p28 := fun hu => cl166 p27 hu
    cl150 p8 p24 p28
  have cl455 : col 10 = 0 → col 13 ≠ 1 → col 30 ≠ 2 → col 20 ≠ 2 → col 19 ≠ 2 → col 0 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl263 a0 hu
    let p1 := fun hu => cl260 a0 hu
    let p2 := of_not_ne (fun hu => cl122 p1 hu a2)
    let p3 := fun hu => cl333 hu p2
    let p4 := of_not_ne (fun hu => cl78 hu p3 a4)
    let p5 := fun hu => cl335 p4 hu
    let p6 := fun hu => cl451 hu
    let p7 := of_not_ne (fun hu => cl154 p5 hu p6)
    let p8 := fun hu => cl375 hu p7
    let p9 := fun hu => cl299 hu p4
    let p10 := of_not_ne (fun hu => cl62 p9 a6 hu)
    let p11 := fun hu => cl304 p10 hu
    let p12 := of_not_ne (fun hu => cl130 hu p8 p11)
    let p13 := fun hu => cl161 hu p12
    let p14 := of_not_ne (fun hu => cl2 p13 a5 hu)
    let p15 := fun hu => cl166 p14 hu
    let p16 := of_not_ne (fun hu => cl150 p0 hu p15)
    let p17 := fun hu => cl342 hu p16
    let p18 := of_not_ne (fun hu => cl82 hu p17 a3)
    let p19 := fun hu => cl284 hu p18
    let p20 := fun hu => cl305 hu p12
    let p21 := fun hu => cl309 hu p16
    let p22 := of_not_ne (fun hu => cl66 p20 p21 hu)
    let p23 := fun hu => cl283 hu p22
    cl54 p19 a1 p23
  have cl456 : col 30 ≠ 2 → col 27 = 2 → col 11 ≠ 2 → col 19 ≠ 2 → col 25 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl454 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl267 p0 hu
    let p2 := fun hu => cl340 hu a1
    let p3 := fun hu => cl159 hu a4
    let p4 := fun hu => cl455 hu p1 a0 p2 a3 p3 a5
    let p5 := fun hu => cl259 hu a1
    let p6 := of_not_ne (fun hu => cl42 p4 hu p5)
    let p7 := fun hu => cl264 p6 hu
    let p8 := fun hu => cl261 p6 hu
    let p9 := of_not_ne (fun hu => cl122 hu p8 a0)
    let p10 := fun hu => cl347 hu p9
    let p11 := fun hu => cl345 hu a4
    let p12 := of_not_ne (fun hu => cl86 p10 p11 hu)
    let p13 := fun hu => cl352 p12 hu
    let p14 := of_not_ne (fun hu => cl150 hu p7 p13)
    let p15 := fun hu => cl308 hu p14
    let p16 := fun hu => cl332 hu p9
    let p17 := of_not_ne (fun hu => cl78 p16 hu a3)
    let p18 := fun hu => cl336 p17 hu
    let p19 := fun hu => cl451 hu
    let p20 := of_not_ne (fun hu => cl154 hu p18 p19)
    let p21 := fun hu => cl287 hu p20
    let p22 := of_not_ne (fun hu => cl54 p21 p1 hu)
    let p23 := fun hu => cl283 p22 hu
    let p24 := of_not_ne (fun hu => cl66 p15 hu p23)
    let p25 := fun hu => cl374 hu p20
    let p26 := fun hu => cl164 hu p14
    let p27 := of_not_ne (fun hu => cl2 p26 p3 hu)
    let p28 := fun hu => cl163 p27 hu
    let p29 := of_not_ne (fun hu => cl130 p25 hu p28)
    cl306 p24 p29
  have cl457 : col 27 ≠ 0 → col 19 ≠ 2 → col 27 ≠ 1 → col 25 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl345 hu a3
    let p1 := of_not_ne (fun hu => cl110 a0 a2 hu)
    let p2 := fun hu => cl274 hu p1
    let p3 := of_not_ne (fun hu => cl456 hu p1 p2 a1 a3 a4)
    let p4 := fun hu => cl349 hu p3
    let p5 := of_not_ne (fun hu => cl86 hu p0 p4)
    let p6 := fun hu => cl350 p5 hu
    let p7 := fun hu => cl234 hu a3
    let p8 := fun hu => cl238 hu p3
    let p9 := of_not_ne (fun hu => cl30 hu p7 p8)
    let p10 := fun hu => cl239 p9 hu
    let p11 := fun hu => cl451 hu
    let p12 := of_not_ne (fun hu => cl154 p10 hu p11)
    let p13 := fun hu => cl375 hu p12
    let p14 := fun hu => cl336 hu p12
    let p15 := of_not_ne (fun hu => cl78 hu p14 a1)
    let p16 := fun hu => cl299 hu p15
    let p17 := of_not_ne (fun hu => cl62 p16 a4 hu)
    let p18 := fun hu => cl304 p17 hu
    let p19 := of_not_ne (fun hu => cl130 hu p13 p18)
    let p20 := fun hu => cl161 hu p19
    let p21 := fun hu => cl159 hu a3
    let p22 := of_not_ne (fun hu => cl2 p20 p21 hu)
    let p23 := fun hu => cl166 p22 hu
    let p24 := of_not_ne (fun hu => cl150 p6 hu p23)
    let p25 := fun hu => cl342 hu p24
    let p26 := fun hu => cl340 hu p1
    let p27 := of_not_ne (fun hu => cl82 hu p25 p26)
    let p28 := fun hu => cl284 hu p27
    let p29 := fun hu => cl230 p9 hu
    let p30 := of_not_ne (fun hu => cl46 p29 hu p2)
    let p31 := fun hu => cl267 p30 hu
    let p32 := fun hu => cl305 hu p19
    let p33 := fun hu => cl309 hu p24
    let p34 := of_not_ne (fun hu => cl66 p32 p33 hu)
    let p35 := fun hu => cl283 hu p34
    cl54 p28 p31 p35
  have cl458 : col 19 ≠ 2 → col 27 ≠ 1 → col 25 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl457 hu a0 a1 a2 a3)
    let p1 := fun hu => cl329 hu p0
    let p2 := of_not_ne (fun hu => cl78 p1 hu a0)
    let p3 := fun hu => cl336 p2 hu
    let p4 := fun hu => cl451 hu
    let p5 := of_not_ne (fun hu => cl154 hu p3 p4)
    let p6 := fun hu => cl374 hu p5
    let p7 := fun hu => cl338 hu p0
    let p8 := fun hu => cl287 hu p5
    let p9 := fun hu => cl272 hu p0
    let p10 := fun hu => cl239 hu p5
    let p11 := fun hu => cl234 hu a2
    let p12 := of_not_ne (fun hu => cl30 p10 p11 hu)
    let p13 := fun hu => cl232 p12 hu
    let p14 := of_not_ne (fun hu => cl46 p9 hu p13)
    let p15 := fun hu => cl267 p14 hu
    let p16 := of_not_ne (fun hu => cl54 p8 p15 hu)
    let p17 := fun hu => cl286 p16 hu
    let p18 := of_not_ne (fun hu => cl82 p7 hu p17)
    let p19 := fun hu => cl342 p18 hu
    let p20 := fun hu => cl333 p2 hu
    let p21 := fun hu => cl238 p12 hu
    let p22 := of_not_ne (fun hu => cl122 hu p20 p21)
    let p23 := fun hu => cl347 hu p22
    let p24 := fun hu => cl345 hu a2
    let p25 := of_not_ne (fun hu => cl86 p23 p24 hu)
    let p26 := fun hu => cl352 p25 hu
    let p27 := of_not_ne (fun hu => cl150 hu p19 p26)
    let p28 := fun hu => cl308 hu p27
    let p29 := fun hu => cl283 p16 hu
    let p30 := of_not_ne (fun hu => cl66 p28 hu p29)
    let p31 := fun hu => cl306 p30 hu
    let p32 := fun hu => cl164 hu p27
    let p33 := fun hu => cl159 hu a2
    let p34 := of_not_ne (fun hu => cl2 p32 p33 hu)
    let p35 := fun hu => cl163 p34 hu
    cl130 p6 p31 p35
  have cl459 : col 37 = 0 → col 13 ≠ 1 → col 32 ≠ 0 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl164 hu a0
    let p1 := of_not_ne (fun hu => cl2 p0 a3 hu)
    let p2 := fun hu => cl163 p1 hu
    let p3 := of_not_ne (fun hu => cl130 a2 hu p2)
    let p4 := fun hu => cl375 p3 hu
    let p5 := fun hu => cl451 hu
    let p6 := of_not_ne (fun hu => cl154 hu p4 p5)
    let p7 := fun hu => cl287 hu p6
    let p8 := fun hu => cl308 hu a0
    let p9 := fun hu => cl306 hu p3
    let p10 := of_not_ne (fun hu => cl66 p8 p9 hu)
    let p11 := fun hu => cl283 hu p10
    cl54 p7 a1 p11
  have cl460 : col 37 = 2 → col 10 ≠ 0 → col 30 ≠ 2 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl352 hu a0
    let p1 := of_not_ne (fun hu => cl86 hu a3 p0)
    let p2 := fun hu => cl347 p1 hu
    let p3 := fun hu => cl265 hu a0
    let p4 := of_not_ne (fun hu => cl42 a1 hu p3)
    let p5 := fun hu => cl261 p4 hu
    cl122 p2 p5 a2
  have cl461 : col 13 ≠ 1 → col 37 ≠ 2 → col 20 ≠ 0 → col 32 ≠ 0 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl459 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl150 p0 hu a1)
    let p2 := fun hu => cl342 hu p1
    let p3 := of_not_ne (fun hu => cl82 a2 p2 hu)
    let p4 := fun hu => cl286 hu p3
    let p5 := of_not_ne (fun hu => cl54 hu a0 p4)
    let p6 := fun hu => cl287 p5 hu
    let p7 := fun hu => cl451 hu
    let p8 := of_not_ne (fun hu => cl154 p6 hu p7)
    let p9 := fun hu => cl375 hu p8
    let p10 := fun hu => cl281 p5 hu
    let p11 := fun hu => cl309 hu p1
    let p12 := of_not_ne (fun hu => cl66 p10 p11 hu)
    let p13 := fun hu => cl307 p12 hu
    cl130 a3 p9 p13
  have cl462 : col 27 ≠ 1 → col 25 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl458 hu a0 a1 a2)
    let p1 := fun hu => cl331 p0 hu
    let p2 := of_not_ne (fun hu => cl110 hu a0 p1)
    let p3 := fun hu => cl257 hu p2
    let p4 := fun hu => cl334 p0 hu
    let p5 := fun hu => cl345 hu a1
    let p6 := fun hu => cl460 hu p3 p4 p5
    let p7 := fun hu => cl338 hu p2
    let p8 := fun hu => cl301 hu p0
    let p9 := of_not_ne (fun hu => cl62 hu a2 p8)
    let p10 := fun hu => cl302 p9 hu
    let p11 := fun hu => cl159 hu a1
    let p12 := of_not_ne (fun hu => cl461 hu p6 p7 p10 p11)
    let p13 := fun hu => cl288 p12 hu
    let p14 := fun hu => cl451 hu
    let p15 := of_not_ne (fun hu => cl154 hu p13 p14)
    let p16 := fun hu => cl239 hu p15
    let p17 := fun hu => cl234 hu a1
    let p18 := fun hu => cl269 hu p9
    let p19 := fun hu => cl267 hu p12
    let p20 := of_not_ne (fun hu => cl46 p18 p19 hu)
    let p21 := fun hu => cl232 hu p20
    cl30 p16 p17 p21
  have cl463 : col 38 = 0 → col 25 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl462 hu a1 a2)
    let p1 := fun hu => cl273 hu p0
    let p2 := fun hu => cl239 hu a0
    let p3 := fun hu => cl234 hu a1
    let p4 := of_not_ne (fun hu => cl30 p2 p3 hu)
    let p5 := fun hu => cl232 p4 hu
    let p6 := of_not_ne (fun hu => cl46 hu p1 p5)
    let p7 := fun hu => cl269 p6 hu
    let p8 := fun hu => cl335 hu a0
    let p9 := fun hu => cl330 hu p0
    let p10 := of_not_ne (fun hu => cl78 p8 p9 hu)
    let p11 := fun hu => cl301 hu p10
    cl62 p7 a2 p11
  have cl464 : col 15 = 0 → col 13 ≠ 1 → col 20 ≠ 1 → col 11 ≠ 1 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl269 hu a0
    let p1 := of_not_ne (fun hu => cl46 p0 a3 hu)
    let p2 := fun hu => cl268 p1 hu
    let p3 := of_not_ne (fun hu => cl54 hu a1 p2)
    let p4 := fun hu => cl284 p3 hu
    let p5 := of_not_ne (fun hu => cl82 p4 a2 hu)
    let p6 := fun hu => cl302 a0 hu
    let p7 := of_not_ne (fun hu => cl461 a1 hu p4 p6 a4)
    cl343 p5 p7
  have cl465 : col 25 = 1 → col 15 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl462 hu a0 a1)
    let p1 := fun hu => cl339 hu p0
    let p2 := fun hu => cl273 hu p0
    let p3 := fun hu => cl463 hu a0 a1
    let p4 := fun hu => cl451 hu
    let p5 := of_not_ne (fun hu => cl154 p3 hu p4)
    let p6 := fun hu => cl288 hu p5
    let p7 := fun hu => cl159 hu a0
    let p8 := fun hu => cl464 hu p6 p1 p2 p7
    let p9 := of_not_ne (fun hu => cl62 p8 a1 hu)
    let p10 := fun hu => cl271 hu p9
    let p11 := of_not_ne (fun hu => cl46 hu p2 p10)
    let p12 := fun hu => cl266 p11 hu
    let p13 := of_not_ne (fun hu => cl54 p12 p6 hu)
    let p14 := fun hu => cl286 p13 hu
    let p15 := of_not_ne (fun hu => cl82 hu p1 p14)
    let p16 := fun hu => cl341 p15 hu
    let p17 := fun hu => cl375 hu p5
    let p18 := fun hu => cl304 p9 hu
    let p19 := of_not_ne (fun hu => cl130 hu p17 p18)
    let p20 := fun hu => cl305 hu p19
    let p21 := fun hu => cl283 p13 hu
    let p22 := of_not_ne (fun hu => cl66 p20 hu p21)
    let p23 := fun hu => cl309 p22 hu
    let p24 := fun hu => cl161 hu p19
    let p25 := of_not_ne (fun hu => cl2 p24 p7 hu)
    let p26 := fun hu => cl166 p25 hu
    cl150 p16 p23 p26
  have cl466 : col 38 = 1 → col 11 ≠ 1 → col 21 ≠ 0 → col 7 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl240 hu a0
    let p1 := of_not_ne (fun hu => cl30 a3 p0 hu)
    let p2 := fun hu => cl232 p1 hu
    let p3 := of_not_ne (fun hu => cl46 hu a1 p2)
    let p4 := fun hu => cl272 p3 hu
    let p5 := fun hu => cl375 hu a0
    let p6 := fun hu => cl269 p3 hu
    let p7 := of_not_ne (fun hu => cl62 p6 a4 hu)
    let p8 := fun hu => cl304 p7 hu
    let p9 := of_not_ne (fun hu => cl130 hu p5 p8)
    let p10 := fun hu => cl305 hu p9
    let p11 := fun hu => cl266 p3 hu
    let p12 := fun hu => cl288 hu a0
    let p13 := of_not_ne (fun hu => cl54 p11 p12 hu)
    let p14 := fun hu => cl283 p13 hu
    let p15 := of_not_ne (fun hu => cl66 p10 hu p14)
    let p16 := fun hu => cl309 p15 hu
    let p17 := fun hu => cl336 hu a0
    let p18 := fun hu => cl301 p7 hu
    let p19 := of_not_ne (fun hu => cl78 hu p17 p18)
    let p20 := fun hu => cl332 p19 hu
    let p21 := fun hu => cl238 p1 hu
    let p22 := of_not_ne (fun hu => cl122 p20 hu p21)
    let p23 := fun hu => cl348 hu p22
    let p24 := of_not_ne (fun hu => cl86 a2 p23 hu)
    let p25 := fun hu => cl352 p24 hu
    let p26 := of_not_ne (fun hu => cl150 hu p16 p25)
    let p27 := fun hu => cl341 hu p26
    let p28 := fun hu => cl286 p13 hu
    let p29 := of_not_ne (fun hu => cl82 p27 hu p28)
    let p30 := fun hu => cl339 p29 hu
    let p31 := fun hu => cl263 hu p26
    let p32 := fun hu => cl261 hu p22
    let p33 := of_not_ne (fun hu => cl42 p31 p32 hu)
    let p34 := fun hu => cl259 p33 hu
    cl110 p4 p30 p34
  have cl467 : col 15 ≠ 0 → col 32 ≠ 0 → col 19 ≠ 0 → col 11 ≠ 1 → col 21 ≠ 0 → col 0 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl62 a0 a6 hu)
    let p1 := fun hu => cl301 p0 hu
    let p2 := of_not_ne (fun hu => cl78 a2 hu p1)
    let p3 := fun hu => cl333 p2 hu
    let p4 := fun hu => cl304 p0 hu
    let p5 := of_not_ne (fun hu => cl130 a1 hu p4)
    let p6 := fun hu => cl162 hu p5
    let p7 := of_not_ne (fun hu => cl2 a5 p6 hu)
    let p8 := fun hu => cl166 p7 hu
    let p9 := fun hu => cl437 hu p3 a4 p8
    let p10 := fun hu => cl436 hu a0 a3 p1
    let p11 := fun hu => cl330 p2 hu
    let p12 := of_not_ne (fun hu => cl110 p10 p11 hu)
    let p13 := fun hu => cl259 hu p12
    let p14 := of_not_ne (fun hu => cl42 p9 hu p13)
    let p15 := fun hu => cl264 p14 hu
    let p16 := of_not_ne (fun hu => cl150 hu p15 p8)
    let p17 := of_not_ne (fun hu => cl459 p16 hu a1 p6)
    let p18 := fun hu => cl341 hu p16
    let p19 := of_not_ne (fun hu => cl435 p12 p18 a3 hu)
    cl57 p17 p19
  have cl468 : col 29 = 1 → col 26 ≠ 0 → col 18 ≠ 0 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl327 hu a0
    let p1 := of_not_ne (fun hu => cl74 a2 p0 hu)
    let p2 := fun hu => cl255 hu a0
    let p3 := fun hu => cl452 hu p2 a1
    let p4 := of_not_ne (fun hu => cl90 p3 a3 hu)
    cl322 p1 p4
  have cl469 : col 26 ≠ 2 → col 26 ≠ 0 → col 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl444 hu a0)
    let p1 := of_not_ne (fun hu => cl106 a1 hu a0)
    let p2 := fun hu => cl252 hu p1
    let p3 := fun hu => cl452 hu p2 a1
    let p4 := of_not_ne (fun hu => cl90 p3 a2 hu)
    cl322 p0 p4
  have cl470 : col 26 ≠ 0 → col 4 = 1 → col 35 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl228 hu a2
    let p1 := fun hu => cl318 hu a2
    let p2 := fun hu => cl204 a1 hu
    let p3 := of_not_ne (fun hu => cl469 hu a0 p2)
    let p4 := fun hu => cl313 hu p3
    let p5 := of_not_ne (fun hu => cl70 hu p1 p4)
    let p6 := fun hu => cl314 p5 hu
    let p7 := fun hu => cl201 a1 hu
    let p8 := fun hu => cl465 hu p7
    let p9 := fun hu => cl416 hu a2
    let p10 := of_not_ne (fun hu => cl102 hu p8 p9)
    let p11 := fun hu => cl323 hu p10
    let p12 := fun hu => cl468 hu a0 p11 p2
    let p13 := of_not_ne (fun hu => cl118 p6 p12 hu)
    let p14 := fun hu => cl226 hu p13
    let p15 := of_not_ne (fun hu => cl26 hu p0 p14)
    let p16 := fun hu => cl218 p15 hu
    let p17 := fun hu => cl328 hu p13
    let p18 := of_not_ne (fun hu => cl74 p11 hu p17)
    let p19 := fun hu => cl276 hu p18
    let p20 := fun hu => cl280 hu p3
    cl50 p16 p19 p20
  have cl471 : col 4 = 1 → col 35 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl201 a0 hu
    let p1 := fun hu => cl465 hu p0
    let p2 := fun hu => cl416 hu a1
    let p3 := of_not_ne (fun hu => cl102 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl470 hu a0 a1)
    cl365 p3 p4
  have cl472 : col 11 ≠ 1 → col 15 ≠ 1 → col 35 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl471 hu a2
    let p1 := fun hu => cl392 hu
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl200 p2 hu
    let p4 := fun hu => cl465 hu a1
    let p5 := fun hu => cl416 hu a2
    let p6 := of_not_ne (fun hu => cl102 hu p4 p5)
    let p7 := fun hu => cl344 hu p6
    let p8 := fun hu => cl233 hu p6
    let p9 := fun hu => cl466 hu a0 p7 p8 a1
    let p10 := fun hu => cl451 hu
    let p11 := of_not_ne (fun hu => cl154 hu p9 p10)
    let p12 := fun hu => cl374 hu p11
    let p13 := fun hu => cl335 hu p11
    let p14 := fun hu => cl158 hu p6
    cl467 p3 p12 p13 a0 p7 p14 a1
  have cl473 : col 32 ≠ 0 → col 30 ≠ 2 → col 27 ≠ 1 → col 13 ≠ 1 → col 32 ≠ 2 → col 19 ≠ 2 → col 15 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl130 a0 hu a4)
    let p1 := fun hu => cl375 p0 hu
    let p2 := fun hu => cl451 hu
    let p3 := of_not_ne (fun hu => cl154 hu p1 p2)
    let p4 := fun hu => cl335 hu p3
    let p5 := of_not_ne (fun hu => cl78 p4 hu a5)
    let p6 := fun hu => cl333 p5 hu
    let p7 := fun hu => cl465 hu a6
    let p8 := fun hu => cl162 hu p0
    let p9 := of_not_ne (fun hu => cl2 a7 p8 hu)
    let p10 := fun hu => cl160 p9 hu
    let p11 := of_not_ne (fun hu => cl102 hu p7 p10)
    let p12 := fun hu => cl344 hu p11
    let p13 := fun hu => cl166 p9 hu
    let p14 := fun hu => cl437 hu p6 p12 p13
    let p15 := fun hu => cl459 hu a3 a0 p8
    let p16 := of_not_ne (fun hu => cl150 p15 hu p13)
    let p17 := fun hu => cl264 hu p16
    let p18 := of_not_ne (fun hu => cl42 p14 p17 hu)
    let p19 := of_not_ne (fun hu => cl461 a3 p13 hu a0 p8)
    let p20 := fun hu => cl338 p19 hu
    let p21 := of_not_ne (fun hu => cl110 p20 a2 hu)
    cl259 p18 p21
  have cl474 : col 15 ≠ 1 → col 35 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl465 hu a0
    let p1 := fun hu => cl416 hu a1
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl233 hu p2
    let p4 := of_not_ne (fun hu => cl472 hu a0 a1)
    let p5 := fun hu => cl231 hu p4
    let p6 := of_not_ne (fun hu => cl30 p3 p5 hu)
    let p7 := fun hu => cl238 p6 hu
    let p8 := fun hu => cl273 p4 hu
    let p9 := fun hu => cl267 p4 hu
    let p10 := fun hu => cl471 hu a1
    let p11 := fun hu => cl392 hu
    let p12 := of_not_ne (fun hu => cl18 hu p10 p11)
    let p13 := fun hu => cl200 p12 hu
    let p14 := of_not_ne (fun hu => cl62 p13 a0 hu)
    let p15 := fun hu => cl304 p14 hu
    let p16 := fun hu => cl301 p14 hu
    let p17 := fun hu => cl158 hu p2
    let p18 := of_not_ne (fun hu => cl473 hu p7 p8 p9 p15 p16 a0 p17)
    let p19 := fun hu => cl374 p18 hu
    let p20 := fun hu => cl451 hu
    let p21 := of_not_ne (fun hu => cl154 p19 hu p20)
    let p22 := fun hu => cl336 hu p21
    let p23 := of_not_ne (fun hu => cl78 hu p22 p16)
    let p24 := fun hu => cl332 p23 hu
    let p25 := of_not_ne (fun hu => cl122 p24 hu p7)
    let p26 := fun hu => cl261 hu p25
    let p27 := fun hu => cl329 p23 hu
    let p28 := of_not_ne (fun hu => cl110 p27 p8 hu)
    let p29 := fun hu => cl259 hu p28
    let p30 := of_not_ne (fun hu => cl42 hu p26 p29)
    let p31 := fun hu => cl340 hu p28
    let p32 := of_not_ne (fun hu => cl455 p30 p9 p7 p31 p16 hu a0)
    let p33 := fun hu => cl263 p30 hu
    let p34 := fun hu => cl344 hu p2
    let p35 := fun hu => cl348 hu p25
    let p36 := of_not_ne (fun hu => cl86 p34 p35 hu)
    let p37 := fun hu => cl352 p36 hu
    let p38 := of_not_ne (fun hu => cl150 p33 hu p37)
    cl165 p32 p38
  have cl475 : col 37 = 0 → col 20 ≠ 2 → col 27 ≠ 0 → col 30 ≠ 2 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl341 hu a0
    let p1 := of_not_ne (fun hu => cl82 p0 hu a1)
    let p2 := fun hu => cl339 p1 hu
    let p3 := of_not_ne (fun hu => cl110 a2 p2 hu)
    let p4 := fun hu => cl331 hu p3
    let p5 := of_not_ne (fun hu => cl78 hu a4 p4)
    let p6 := fun hu => cl332 p5 hu
    let p7 := fun hu => cl263 hu a0
    let p8 := fun hu => cl259 hu p3
    let p9 := of_not_ne (fun hu => cl42 p7 hu p8)
    let p10 := fun hu => cl261 p9 hu
    cl122 p6 p10 a3
  have cl476 : col 32 = 0 → col 35 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl474 hu a1)
    let p1 := fun hu => cl270 hu p0
    let p2 := fun hu => cl471 hu a1
    let p3 := fun hu => cl392 hu
    let p4 := of_not_ne (fun hu => cl18 hu p2 p3)
    let p5 := fun hu => cl203 p4 hu
    let p6 := fun hu => cl176 hu p4
    let p7 := fun hu => cl183 hu a1
    let p8 := of_not_ne (fun hu => cl10 p6 p7 hu)
    let p9 := fun hu => cl181 p8 hu
    let p10 := of_not_ne (fun hu => cl444 hu p9)
    let p11 := fun hu => cl322 p10 hu
    let p12 := of_not_ne (fun hu => cl90 p5 hu p11)
    let p13 := fun hu => cl291 hu p12
    let p14 := fun hu => cl395 hu
    let p15 := of_not_ne (fun hu => cl58 hu p13 p14)
    let p16 := fun hu => cl293 p15 hu
    let p17 := of_not_ne (fun hu => cl106 p16 hu p9)
    let p18 := fun hu => cl366 hu p17
    let p19 := fun hu => cl416 hu a1
    let p20 := of_not_ne (fun hu => cl102 hu p18 p19)
    let p21 := fun hu => cl233 hu p20
    let p22 := fun hu => cl374 a0 hu
    let p23 := fun hu => cl451 hu
    let p24 := of_not_ne (fun hu => cl154 p22 hu p23)
    let p25 := fun hu => cl240 hu p24
    let p26 := of_not_ne (fun hu => cl30 p21 p25 hu)
    let p27 := fun hu => cl232 p26 hu
    let p28 := of_not_ne (fun hu => cl46 hu p1 p27)
    let p29 := fun hu => cl272 p28 hu
    let p30 := fun hu => cl344 hu p20
    let p31 := fun hu => cl266 p28 hu
    let p32 := fun hu => cl288 hu p24
    let p33 := of_not_ne (fun hu => cl54 p31 p32 hu)
    let p34 := fun hu => cl286 p33 hu
    let p35 := fun hu => cl238 p26 hu
    let p36 := fun hu => cl300 p0 hu
    let p37 := fun hu => cl475 hu p34 p29 p35 p36
    let p38 := fun hu => cl305 hu a0
    let p39 := fun hu => cl283 p33 hu
    let p40 := of_not_ne (fun hu => cl66 p38 hu p39)
    let p41 := fun hu => cl309 p40 hu
    let p42 := of_not_ne (fun hu => cl150 p37 p41 hu)
    let p43 := fun hu => cl352 hu p42
    let p44 := of_not_ne (fun hu => cl86 p30 hu p43)
    let p45 := fun hu => cl348 p44 hu
    let p46 := of_not_ne (fun hu => cl122 hu p45 p35)
    let p47 := fun hu => cl260 hu p46
    let p48 := fun hu => cl265 hu p42
    let p49 := of_not_ne (fun hu => cl42 p47 hu p48)
    let p50 := fun hu => cl258 p49 hu
    let p51 := fun hu => cl332 hu p46
    let p52 := of_not_ne (fun hu => cl78 p51 p36 hu)
    let p53 := fun hu => cl331 p52 hu
    cl110 p29 p50 p53
  have cl477 : col 27 = 0 → col 20 ≠ 2 → col 35 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl338 hu a0
    let p1 := of_not_ne (fun hu => cl82 p0 hu a1)
    let p2 := fun hu => cl285 hu p1
    let p3 := fun hu => cl272 hu a0
    let p4 := of_not_ne (fun hu => cl474 hu a2)
    let p5 := fun hu => cl270 hu p4
    let p6 := of_not_ne (fun hu => cl46 p3 p5 hu)
    let p7 := fun hu => cl268 p6 hu
    let p8 := of_not_ne (fun hu => cl54 hu p2 p7)
    let p9 := fun hu => cl287 p8 hu
    let p10 := fun hu => cl451 hu
    let p11 := of_not_ne (fun hu => cl154 p9 hu p10)
    let p12 := fun hu => cl240 hu p11
    let p13 := fun hu => cl232 hu p6
    let p14 := of_not_ne (fun hu => cl30 hu p12 p13)
    let p15 := fun hu => cl233 p14 hu
    let p16 := fun hu => cl416 hu a2
    let p17 := of_not_ne (fun hu => cl102 p15 hu p16)
    let p18 := fun hu => cl471 hu a2
    let p19 := fun hu => cl392 hu
    let p20 := of_not_ne (fun hu => cl18 hu p18 p19)
    let p21 := fun hu => cl203 p20 hu
    let p22 := fun hu => cl176 hu p20
    let p23 := fun hu => cl183 hu a2
    let p24 := of_not_ne (fun hu => cl10 p22 p23 hu)
    let p25 := fun hu => cl181 p24 hu
    let p26 := of_not_ne (fun hu => cl444 hu p25)
    let p27 := fun hu => cl322 p26 hu
    let p28 := of_not_ne (fun hu => cl90 p21 hu p27)
    let p29 := fun hu => cl291 hu p28
    let p30 := fun hu => cl395 hu
    let p31 := of_not_ne (fun hu => cl58 hu p29 p30)
    let p32 := fun hu => cl293 p31 hu
    let p33 := of_not_ne (fun hu => cl106 p32 hu p25)
    cl366 p17 p33
  have cl478 : col 19 = 0 → col 30 ≠ 1 → col 7 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl335 a0 hu
    let p1 := fun hu => cl451 hu
    let p2 := of_not_ne (fun hu => cl154 p0 hu p1)
    let p3 := fun hu => cl240 hu p2
    let p4 := fun hu => cl332 a0 hu
    let p5 := of_not_ne (fun hu => cl122 p4 a1 hu)
    let p6 := fun hu => cl238 hu p5
    cl30 a2 p3 p6
  have cl479 : col 37 = 2 → col 35 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl471 hu a1
    let p1 := fun hu => cl392 hu
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl203 p2 hu
    let p4 := fun hu => cl176 hu p2
    let p5 := fun hu => cl183 hu a1
    let p6 := of_not_ne (fun hu => cl10 p4 p5 hu)
    let p7 := fun hu => cl181 p6 hu
    let p8 := of_not_ne (fun hu => cl444 hu p7)
    let p9 := fun hu => cl322 p8 hu
    let p10 := of_not_ne (fun hu => cl90 p3 hu p9)
    let p11 := fun hu => cl291 hu p10
    let p12 := fun hu => cl395 hu
    let p13 := of_not_ne (fun hu => cl58 hu p11 p12)
    let p14 := fun hu => cl293 p13 hu
    let p15 := of_not_ne (fun hu => cl106 p14 hu p7)
    let p16 := fun hu => cl366 hu p15
    let p17 := fun hu => cl416 hu a1
    let p18 := of_not_ne (fun hu => cl102 hu p16 p17)
    let p19 := fun hu => cl344 hu p18
    let p20 := fun hu => cl352 hu a0
    let p21 := of_not_ne (fun hu => cl86 p19 hu p20)
    let p22 := fun hu => cl348 p21 hu
    let p23 := fun hu => cl233 hu p18
    let p24 := fun hu => cl478 hu p22 p23
    let p25 := of_not_ne (fun hu => cl474 hu a1)
    let p26 := fun hu => cl300 p25 hu
    let p27 := of_not_ne (fun hu => cl78 p24 p26 hu)
    let p28 := fun hu => cl334 p27 hu
    let p29 := of_not_ne (fun hu => cl122 hu p22 p28)
    let p30 := fun hu => cl260 hu p29
    let p31 := fun hu => cl343 hu a0
    let p32 := fun hu => cl477 hu p31 a1
    let p33 := fun hu => cl331 p27 hu
    let p34 := of_not_ne (fun hu => cl110 p32 hu p33)
    let p35 := fun hu => cl258 hu p34
    let p36 := fun hu => cl265 hu a0
    cl42 p30 p35 p36
  have cl480 : col 13 = 0 → col 35 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl287 a0 hu
    let p1 := fun hu => cl451 hu
    let p2 := of_not_ne (fun hu => cl154 p0 hu p1)
    let p3 := fun hu => cl240 hu p2
    let p4 := fun hu => cl266 hu a0
    let p5 := of_not_ne (fun hu => cl474 hu a1)
    let p6 := fun hu => cl270 hu p5
    let p7 := of_not_ne (fun hu => cl46 p4 p6 hu)
    let p8 := fun hu => cl232 hu p7
    let p9 := of_not_ne (fun hu => cl30 hu p3 p8)
    let p10 := fun hu => cl55 a0 hu
    let p11 := fun hu => cl479 hu a1
    let p12 := fun hu => cl284 a0 hu
    let p13 := fun hu => cl476 hu a1
    let p14 := of_not_ne (fun hu => cl461 p10 p11 p12 p13 hu)
    let p15 := fun hu => cl159 p14 hu
    let p16 := fun hu => cl416 hu a1
    let p17 := of_not_ne (fun hu => cl102 hu p15 p16)
    cl233 p9 p17
  have cl481 : col 35 = 1 → False := fun a0 =>
    let p0 := fun hu => cl471 hu a0
    let p1 := fun hu => cl392 hu
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl203 p2 hu
    let p4 := fun hu => cl176 hu p2
    let p5 := fun hu => cl183 hu a0
    let p6 := of_not_ne (fun hu => cl10 p4 p5 hu)
    let p7 := fun hu => cl181 p6 hu
    let p8 := of_not_ne (fun hu => cl444 hu p7)
    let p9 := fun hu => cl322 p8 hu
    let p10 := of_not_ne (fun hu => cl90 p3 hu p9)
    let p11 := fun hu => cl291 hu p10
    let p12 := fun hu => cl395 hu
    let p13 := of_not_ne (fun hu => cl58 hu p11 p12)
    let p14 := fun hu => cl293 p13 hu
    let p15 := of_not_ne (fun hu => cl106 p14 hu p7)
    let p16 := fun hu => cl366 hu p15
    let p17 := fun hu => cl416 hu a0
    let p18 := of_not_ne (fun hu => cl102 hu p16 p17)
    let p19 := fun hu => cl158 hu p18
    let p20 := fun hu => cl476 hu a0
    let p21 := of_not_ne (fun hu => cl474 hu a0)
    let p22 := fun hu => cl303 p21 hu
    let p23 := of_not_ne (fun hu => cl130 p20 p22 hu)
    let p24 := fun hu => cl163 hu p23
    let p25 := of_not_ne (fun hu => cl2 p19 hu p24)
    let p26 := fun hu => cl165 p25 hu
    let p27 := fun hu => cl479 hu a0
    let p28 := of_not_ne (fun hu => cl150 hu p26 p27)
    let p29 := fun hu => cl480 hu a0
    let p30 := fun hu => cl308 hu p28
    let p31 := fun hu => cl307 hu p23
    let p32 := of_not_ne (fun hu => cl66 p30 hu p31)
    let p33 := fun hu => cl282 hu p32
    let p34 := of_not_ne (fun hu => cl54 p29 p33 hu)
    let p35 := fun hu => cl286 p34 hu
    let p36 := fun hu => cl477 hu p35 a0
    let p37 := fun hu => cl300 p21 hu
    let p38 := of_not_ne (fun hu => cl475 p28 p35 p36 hu p37)
    let p39 := fun hu => cl125 hu p38
    let p40 := fun hu => cl233 hu p18
    let p41 := fun hu => cl478 hu p39 p40
    let p42 := fun hu => cl341 hu p28
    let p43 := of_not_ne (fun hu => cl82 p42 hu p35)
    let p44 := fun hu => cl339 p43 hu
    let p45 := of_not_ne (fun hu => cl110 p36 p44 hu)
    let p46 := fun hu => cl331 hu p45
    cl78 p41 p37 p46
  have cl482 : col 35 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl481 hu
    let p1 := fun hu => cl399 hu
    cl142 a0 p0 p1
  have cl483 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl182 a0 hu
    cl482 p0
  have cl484 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl227 a0 hu
    cl482 p0
  have cl485 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl317 a0 hu
    cl482 p0
  have cl486 : col 25 = 2 → False := fun a0 =>
    let p0 := fun hu => cl325 hu a0
    let p1 := fun hu => cl367 a0 hu
    cl444 p0 p1
  have cl487 : col 11 = 0 → col 32 ≠ 0 → col 13 ≠ 0 → col 21 ≠ 0 → col 0 ≠ 0 → col 19 ≠ 0 → col 30 ≠ 1 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl269 a0 hu
    let p1 := of_not_ne (fun hu => cl467 p0 a1 a5 a7 a3 a4 hu)
    let p2 := fun hu => cl303 p1 hu
    let p3 := of_not_ne (fun hu => cl130 a1 p2 hu)
    let p4 := fun hu => cl163 hu p3
    let p5 := of_not_ne (fun hu => cl2 a4 hu p4)
    let p6 := fun hu => cl165 p5 hu
    let p7 := fun hu => cl300 p1 hu
    let p8 := of_not_ne (fun hu => cl78 a5 p7 hu)
    let p9 := fun hu => cl334 p8 hu
    let p10 := of_not_ne (fun hu => cl122 hu a6 p9)
    let p11 := fun hu => cl260 hu p10
    let p12 := fun hu => cl272 a0 hu
    let p13 := fun hu => cl331 p8 hu
    let p14 := of_not_ne (fun hu => cl110 p12 hu p13)
    let p15 := fun hu => cl258 hu p14
    let p16 := of_not_ne (fun hu => cl42 p11 p15 hu)
    let p17 := fun hu => cl265 p16 hu
    let p18 := of_not_ne (fun hu => cl150 hu p6 p17)
    let p19 := fun hu => cl308 hu p18
    let p20 := fun hu => cl307 hu p3
    let p21 := of_not_ne (fun hu => cl66 p19 hu p20)
    let p22 := fun hu => cl282 hu p21
    let p23 := of_not_ne (fun hu => cl475 p18 hu p12 p9 p7)
    let p24 := fun hu => cl286 hu p23
    cl54 a2 p22 p24
  have cl488 : col 4 = 1 → col 26 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl177 hu a0
    let p2 := of_not_ne (fun hu => cl10 p0 p1 hu)
    let p3 := fun hu => cl204 a0 hu
    let p4 := of_not_ne (fun hu => cl469 hu a1 p3)
    cl181 p2 p4
  have cl489 : col 7 = 1 → col 7 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl240 a0 hu
    let p1 := fun hu => cl451 hu
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl287 hu p2
    let p4 := fun hu => cl374 hu p2
    let p5 := fun hu => cl234 a0 hu
    let p6 := fun hu => cl486 hu
    let p7 := of_not_ne (fun hu => cl102 hu p5 p6)
    let p8 := fun hu => cl344 hu p7
    let p9 := fun hu => cl158 hu p7
    let p10 := fun hu => cl237 a0 hu
    let p11 := fun hu => cl478 hu p10 a1
    let p12 := fun hu => cl231 a0 hu
    let p13 := fun hu => cl487 hu p4 p3 p8 p9 p11 p10 p12
    let p14 := of_not_ne (fun hu => cl46 p13 p12 hu)
    let p15 := fun hu => cl268 p14 hu
    let p16 := of_not_ne (fun hu => cl54 p3 hu p15)
    let p17 := fun hu => cl285 p16 hu
    let p18 := fun hu => cl282 p16 hu
    let p19 := fun hu => cl365 p7 hu
    let p20 := fun hu => cl488 hu p19
    let p21 := fun hu => cl392 hu
    let p22 := of_not_ne (fun hu => cl18 hu p20 p21)
    let p23 := fun hu => cl200 p22 hu
    let p24 := of_not_ne (fun hu => cl467 p23 p4 p11 p12 p8 p9 hu)
    let p25 := fun hu => cl303 p24 hu
    let p26 := of_not_ne (fun hu => cl130 p4 p25 hu)
    let p27 := fun hu => cl307 hu p26
    let p28 := of_not_ne (fun hu => cl66 hu p18 p27)
    let p29 := fun hu => cl308 p28 hu
    let p30 := fun hu => cl163 hu p26
    let p31 := of_not_ne (fun hu => cl2 p9 hu p30)
    let p32 := fun hu => cl165 p31 hu
    let p33 := of_not_ne (fun hu => cl150 p29 p32 hu)
    let p34 := fun hu => cl343 hu p33
    let p35 := of_not_ne (fun hu => cl82 hu p17 p34)
    let p36 := fun hu => cl338 p35 hu
    let p37 := fun hu => cl300 p24 hu
    let p38 := of_not_ne (fun hu => cl78 p11 p37 hu)
    let p39 := fun hu => cl334 p38 hu
    let p40 := of_not_ne (fun hu => cl122 hu p10 p39)
    let p41 := fun hu => cl260 hu p40
    let p42 := fun hu => cl265 hu p33
    let p43 := of_not_ne (fun hu => cl42 p41 hu p42)
    let p44 := fun hu => cl258 p43 hu
    let p45 := fun hu => cl274 p14 hu
    cl110 p36 p44 p45
  have cl490 : col 11 = 1 → col 32 ≠ 0 → col 25 = 0 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl273 a0 hu
    let p1 := fun hu => cl267 a0 hu
    let p2 := fun hu => cl365 a2 hu
    let p3 := fun hu => cl488 hu p2
    let p4 := fun hu => cl392 hu
    let p5 := of_not_ne (fun hu => cl18 hu p3 p4)
    let p6 := fun hu => cl200 p5 hu
    let p7 := fun hu => cl270 a0 hu
    let p8 := of_not_ne (fun hu => cl62 p6 p7 hu)
    let p9 := fun hu => cl304 p8 hu
    let p10 := fun hu => cl301 p8 hu
    let p11 := fun hu => cl158 hu a2
    cl473 a1 a3 p0 p1 p9 p10 p7 p11
  have cl491 : col 38 = 0 → col 25 = 0 → col 7 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl287 hu a0
    let p1 := fun hu => cl158 hu a1
    let p2 := fun hu => cl374 hu a0
    let p3 := fun hu => cl365 a1 hu
    let p4 := fun hu => cl488 hu p3
    let p5 := fun hu => cl392 hu
    let p6 := of_not_ne (fun hu => cl18 hu p4 p5)
    let p7 := fun hu => cl200 p6 hu
    let p8 := fun hu => cl335 hu a0
    let p9 := fun hu => cl238 a2 hu
    let p10 := fun hu => cl490 hu p2 a1 p9
    let p11 := fun hu => cl344 hu a1
    let p12 := of_not_ne (fun hu => cl467 p7 p2 p8 p10 p11 p1 hu)
    let p13 := fun hu => cl303 p12 hu
    let p14 := of_not_ne (fun hu => cl130 p2 p13 hu)
    let p15 := fun hu => cl163 hu p14
    let p16 := of_not_ne (fun hu => cl2 p1 hu p15)
    let p17 := fun hu => cl165 p16 hu
    let p18 := fun hu => cl232 a2 hu
    let p19 := of_not_ne (fun hu => cl46 hu p10 p18)
    let p20 := of_not_ne (fun hu => cl487 p19 p2 p0 p11 p1 p8 hu p10)
    let p21 := fun hu => cl348 hu p20
    let p22 := of_not_ne (fun hu => cl86 p11 p21 hu)
    let p23 := fun hu => cl352 p22 hu
    let p24 := of_not_ne (fun hu => cl150 hu p17 p23)
    let p25 := fun hu => cl308 hu p24
    let p26 := fun hu => cl307 hu p14
    let p27 := of_not_ne (fun hu => cl66 p25 hu p26)
    let p28 := fun hu => cl282 hu p27
    let p29 := fun hu => cl272 p19 hu
    let p30 := fun hu => cl300 p12 hu
    let p31 := of_not_ne (fun hu => cl475 p24 hu p29 p9 p30)
    let p32 := fun hu => cl286 hu p31
    cl54 p0 p28 p32
  have cl492 : col 32 ≠ 0 → col 11 = 0 → col 25 = 0 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl266 a1 hu
    let p1 := fun hu => cl344 hu a2
    let p2 := fun hu => cl158 hu a2
    let p3 := fun hu => cl489 hu a3
    let p4 := of_not_ne (fun hu => cl30 a3 p3 hu)
    let p5 := fun hu => cl491 hu a2 p4
    let p6 := fun hu => cl451 hu
    let p7 := of_not_ne (fun hu => cl154 p5 hu p6)
    let p8 := fun hu => cl288 hu p7
    let p9 := of_not_ne (fun hu => cl54 p0 p8 hu)
    let p10 := fun hu => cl286 p9 hu
    let p11 := fun hu => cl272 a1 hu
    let p12 := fun hu => cl238 p4 hu
    let p13 := fun hu => cl336 hu p7
    let p14 := fun hu => cl475 hu p10 p11 p12 p13
    let p15 := fun hu => cl375 hu p7
    let p16 := of_not_ne (fun hu => cl130 a0 p15 hu)
    let p17 := fun hu => cl163 hu p16
    let p18 := of_not_ne (fun hu => cl2 p2 hu p17)
    let p19 := fun hu => cl165 p18 hu
    let p20 := of_not_ne (fun hu => cl150 p14 p19 hu)
    let p21 := fun hu => cl352 hu p20
    let p22 := of_not_ne (fun hu => cl86 p1 hu p21)
    let p23 := fun hu => cl348 p22 hu
    let p24 := fun hu => cl478 hu p23 a3
    let p25 := fun hu => cl47 a1 hu
    cl487 a1 a0 p0 p1 p2 p24 p23 p25
  have cl493 : col 11 = 0 → col 25 = 0 → col 7 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl344 hu a1
    let p1 := fun hu => cl266 a0 hu
    let p2 := of_not_ne (fun hu => cl492 hu a0 a1 a2)
    let p3 := fun hu => cl374 p2 hu
    let p4 := fun hu => cl451 hu
    let p5 := of_not_ne (fun hu => cl154 p3 hu p4)
    let p6 := fun hu => cl288 hu p5
    let p7 := of_not_ne (fun hu => cl54 p1 p6 hu)
    let p8 := fun hu => cl286 p7 hu
    let p9 := fun hu => cl272 a0 hu
    let p10 := fun hu => cl489 hu a2
    let p11 := of_not_ne (fun hu => cl30 a2 p10 hu)
    let p12 := fun hu => cl238 p11 hu
    let p13 := fun hu => cl336 hu p5
    let p14 := fun hu => cl475 hu p8 p9 p12 p13
    let p15 := fun hu => cl305 hu p2
    let p16 := fun hu => cl283 p7 hu
    let p17 := of_not_ne (fun hu => cl66 p15 hu p16)
    let p18 := fun hu => cl309 p17 hu
    let p19 := of_not_ne (fun hu => cl150 p14 p18 hu)
    let p20 := fun hu => cl352 hu p19
    let p21 := of_not_ne (fun hu => cl86 p0 hu p20)
    let p22 := fun hu => cl348 p21 hu
    let p23 := of_not_ne (fun hu => cl122 hu p22 p12)
    let p24 := fun hu => cl260 hu p23
    let p25 := fun hu => cl265 hu p19
    let p26 := of_not_ne (fun hu => cl42 p24 hu p25)
    let p27 := fun hu => cl478 hu p22 a2
    let p28 := of_not_ne (fun hu => cl78 p27 p13 hu)
    let p29 := fun hu => cl331 p28 hu
    let p30 := of_not_ne (fun hu => cl110 p9 hu p29)
    cl258 p26 p30
  have cl494 : col 25 = 0 → col 7 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl489 hu a1
    let p1 := of_not_ne (fun hu => cl30 a1 p0 hu)
    let p2 := fun hu => cl491 hu a0 p1
    let p3 := fun hu => cl451 hu
    let p4 := of_not_ne (fun hu => cl154 p2 hu p3)
    let p5 := fun hu => cl336 hu p4
    let p6 := fun hu => cl365 a0 hu
    let p7 := fun hu => cl488 hu p6
    let p8 := fun hu => cl392 hu
    let p9 := of_not_ne (fun hu => cl18 hu p7 p8)
    let p10 := fun hu => cl200 p9 hu
    let p11 := fun hu => cl493 hu a0 a1
    let p12 := fun hu => cl232 p1 hu
    let p13 := of_not_ne (fun hu => cl46 p11 hu p12)
    let p14 := fun hu => cl270 p13 hu
    let p15 := of_not_ne (fun hu => cl62 p10 p14 hu)
    let p16 := fun hu => cl301 p15 hu
    let p17 := of_not_ne (fun hu => cl78 hu p5 p16)
    let p18 := of_not_ne (fun hu => cl478 p17 hu a1)
    let p19 := fun hu => cl261 hu p18
    let p20 := fun hu => cl329 p17 hu
    let p21 := fun hu => cl273 p13 hu
    let p22 := of_not_ne (fun hu => cl110 p20 p21 hu)
    let p23 := fun hu => cl259 hu p22
    let p24 := of_not_ne (fun hu => cl42 hu p19 p23)
    let p25 := fun hu => cl267 p13 hu
    let p26 := fun hu => cl238 p1 hu
    let p27 := fun hu => cl340 hu p22
    let p28 := of_not_ne (fun hu => cl455 p24 p25 p26 p27 p16 hu p14)
    let p29 := fun hu => cl475 hu p27 p20 p26 p5
    let p30 := fun hu => cl344 hu a0
    let p31 := fun hu => cl348 hu p18
    let p32 := of_not_ne (fun hu => cl86 p30 p31 hu)
    let p33 := fun hu => cl352 p32 hu
    let p34 := of_not_ne (fun hu => cl150 p29 hu p33)
    cl165 p28 p34
  have cl495 : col 18 = 0 → col 26 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl484 hu
    let p1 := fun hu => cl275 hu a0
    let p2 := fun hu => cl280 hu a1
    let p3 := of_not_ne (fun hu => cl50 p1 hu p2)
    let p4 := fun hu => cl219 hu p3
    let p5 := of_not_ne (fun hu => cl26 p0 p4 hu)
    let p6 := fun hu => cl326 a0 hu
    let p7 := fun hu => cl485 hu
    let p8 := fun hu => cl313 hu a1
    let p9 := of_not_ne (fun hu => cl70 p7 hu p8)
    let p10 := fun hu => cl315 p9 hu
    let p11 := of_not_ne (fun hu => cl118 p6 p10 hu)
    cl226 p5 p11
  have cl496 : col 26 = 2 → col 25 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl485 hu
    let p1 := fun hu => cl313 hu a0
    let p2 := of_not_ne (fun hu => cl70 p0 hu p1)
    let p3 := fun hu => cl315 p2 hu
    let p4 := fun hu => cl495 hu a0
    let p5 := fun hu => cl324 hu a1
    let p6 := of_not_ne (fun hu => cl74 p4 p5 hu)
    let p7 := fun hu => cl328 p6 hu
    let p8 := of_not_ne (fun hu => cl118 hu p3 p7)
    let p9 := fun hu => cl254 hu p8
    let p10 := fun hu => cl108 hu a0
    let p11 := fun hu => cl488 hu p10
    let p12 := fun hu => cl392 hu
    let p13 := of_not_ne (fun hu => cl18 hu p11 p12)
    let p14 := fun hu => cl203 p13 hu
    let p15 := fun hu => cl322 p6 hu
    let p16 := of_not_ne (fun hu => cl90 p14 hu p15)
    let p17 := fun hu => cl249 hu p16
    let p18 := fun hu => cl253 hu a0
    cl38 p9 p17 p18
  have cl497 : col 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl465 a0 hu)
    let p1 := fun hu => cl201 hu p0
    let p2 := fun hu => cl392 hu
    let p3 := of_not_ne (fun hu => cl18 hu p1 p2)
    let p4 := fun hu => cl203 p3 hu
    let p5 := fun hu => cl366 a0 hu
    let p6 := fun hu => cl496 hu a0
    let p7 := of_not_ne (fun hu => cl106 hu p5 p6)
    let p8 := fun hu => cl293 hu p7
    let p9 := fun hu => cl395 hu
    let p10 := of_not_ne (fun hu => cl58 p8 hu p9)
    let p11 := fun hu => cl291 p10 hu
    let p12 := of_not_ne (fun hu => cl444 hu p6)
    let p13 := fun hu => cl322 p12 hu
    cl90 p4 p11 p13
  have cl498 : col 25 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl497 hu
    let p1 := fun hu => cl486 hu
    cl102 a0 p0 p1
  have cl500 : col 7 = 0 → False := fun a0 =>
    let p0 := fun hu => cl233 a0 hu
    cl498 p0
  have cl504 : False := 
    let p0 := of_not_ne (fun hu => cl498 hu)
    let p1 := fun hu => cl500 hu
    cl494 p0 p1
  exact cl504
