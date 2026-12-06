import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27441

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

end PEqualNP.Outside.L_lib_27441

open PEqualNP.Outside.L_lib_27441 in
theorem PEqualNP.Outside.L_lib_27441 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 9), (0, 10), (0, 12), (0, 33), (1, 11), (1, 13), (1, 35), (2, 9), (2, 21), (2, 33), (3, 4), (3, 14), (3, 17), (3, 18), (3, 19), (3, 22), (4, 6), (4, 10), (4, 33), (5, 19), (5, 22), (5, 24), (5, 29), (6, 14), (6, 21), (7, 11), (7, 22), (7, 23), (8, 11), (8, 23), (8, 35), (9, 28), (9, 32), (10, 21), (11, 15), (11, 17), (11, 19), (11, 29), (11, 34), (11, 36), (12, 21), (12, 32), (13, 24), (13, 27), (13, 29), (14, 16), (14, 26), (15, 20), (15, 27), (16, 21), (16, 25), (17, 20), (18, 21), (18, 26), (20, 23), (20, 35), (21, 28), (21, 30), (21, 31), (22, 34), (23, 30), (24, 34), (24, 36), (25, 26), (25, 28), (25, 32), (26, 31), (27, 35), (27, 36), (30, 33), (31, 32)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 1) (col0 11) (col0 n)
  have h : ∀ e ∈ [(0, 9), (0, 10), (0, 12), (0, 33), (1, 11), (1, 13), (1, 35), (2, 9), (2, 21), (2, 33), (3, 4), (3, 14), (3, 17), (3, 18), (3, 19), (3, 22), (4, 6), (4, 10), (4, 33), (5, 19), (5, 22), (5, 24), (5, 29), (6, 14), (6, 21), (7, 11), (7, 22), (7, 23), (8, 11), (8, 23), (8, 35), (9, 28), (9, 32), (10, 21), (11, 15), (11, 17), (11, 19), (11, 29), (11, 34), (11, 36), (12, 21), (12, 32), (13, 24), (13, 27), (13, 29), (14, 16), (14, 26), (15, 20), (15, 27), (16, 21), (16, 25), (17, 20), (18, 21), (18, 26), (20, 23), (20, 35), (21, 28), (21, 30), (21, 31), (22, 34), (23, 30), (24, 34), (24, 36), (25, 26), (25, 28), (25, 32), (26, 31), (27, 35), (27, 36), (30, 33), (31, 32)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 1) (col0 11) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 1 = 0 := perm_left (col0 1) (col0 11)
  have cv0 : col 11 = 1 := perm_right (col0 1) (col0 11) h_uv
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
  have e70 := (peel h).1
  have cl0 : col 1 ≠ 0 → False := fun h => h cu0
  have cl1 : col 11 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl3 : col 0 = 0 → col 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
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
  have cl88 : col 21 = 0 → col 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl103 : col 25 = 0 → col 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl109 : col 26 = 1 → col 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl137 : col 33 = 1 → col 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 0 = 0 → col 9 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl151 : col 0 = 1 → col 9 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl152 : col 0 = 2 → col 9 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl153 : col 0 = 0 → col 10 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl154 : col 0 = 1 → col 10 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl155 : col 0 = 2 → col 10 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl156 : col 0 = 0 → col 12 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl157 : col 0 = 1 → col 12 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl158 : col 0 = 2 → col 12 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl159 : col 0 = 0 → col 33 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl160 : col 0 = 1 → col 33 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl161 : col 0 = 2 → col 33 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl165 : col 1 = 0 → col 13 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl168 : col 1 = 0 → col 35 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl171 : col 2 = 0 → col 9 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl172 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl173 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl174 : col 2 = 0 → col 21 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl175 : col 2 = 1 → col 21 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl176 : col 2 = 2 → col 21 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl177 : col 2 = 0 → col 33 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl178 : col 2 = 1 → col 33 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl179 : col 2 = 2 → col 33 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl180 : col 3 = 0 → col 4 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl181 : col 3 = 1 → col 4 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl182 : col 3 = 2 → col 4 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl183 : col 3 = 0 → col 14 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl184 : col 3 = 1 → col 14 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl185 : col 3 = 2 → col 14 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl186 : col 3 = 0 → col 17 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl188 : col 3 = 2 → col 17 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl189 : col 3 = 0 → col 18 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl190 : col 3 = 1 → col 18 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl191 : col 3 = 2 → col 18 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl192 : col 3 = 0 → col 19 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl194 : col 3 = 2 → col 19 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl195 : col 3 = 0 → col 22 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl196 : col 3 = 1 → col 22 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl197 : col 3 = 2 → col 22 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl198 : col 4 = 0 → col 6 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl199 : col 4 = 1 → col 6 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl200 : col 4 = 2 → col 6 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl201 : col 4 = 0 → col 10 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl202 : col 4 = 1 → col 10 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl203 : col 4 = 2 → col 10 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl204 : col 4 = 0 → col 33 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl205 : col 4 = 1 → col 33 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl206 : col 4 = 2 → col 33 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl207 : col 5 = 0 → col 19 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl209 : col 5 = 2 → col 19 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl211 : col 5 = 1 → col 22 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl212 : col 5 = 2 → col 22 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl213 : col 5 = 0 → col 24 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl214 : col 5 = 1 → col 24 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl215 : col 5 = 2 → col 24 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl216 : col 5 = 0 → col 29 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl218 : col 5 = 2 → col 29 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl219 : col 6 = 0 → col 14 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl220 : col 6 = 1 → col 14 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl221 : col 6 = 2 → col 14 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl223 : col 6 = 1 → col 21 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl224 : col 6 = 2 → col 21 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl226 : col 7 = 1 → col 11 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl228 : col 7 = 0 → col 22 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl230 : col 7 = 2 → col 22 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl231 : col 7 = 0 → col 23 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl233 : col 7 = 2 → col 23 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl235 : col 8 = 1 → col 11 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl237 : col 8 = 0 → col 23 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl242 : col 8 = 2 → col 35 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl243 : col 9 = 0 → col 28 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl244 : col 9 = 1 → col 28 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl245 : col 9 = 2 → col 28 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl246 : col 9 = 0 → col 32 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl247 : col 9 = 1 → col 32 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl248 : col 9 = 2 → col 32 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl249 : col 10 = 0 → col 21 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl250 : col 10 = 1 → col 21 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl251 : col 10 = 2 → col 21 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl253 : col 11 = 1 → col 15 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl256 : col 11 = 1 → col 17 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl259 : col 11 = 1 → col 19 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl262 : col 11 = 1 → col 29 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl265 : col 11 = 1 → col 34 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl268 : col 11 = 1 → col 36 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl270 : col 12 = 0 → col 21 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl271 : col 12 = 1 → col 21 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl272 : col 12 = 2 → col 21 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl273 : col 12 = 0 → col 32 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl274 : col 12 = 1 → col 32 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl275 : col 12 = 2 → col 32 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl277 : col 13 = 1 → col 24 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl278 : col 13 = 2 → col 24 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl280 : col 13 = 1 → col 27 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl281 : col 13 = 2 → col 27 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl284 : col 13 = 2 → col 29 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl285 : col 14 = 0 → col 16 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl286 : col 14 = 1 → col 16 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl287 : col 14 = 2 → col 16 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl288 : col 14 = 0 → col 26 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl289 : col 14 = 1 → col 26 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl290 : col 14 = 2 → col 26 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl291 : col 15 = 0 → col 20 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl293 : col 15 = 2 → col 20 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl294 : col 15 = 0 → col 27 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl296 : col 15 = 2 → col 27 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl297 : col 16 = 0 → col 21 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl298 : col 16 = 1 → col 21 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl299 : col 16 = 2 → col 21 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl300 : col 16 = 0 → col 25 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl301 : col 16 = 1 → col 25 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl302 : col 16 = 2 → col 25 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl303 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl305 : col 17 = 2 → col 20 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl306 : col 18 = 0 → col 21 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl307 : col 18 = 1 → col 21 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl308 : col 18 = 2 → col 21 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl309 : col 18 = 0 → col 26 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl310 : col 18 = 1 → col 26 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl311 : col 18 = 2 → col 26 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl312 : col 20 = 0 → col 23 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl313 : col 20 = 1 → col 23 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl314 : col 20 = 2 → col 23 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl316 : col 20 = 1 → col 35 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl317 : col 20 = 2 → col 35 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl318 : col 21 = 0 → col 28 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl319 : col 21 = 1 → col 28 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl320 : col 21 = 2 → col 28 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl321 : col 21 = 0 → col 30 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl322 : col 21 = 1 → col 30 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl323 : col 21 = 2 → col 30 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl324 : col 21 = 0 → col 31 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl325 : col 21 = 1 → col 31 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl326 : col 21 = 2 → col 31 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl327 : col 22 = 0 → col 34 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl329 : col 22 = 2 → col 34 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl331 : col 23 = 1 → col 30 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl332 : col 23 = 2 → col 30 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl333 : col 24 = 0 → col 34 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl335 : col 24 = 2 → col 34 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl336 : col 24 = 0 → col 36 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl338 : col 24 = 2 → col 36 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl339 : col 25 = 0 → col 26 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl340 : col 25 = 1 → col 26 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl341 : col 25 = 2 → col 26 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl342 : col 25 = 0 → col 28 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl343 : col 25 = 1 → col 28 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl344 : col 25 = 2 → col 28 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl345 : col 25 = 0 → col 32 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl346 : col 25 = 1 → col 32 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl347 : col 25 = 2 → col 32 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl348 : col 26 = 0 → col 31 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl349 : col 26 = 1 → col 31 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl350 : col 26 = 2 → col 31 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl352 : col 27 = 1 → col 35 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl353 : col 27 = 2 → col 35 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl354 : col 27 = 0 → col 36 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl356 : col 27 = 2 → col 36 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl357 : col 30 = 0 → col 33 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl358 : col 30 = 1 → col 33 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl359 : col 30 = 2 → col 33 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl360 : col 31 = 0 → col 32 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl361 : col 31 = 1 → col 32 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl362 : col 31 = 2 → col 32 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl367 : col 13 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl165 p0 a0
  have cl368 : col 35 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl168 p0 a0
  have cl369 : col 7 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl226 a0 p0
  have cl370 : col 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl235 a0 p0
  have cl371 : col 15 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl253 p0 a0
  have cl372 : col 17 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl256 p0 a0
  have cl373 : col 19 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl259 p0 a0
  have cl374 : col 29 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl262 p0 a0
  have cl375 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl265 p0 a0
  have cl376 : col 36 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl268 p0 a0
  have cl377 : col 29 = 2 → col 5 ≠ 1 → col 24 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl218 hu a0
    let p1 := of_not_ne (fun hu => cl22 hu a1 p0)
    let p2 := fun hu => cl213 p1 hu
    let p3 := fun hu => cl367 hu
    let p4 := fun hu => cl284 hu a0
    let p5 := of_not_ne (fun hu => cl54 p3 hu p4)
    let p6 := fun hu => cl277 p5 hu
    cl98 p2 p6 a2
  have cl378 : col 21 = 0 → col 32 = 2 → col 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl270 hu a0
    let p1 := fun hu => cl275 hu a1
    let p2 := of_not_ne (fun hu => cl50 p0 hu p1)
    let p3 := fun hu => cl157 hu p2
    let p4 := fun hu => cl161 hu a2
    let p5 := of_not_ne (fun hu => cl2 hu p3 p4)
    let p6 := fun hu => cl174 hu a0
    let p7 := fun hu => cl179 hu a2
    let p8 := of_not_ne (fun hu => cl10 p6 hu p7)
    let p9 := fun hu => cl172 p8 hu
    let p10 := fun hu => cl248 hu a1
    let p11 := of_not_ne (fun hu => cl38 hu p9 p10)
    cl150 p5 p11
  have cl379 : col 0 = 0 → col 14 ≠ 2 → col 21 = 2 → col 32 = 2 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl153 a0 hu
    let p1 := fun hu => cl251 hu a2
    let p2 := of_not_ne (fun hu => cl42 p0 hu p1)
    let p3 := fun hu => cl202 hu p2
    let p4 := of_not_ne (fun hu => cl18 hu p3 a4)
    let p5 := fun hu => cl198 p4 hu
    let p6 := fun hu => cl224 hu a2
    let p7 := of_not_ne (fun hu => cl26 p5 hu p6)
    let p8 := fun hu => cl220 p7 hu
    let p9 := of_not_ne (fun hu => cl58 hu p8 a1)
    let p10 := fun hu => cl150 a0 hu
    let p11 := fun hu => cl248 hu a3
    let p12 := of_not_ne (fun hu => cl38 p10 hu p11)
    let p13 := fun hu => cl244 p12 hu
    let p14 := fun hu => cl320 a2 hu
    let p15 := of_not_ne (fun hu => cl114 hu p13 p14)
    let p16 := fun hu => cl342 hu p15
    let p17 := fun hu => cl347 hu a3
    let p18 := of_not_ne (fun hu => cl102 p16 hu p17)
    let p19 := fun hu => cl301 hu p18
    let p20 := fun hu => cl299 hu a2
    let p21 := of_not_ne (fun hu => cl66 hu p19 p20)
    cl285 p9 p21
  have cl380 : col 14 ≠ 2 → col 21 = 2 → col 32 = 2 → col 33 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl206 hu a3
    let p1 := fun hu => cl379 hu a0 a1 a2 p0
    let p2 := fun hu => cl161 hu a3
    let p3 := of_not_ne (fun hu => cl2 p1 hu p2)
    let p4 := fun hu => cl154 p3 hu
    let p5 := fun hu => cl251 hu a1
    let p6 := of_not_ne (fun hu => cl42 hu p4 p5)
    let p7 := fun hu => cl201 hu p6
    let p8 := of_not_ne (fun hu => cl18 p7 hu p0)
    let p9 := fun hu => cl199 p8 hu
    let p10 := fun hu => cl224 hu a1
    let p11 := of_not_ne (fun hu => cl26 hu p9 p10)
    let p12 := fun hu => cl219 p11 hu
    let p13 := of_not_ne (fun hu => cl58 p12 hu a0)
    let p14 := fun hu => cl151 p3 hu
    let p15 := fun hu => cl248 hu a2
    let p16 := of_not_ne (fun hu => cl38 hu p14 p15)
    let p17 := fun hu => cl243 p16 hu
    let p18 := fun hu => cl320 a1 hu
    let p19 := of_not_ne (fun hu => cl114 p17 hu p18)
    let p20 := fun hu => cl343 hu p19
    let p21 := fun hu => cl347 hu a2
    let p22 := of_not_ne (fun hu => cl102 hu p20 p21)
    let p23 := fun hu => cl300 hu p22
    let p24 := fun hu => cl299 hu a1
    let p25 := of_not_ne (fun hu => cl66 p23 hu p24)
    cl286 p13 p25
  have cl381 : col 31 = 1 → col 32 = 2 → col 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl349 hu a0
    let p1 := fun hu => cl378 hu a1 a2
    let p2 := fun hu => cl325 hu a0
    let p3 := of_not_ne (fun hu => cl86 p1 p2 hu)
    let p4 := of_not_ne (fun hu => cl380 hu p3 a1 a2)
    let p5 := fun hu => cl290 p4 hu
    let p6 := of_not_ne (fun hu => cl106 hu p0 p5)
    let p7 := fun hu => cl339 hu p6
    let p8 := fun hu => cl347 hu a1
    let p9 := of_not_ne (fun hu => cl102 p7 hu p8)
    let p10 := fun hu => cl343 p9 hu
    let p11 := fun hu => cl320 p3 hu
    let p12 := of_not_ne (fun hu => cl114 hu p10 p11)
    let p13 := fun hu => cl243 hu p12
    let p14 := fun hu => cl248 hu a1
    let p15 := of_not_ne (fun hu => cl38 p13 hu p14)
    let p16 := fun hu => cl151 hu p15
    let p17 := fun hu => cl161 hu a2
    let p18 := of_not_ne (fun hu => cl2 hu p16 p17)
    let p19 := fun hu => cl309 hu p6
    let p20 := fun hu => cl308 hu p3
    let p21 := of_not_ne (fun hu => cl74 p19 hu p20)
    let p22 := fun hu => cl190 hu p21
    let p23 := fun hu => cl185 hu p4
    let p24 := of_not_ne (fun hu => cl14 hu p22 p23)
    let p25 := fun hu => cl180 p24 hu
    let p26 := fun hu => cl206 hu a2
    let p27 := of_not_ne (fun hu => cl18 p25 hu p26)
    let p28 := fun hu => cl202 p27 hu
    let p29 := fun hu => cl251 hu p3
    let p30 := of_not_ne (fun hu => cl42 hu p28 p29)
    cl153 p18 p30
  have cl382 : col 21 = 2 → col 32 = 2 → col 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl381 hu a1 a2
    let p1 := fun hu => cl326 a0 hu
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl348 hu p2
    let p4 := of_not_ne (fun hu => cl380 hu a0 a1 a2)
    let p5 := fun hu => cl290 p4 hu
    let p6 := of_not_ne (fun hu => cl106 p3 hu p5)
    let p7 := fun hu => cl340 hu p6
    let p8 := fun hu => cl347 hu a1
    let p9 := of_not_ne (fun hu => cl102 hu p7 p8)
    let p10 := fun hu => cl342 p9 hu
    let p11 := fun hu => cl320 a0 hu
    let p12 := of_not_ne (fun hu => cl114 p10 hu p11)
    let p13 := fun hu => cl244 hu p12
    let p14 := fun hu => cl248 hu a1
    let p15 := of_not_ne (fun hu => cl38 hu p13 p14)
    let p16 := fun hu => cl150 hu p15
    let p17 := fun hu => cl161 hu a2
    let p18 := of_not_ne (fun hu => cl2 p16 hu p17)
    let p19 := fun hu => cl310 hu p6
    let p20 := fun hu => cl308 hu a0
    let p21 := of_not_ne (fun hu => cl74 hu p19 p20)
    let p22 := fun hu => cl189 hu p21
    let p23 := fun hu => cl185 hu p4
    let p24 := of_not_ne (fun hu => cl14 p22 hu p23)
    let p25 := fun hu => cl181 p24 hu
    let p26 := fun hu => cl206 hu a2
    let p27 := of_not_ne (fun hu => cl18 hu p25 p26)
    let p28 := fun hu => cl201 p27 hu
    let p29 := fun hu => cl251 hu a0
    let p30 := of_not_ne (fun hu => cl42 p28 hu p29)
    cl154 p18 p30
  have cl383 : col 32 = 2 → col 33 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl378 hu a0 a1
    let p1 := fun hu => cl382 hu a0 a1
    let p2 := of_not_ne (fun hu => cl86 p0 hu p1)
    let p3 := fun hu => cl271 hu p2
    let p4 := fun hu => cl275 hu a0
    let p5 := of_not_ne (fun hu => cl50 hu p3 p4)
    let p6 := fun hu => cl156 hu p5
    let p7 := fun hu => cl161 hu a1
    let p8 := of_not_ne (fun hu => cl2 p6 hu p7)
    let p9 := fun hu => cl175 hu p2
    let p10 := fun hu => cl179 hu a1
    let p11 := of_not_ne (fun hu => cl10 hu p9 p10)
    let p12 := fun hu => cl171 p11 hu
    let p13 := fun hu => cl248 hu a0
    let p14 := of_not_ne (fun hu => cl38 p12 hu p13)
    cl151 p8 p14
  have cl384 : col 3 = 0 → col 22 ≠ 2 → col 24 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl195 a0 hu
    let p1 := of_not_ne (fun hu => cl90 p0 hu a1)
    let p2 := fun hu => cl211 hu p1
    let p3 := fun hu => cl192 a0 hu
    let p4 := fun hu => cl373 hu
    let p5 := of_not_ne (fun hu => cl78 p3 p4 hu)
    let p6 := fun hu => cl209 hu p5
    let p7 := of_not_ne (fun hu => cl22 hu p2 p6)
    let p8 := fun hu => cl374 hu
    let p9 := fun hu => cl377 hu p2 a2
    let p10 := of_not_ne (fun hu => cl118 hu p8 p9)
    cl216 p7 p10
  have cl385 : col 26 = 0 → col 21 = 1 → col 4 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl309 hu a0
    let p1 := fun hu => cl307 hu a1
    let p2 := of_not_ne (fun hu => cl74 p0 p1 hu)
    let p3 := fun hu => cl191 hu p2
    let p4 := of_not_ne (fun hu => cl14 a3 hu p3)
    let p5 := fun hu => cl181 p4 hu
    let p6 := of_not_ne (fun hu => cl18 hu p5 a2)
    let p7 := fun hu => cl198 p6 hu
    let p8 := fun hu => cl223 hu a1
    let p9 := fun hu => cl288 hu a0
    let p10 := fun hu => cl184 p4 hu
    let p11 := of_not_ne (fun hu => cl58 p9 p10 hu)
    let p12 := fun hu => cl221 hu p11
    cl26 p7 p8 p12
  have cl386 : col 9 = 1 → col 21 ≠ 2 → col 33 = 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl172 hu a0
    let p1 := fun hu => cl179 hu a2
    let p2 := of_not_ne (fun hu => cl10 hu p0 p1)
    let p3 := fun hu => cl174 p2 hu
    let p4 := of_not_ne (fun hu => cl86 p3 hu a1)
    let p5 := fun hu => cl223 hu p4
    let p6 := fun hu => cl298 hu p4
    let p7 := fun hu => cl247 a0 hu
    let p8 := fun hu => cl383 hu a2
    let p9 := of_not_ne (fun hu => cl130 hu p7 p8)
    let p10 := fun hu => cl345 hu p9
    let p11 := fun hu => cl206 hu a2
    let p12 := fun hu => cl385 hu p4 p11 a3
    let p13 := fun hu => cl360 hu p9
    let p14 := fun hu => cl325 p4 hu
    let p15 := of_not_ne (fun hu => cl126 p13 p14 hu)
    let p16 := fun hu => cl350 hu p15
    let p17 := of_not_ne (fun hu => cl106 p12 hu p16)
    let p18 := fun hu => cl340 hu p17
    let p19 := of_not_ne (fun hu => cl102 p10 p18 hu)
    let p20 := fun hu => cl302 hu p19
    let p21 := of_not_ne (fun hu => cl66 hu p6 p20)
    let p22 := fun hu => cl285 hu p21
    let p23 := fun hu => cl289 hu p17
    let p24 := of_not_ne (fun hu => cl58 p22 p23 hu)
    let p25 := fun hu => cl221 hu p24
    let p26 := of_not_ne (fun hu => cl26 hu p5 p25)
    let p27 := fun hu => cl198 hu p26
    let p28 := fun hu => cl185 hu p24
    let p29 := of_not_ne (fun hu => cl14 a3 hu p28)
    let p30 := fun hu => cl181 p29 hu
    cl18 p27 p30 p11
  have cl387 : col 9 = 0 → col 21 ≠ 2 → col 33 = 2 → col 3 ≠ 0 → col 22 ≠ 2 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl171 hu a0
    let p1 := fun hu => cl179 hu a2
    let p2 := of_not_ne (fun hu => cl10 p0 hu p1)
    let p3 := fun hu => cl175 p2 hu
    let p4 := of_not_ne (fun hu => cl86 hu p3 a1)
    let p5 := fun hu => cl297 hu p4
    let p6 := fun hu => cl306 hu p4
    let p7 := fun hu => cl369 hu
    let p8 := fun hu => cl321 p4 hu
    let p9 := fun hu => cl359 hu a2
    let p10 := of_not_ne (fun hu => cl122 p8 hu p9)
    let p11 := fun hu => cl331 hu p10
    let p12 := of_not_ne (fun hu => cl94 a5 p11 hu)
    let p13 := fun hu => cl233 hu p12
    let p14 := of_not_ne (fun hu => cl30 hu p7 p13)
    let p15 := fun hu => cl228 p14 hu
    let p16 := of_not_ne (fun hu => cl90 p15 hu a4)
    let p17 := fun hu => cl196 hu p16
    let p18 := of_not_ne (fun hu => cl14 a3 p17 hu)
    let p19 := fun hu => cl191 p18 hu
    let p20 := of_not_ne (fun hu => cl74 p6 hu p19)
    let p21 := fun hu => cl310 p20 hu
    let p22 := fun hu => cl324 p4 hu
    let p23 := fun hu => cl246 a0 hu
    let p24 := fun hu => cl383 hu a2
    let p25 := of_not_ne (fun hu => cl130 p23 hu p24)
    let p26 := fun hu => cl361 hu p25
    let p27 := of_not_ne (fun hu => cl126 p22 p26 hu)
    let p28 := fun hu => cl350 hu p27
    let p29 := of_not_ne (fun hu => cl106 hu p21 p28)
    let p30 := fun hu => cl288 hu p29
    let p31 := fun hu => cl185 p18 hu
    let p32 := of_not_ne (fun hu => cl58 p30 hu p31)
    let p33 := fun hu => cl286 p32 hu
    let p34 := fun hu => cl339 hu p29
    let p35 := fun hu => cl346 hu p25
    let p36 := of_not_ne (fun hu => cl102 p34 p35 hu)
    let p37 := fun hu => cl302 hu p36
    cl66 p5 p33 p37
  have cl388 : col 26 = 0 → col 25 ≠ 1 → col 16 ≠ 0 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl288 hu a0
    let p1 := of_not_ne (fun hu => cl58 p0 hu a3)
    let p2 := fun hu => cl286 p1 hu
    let p3 := fun hu => cl339 hu a0
    let p4 := of_not_ne (fun hu => cl102 p3 a1 hu)
    let p5 := fun hu => cl302 hu p4
    cl66 a2 p2 p5
  have cl389 : col 21 = 0 → col 3 = 2 → col 28 ≠ 2 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl318 a0 hu
    let p1 := of_not_ne (fun hu => cl114 p0 hu a2)
    let p2 := fun hu => cl343 hu p1
    let p3 := fun hu => cl297 hu a0
    let p4 := fun hu => cl185 a1 hu
    let p5 := fun hu => cl388 hu p2 p3 p4
    let p6 := fun hu => cl306 hu a0
    let p7 := fun hu => cl191 a1 hu
    let p8 := of_not_ne (fun hu => cl74 p6 hu p7)
    let p9 := fun hu => cl310 p8 hu
    let p10 := of_not_ne (fun hu => cl106 p5 p9 hu)
    let p11 := fun hu => cl341 hu p10
    let p12 := of_not_ne (fun hu => cl102 hu p2 p11)
    let p13 := fun hu => cl345 p12 hu
    let p14 := fun hu => cl324 a0 hu
    let p15 := fun hu => cl350 p10 hu
    let p16 := of_not_ne (fun hu => cl126 p14 hu p15)
    let p17 := fun hu => cl361 p16 hu
    cl130 p13 p17 a3
  have cl390 : col 26 = 2 → col 25 ≠ 0 → col 31 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl350 a0 hu
    let p1 := of_not_ne (fun hu => cl126 hu a2 p0)
    let p2 := fun hu => cl360 p1 hu
    let p3 := fun hu => cl341 hu a0
    let p4 := of_not_ne (fun hu => cl102 a1 hu p3)
    let p5 := fun hu => cl346 p4 hu
    cl130 p2 p5 a3
  have cl391 : col 3 = 2 → col 28 ≠ 2 → col 21 ≠ 2 → col 33 = 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl383 hu a3
    let p1 := fun hu => cl389 hu a0 a1 p0
    let p2 := of_not_ne (fun hu => cl86 p1 hu a2)
    let p3 := fun hu => cl182 a0 hu
    let p4 := fun hu => cl385 hu p2 p3 a4
    let p5 := fun hu => cl319 p2 hu
    let p6 := of_not_ne (fun hu => cl114 hu p5 a1)
    let p7 := fun hu => cl342 hu p6
    let p8 := fun hu => cl325 p2 hu
    let p9 := fun hu => cl390 hu p7 p8 p0
    let p10 := of_not_ne (fun hu => cl106 p4 hu p9)
    let p11 := fun hu => cl289 hu p10
    let p12 := fun hu => cl185 a0 hu
    let p13 := of_not_ne (fun hu => cl58 hu p11 p12)
    let p14 := fun hu => cl285 p13 hu
    let p15 := fun hu => cl298 hu p2
    let p16 := fun hu => cl340 hu p10
    let p17 := of_not_ne (fun hu => cl102 p7 p16 hu)
    let p18 := fun hu => cl302 hu p17
    cl66 p14 p15 p18
  have cl392 : col 21 ≠ 2 → col 33 = 2 → col 3 ≠ 0 → col 22 ≠ 2 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl387 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl386 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => cl38 p0 p1 hu)
    let p3 := fun hu => cl245 p2 hu
    let p4 := fun hu => cl391 hu p3 a0 a1 a2
    let p5 := of_not_ne (fun hu => cl14 a2 hu p4)
    let p6 := fun hu => cl184 p5 hu
    let p7 := fun hu => cl181 p5 hu
    let p8 := fun hu => cl206 hu a1
    let p9 := of_not_ne (fun hu => cl18 hu p7 p8)
    let p10 := fun hu => cl198 p9 hu
    let p11 := fun hu => cl196 p5 hu
    let p12 := of_not_ne (fun hu => cl90 hu p11 a3)
    let p13 := fun hu => cl228 hu p12
    let p14 := fun hu => cl369 hu
    let p15 := of_not_ne (fun hu => cl30 p13 p14 hu)
    let p16 := fun hu => cl233 p15 hu
    let p17 := of_not_ne (fun hu => cl94 a4 hu p16)
    let p18 := fun hu => cl331 p17 hu
    let p19 := fun hu => cl359 hu a1
    let p20 := of_not_ne (fun hu => cl122 hu p18 p19)
    let p21 := fun hu => cl321 hu p20
    let p22 := of_not_ne (fun hu => cl86 p21 hu a0)
    let p23 := fun hu => cl223 hu p22
    let p24 := of_not_ne (fun hu => cl26 p10 p23 hu)
    let p25 := fun hu => cl221 p24 hu
    let p26 := of_not_ne (fun hu => cl58 hu p6 p25)
    let p27 := fun hu => cl285 p26 hu
    let p28 := fun hu => cl298 hu p22
    let p29 := of_not_ne (fun hu => cl66 p27 p28 hu)
    let p30 := fun hu => cl319 p22 hu
    let p31 := of_not_ne (fun hu => cl114 hu p30 p3)
    let p32 := fun hu => cl342 hu p31
    let p33 := fun hu => cl385 hu p22 p8 a2
    let p34 := fun hu => cl325 p22 hu
    let p35 := fun hu => cl383 hu a1
    let p36 := fun hu => cl390 hu p32 p34 p35
    let p37 := of_not_ne (fun hu => cl106 p33 hu p36)
    let p38 := fun hu => cl340 hu p37
    let p39 := of_not_ne (fun hu => cl102 p32 p38 hu)
    cl302 p29 p39
  have cl393 : col 25 = 0 → col 16 ≠ 2 → col 12 ≠ 2 → col 10 ≠ 2 → col 6 ≠ 2 → col 32 ≠ 2 → col 4 ≠ 2 → col 0 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl345 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a5)
    let p2 := fun hu => cl274 hu p1
    let p3 := of_not_ne (fun hu => cl50 hu p2 a2)
    let p4 := fun hu => cl156 hu p3
    let p5 := of_not_ne (fun hu => cl2 p4 hu a7)
    let p6 := fun hu => cl154 p5 hu
    let p7 := of_not_ne (fun hu => cl42 hu p6 a3)
    let p8 := fun hu => cl201 hu p7
    let p9 := of_not_ne (fun hu => cl18 p8 hu a6)
    let p10 := fun hu => cl199 p9 hu
    let p11 := of_not_ne (fun hu => cl26 hu p10 a4)
    let p12 := fun hu => cl219 p11 hu
    let p13 := fun hu => cl300 hu a0
    let p14 := of_not_ne (fun hu => cl66 p13 hu a1)
    let p15 := fun hu => cl286 hu p14
    let p16 := fun hu => cl181 hu p9
    let p17 := of_not_ne (fun hu => cl14 a8 p16 hu)
    let p18 := fun hu => cl185 p17 hu
    cl58 p12 p15 p18
  have cl395 : col 14 = 1 → col 26 ≠ 2 → col 31 ≠ 2 → col 12 ≠ 2 → col 10 ≠ 2 → col 6 ≠ 2 → col 32 ≠ 2 → col 4 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl220 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu p0 a5)
    let p2 := fun hu => cl198 hu p1
    let p3 := of_not_ne (fun hu => cl18 p2 hu a7)
    let p4 := fun hu => cl202 p3 hu
    let p5 := of_not_ne (fun hu => cl42 hu p4 a4)
    let p6 := fun hu => cl153 hu p5
    let p7 := of_not_ne (fun hu => cl2 p6 hu a8)
    let p8 := fun hu => cl289 a0 hu
    let p9 := of_not_ne (fun hu => cl106 hu p8 a1)
    let p10 := fun hu => cl348 p9 hu
    let p11 := of_not_ne (fun hu => cl126 p10 hu a2)
    let p12 := fun hu => cl361 p11 hu
    let p13 := of_not_ne (fun hu => cl130 hu p12 a6)
    let p14 := fun hu => cl273 hu p13
    let p15 := of_not_ne (fun hu => cl50 p14 hu a3)
    cl157 p7 p15
  have cl396 : col 14 = 0 → col 26 ≠ 2 → col 31 ≠ 2 → col 12 ≠ 2 → col 10 ≠ 2 → col 6 ≠ 2 → col 32 ≠ 2 → col 4 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl219 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 hu a5)
    let p2 := fun hu => cl199 hu p1
    let p3 := of_not_ne (fun hu => cl18 hu p2 a7)
    let p4 := fun hu => cl201 p3 hu
    let p5 := of_not_ne (fun hu => cl42 p4 hu a4)
    let p6 := fun hu => cl154 hu p5
    let p7 := of_not_ne (fun hu => cl2 hu p6 a8)
    let p8 := fun hu => cl288 a0 hu
    let p9 := of_not_ne (fun hu => cl106 p8 hu a1)
    let p10 := fun hu => cl349 p9 hu
    let p11 := of_not_ne (fun hu => cl126 hu p10 a2)
    let p12 := fun hu => cl360 p11 hu
    let p13 := of_not_ne (fun hu => cl130 p12 hu a6)
    let p14 := fun hu => cl274 hu p13
    let p15 := of_not_ne (fun hu => cl50 hu p14 a3)
    cl156 p7 p15
  have cl397 : col 26 ≠ 2 → col 31 ≠ 2 → col 18 ≠ 2 → col 12 ≠ 2 → col 10 ≠ 2 → col 6 ≠ 2 → col 32 ≠ 2 → col 4 ≠ 2 → col 0 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl396 hu a0 a1 a3 a4 a5 a6 a7 a8
    let p1 := fun hu => cl395 hu a0 a1 a3 a4 a5 a6 a7 a8
    let p2 := of_not_ne (fun hu => cl58 p0 p1 hu)
    let p3 := fun hu => cl185 hu p2
    let p4 := of_not_ne (fun hu => cl14 a9 hu p3)
    let p5 := fun hu => cl181 p4 hu
    let p6 := of_not_ne (fun hu => cl18 hu p5 a7)
    let p7 := fun hu => cl201 p6 hu
    let p8 := of_not_ne (fun hu => cl42 p7 hu a4)
    let p9 := fun hu => cl154 hu p8
    let p10 := of_not_ne (fun hu => cl2 hu p9 a8)
    let p11 := fun hu => cl156 p10 hu
    let p12 := of_not_ne (fun hu => cl50 p11 hu a3)
    let p13 := fun hu => cl190 p4 hu
    let p14 := of_not_ne (fun hu => cl74 hu p13 a2)
    let p15 := fun hu => cl309 p14 hu
    let p16 := of_not_ne (fun hu => cl106 p15 hu a0)
    let p17 := fun hu => cl349 p16 hu
    let p18 := of_not_ne (fun hu => cl126 hu p17 a1)
    let p19 := fun hu => cl360 p18 hu
    let p20 := of_not_ne (fun hu => cl130 p19 hu a6)
    cl274 p12 p20
  have cl398 : col 33 = 2 → col 3 ≠ 0 → col 22 ≠ 2 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl392 hu a0 a1 a2 a3)
    let p1 := fun hu => cl299 hu p0
    let p2 := fun hu => cl272 hu p0
    let p3 := fun hu => cl251 hu p0
    let p4 := fun hu => cl224 hu p0
    let p5 := fun hu => cl383 hu a0
    let p6 := fun hu => cl206 hu a0
    let p7 := fun hu => cl161 hu a0
    let p8 := fun hu => cl393 hu p1 p2 p3 p4 p5 p6 p7 a1
    let p9 := fun hu => cl326 p0 hu
    let p10 := fun hu => cl308 hu p0
    let p11 := of_not_ne (fun hu => cl397 hu p9 p10 p2 p3 p4 p5 p6 p7 a1)
    let p12 := fun hu => cl341 hu p11
    let p13 := of_not_ne (fun hu => cl102 p8 hu p12)
    let p14 := fun hu => cl301 hu p13
    let p15 := of_not_ne (fun hu => cl66 hu p14 p1)
    let p16 := fun hu => cl285 hu p15
    let p17 := fun hu => cl290 hu p11
    let p18 := of_not_ne (fun hu => cl58 p16 hu p17)
    let p19 := fun hu => cl220 hu p18
    let p20 := of_not_ne (fun hu => cl26 hu p19 p4)
    let p21 := fun hu => cl198 hu p20
    let p22 := of_not_ne (fun hu => cl18 p21 hu p6)
    let p23 := fun hu => cl346 p13 hu
    let p24 := of_not_ne (fun hu => cl130 hu p23 p5)
    let p25 := fun hu => cl273 hu p24
    let p26 := of_not_ne (fun hu => cl50 p25 hu p2)
    let p27 := fun hu => cl157 hu p26
    let p28 := of_not_ne (fun hu => cl2 hu p27 p7)
    let p29 := fun hu => cl153 p28 hu
    let p30 := of_not_ne (fun hu => cl42 p29 hu p3)
    cl202 p22 p30
  have cl399 : col 32 = 0 → col 9 ≠ 1 → col 0 ≠ 0 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl273 hu a0
    let p1 := of_not_ne (fun hu => cl50 p0 hu a3)
    let p2 := fun hu => cl157 hu p1
    let p3 := fun hu => cl246 hu a0
    let p4 := of_not_ne (fun hu => cl38 p3 a1 hu)
    let p5 := fun hu => cl152 hu p4
    cl2 a2 p2 p5
  have cl400 : col 14 = 1 → col 21 = 2 → col 32 ≠ 2 → col 33 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl289 a0 hu
    let p1 := fun hu => cl286 a0 hu
    let p2 := fun hu => cl299 hu a1
    let p3 := of_not_ne (fun hu => cl66 hu p1 p2)
    let p4 := fun hu => cl300 p3 hu
    let p5 := fun hu => cl220 hu a0
    let p6 := fun hu => cl224 hu a1
    let p7 := of_not_ne (fun hu => cl26 hu p5 p6)
    let p8 := fun hu => cl198 hu p7
    let p9 := fun hu => cl184 hu a0
    let p10 := of_not_ne (fun hu => cl14 a4 p9 hu)
    let p11 := fun hu => cl182 p10 hu
    let p12 := of_not_ne (fun hu => cl18 p8 hu p11)
    let p13 := fun hu => cl205 p12 hu
    let p14 := of_not_ne (fun hu => cl134 hu p13 a3)
    let p15 := fun hu => cl177 hu p14
    let p16 := fun hu => cl176 hu a1
    let p17 := of_not_ne (fun hu => cl10 p15 hu p16)
    let p18 := fun hu => cl172 p17 hu
    let p19 := fun hu => cl202 p12 hu
    let p20 := fun hu => cl251 hu a1
    let p21 := of_not_ne (fun hu => cl42 hu p19 p20)
    let p22 := fun hu => cl153 hu p21
    let p23 := fun hu => cl272 hu a1
    let p24 := fun hu => cl399 hu p18 p22 p23
    let p25 := of_not_ne (fun hu => cl130 p24 hu a2)
    let p26 := fun hu => cl361 hu p25
    let p27 := fun hu => cl390 hu p4 p26 a2
    let p28 := of_not_ne (fun hu => cl106 hu p0 p27)
    let p29 := fun hu => cl326 a1 hu
    let p30 := of_not_ne (fun hu => cl126 hu p26 p29)
    cl348 p28 p30
  have cl401 : col 33 = 1 → col 0 ≠ 0 → col 9 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl178 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a3)
    let p2 := fun hu => cl171 p1 hu
    let p3 := fun hu => cl160 hu a0
    let p4 := of_not_ne (fun hu => cl2 a1 p3 hu)
    let p5 := fun hu => cl152 p4 hu
    cl38 p2 a2 p5
  have cl402 : col 33 = 0 → col 4 ≠ 1 → col 30 ≠ 2 → col 3 ≠ 0 → col 22 ≠ 2 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl369 hu
    let p1 := fun hu => cl357 hu a0
    let p2 := of_not_ne (fun hu => cl122 p1 hu a2)
    let p3 := fun hu => cl331 hu p2
    let p4 := of_not_ne (fun hu => cl94 a5 p3 hu)
    let p5 := fun hu => cl233 hu p4
    let p6 := of_not_ne (fun hu => cl30 hu p0 p5)
    let p7 := fun hu => cl204 hu a0
    let p8 := of_not_ne (fun hu => cl18 p7 a1 hu)
    let p9 := fun hu => cl182 hu p8
    let p10 := of_not_ne (fun hu => cl14 a3 hu p9)
    let p11 := fun hu => cl196 p10 hu
    let p12 := of_not_ne (fun hu => cl90 hu p11 a4)
    cl228 p6 p12
  have cl403 : col 32 = 1 → col 33 = 1 → col 12 ≠ 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl247 hu a0
    let p1 := of_not_ne (fun hu => cl401 a1 hu p0 a3)
    let p2 := fun hu => cl274 hu a0
    let p3 := of_not_ne (fun hu => cl50 hu p2 a2)
    cl156 p1 p3
  have cl404 : col 21 = 2 → col 14 ≠ 2 → col 32 ≠ 2 → col 3 ≠ 0 → col 22 ≠ 2 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl398 hu a3 a4 a5
    let p1 := fun hu => cl400 hu a0 a2 p0 a3
    let p2 := of_not_ne (fun hu => cl58 hu p1 a1)
    let p3 := fun hu => cl288 p2 hu
    let p4 := fun hu => cl219 hu p2
    let p5 := fun hu => cl224 hu a0
    let p6 := of_not_ne (fun hu => cl26 p4 hu p5)
    let p7 := fun hu => cl199 hu p6
    let p8 := fun hu => cl323 a0 hu
    let p9 := fun hu => cl402 hu p7 p8 a3 a4 a5
    let p10 := of_not_ne (fun hu => cl134 p9 hu p0)
    let p11 := fun hu => cl272 hu a0
    let p12 := fun hu => cl176 hu a0
    let p13 := fun hu => cl403 hu p10 p11 p12
    let p14 := of_not_ne (fun hu => cl130 hu p13 a2)
    let p15 := fun hu => cl360 hu p14
    let p16 := fun hu => cl326 a0 hu
    let p17 := of_not_ne (fun hu => cl126 p15 hu p16)
    let p18 := fun hu => cl349 hu p17
    let p19 := fun hu => cl345 hu p14
    let p20 := fun hu => cl285 p2 hu
    let p21 := fun hu => cl299 hu a0
    let p22 := of_not_ne (fun hu => cl66 p20 hu p21)
    let p23 := fun hu => cl301 p22 hu
    let p24 := of_not_ne (fun hu => cl102 p19 p23 hu)
    let p25 := fun hu => cl341 p24 hu
    cl106 p3 p18 p25
  have cl405 : col 21 = 1 → col 32 = 0 → col 0 ≠ 1 → col 14 ≠ 2 → col 32 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl273 hu a1
    let p1 := fun hu => cl271 hu a0
    let p2 := of_not_ne (fun hu => cl50 p0 p1 hu)
    let p3 := fun hu => cl158 hu p2
    let p4 := of_not_ne (fun hu => cl2 hu a2 p3)
    let p5 := fun hu => cl153 p4 hu
    let p6 := fun hu => cl250 hu a0
    let p7 := of_not_ne (fun hu => cl42 p5 p6 hu)
    let p8 := fun hu => cl203 hu p7
    let p9 := fun hu => cl385 hu a0 p8 a5
    let p10 := fun hu => cl345 hu a1
    let p11 := fun hu => cl325 a0 hu
    let p12 := fun hu => cl390 hu p10 p11 a4
    let p13 := of_not_ne (fun hu => cl106 p9 hu p12)
    let p14 := fun hu => cl289 hu p13
    let p15 := of_not_ne (fun hu => cl58 hu p14 a3)
    let p16 := fun hu => cl285 p15 hu
    let p17 := fun hu => cl298 hu a0
    let p18 := fun hu => cl340 hu p13
    let p19 := of_not_ne (fun hu => cl102 p10 p18 hu)
    let p20 := fun hu => cl302 hu p19
    cl66 p16 p17 p20
  have cl406 : col 32 = 0 → col 33 = 1 → col 21 ≠ 2 → col 14 ≠ 2 → col 32 ≠ 2 → col 3 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl370 hu
    let p1 := fun hu => cl242 hu a6
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl237 p2 hu
    let p4 := fun hu => cl160 hu a1
    let p5 := fun hu => cl405 hu a0 p4 a3 a4 a5
    let p6 := of_not_ne (fun hu => cl86 hu p5 a2)
    let p7 := fun hu => cl321 p6 hu
    let p8 := fun hu => cl358 hu a1
    let p9 := of_not_ne (fun hu => cl122 p7 p8 hu)
    let p10 := fun hu => cl332 hu p9
    let p11 := of_not_ne (fun hu => cl94 p3 hu p10)
    let p12 := fun hu => cl313 hu p11
    let p13 := fun hu => cl317 hu a6
    let p14 := of_not_ne (fun hu => cl82 hu p12 p13)
    let p15 := fun hu => cl303 hu p14
    let p16 := fun hu => cl372 hu
    let p17 := of_not_ne (fun hu => cl70 p15 p16 hu)
    let p18 := fun hu => cl188 hu p17
    let p19 := of_not_ne (fun hu => cl14 a5 hu p18)
    let p20 := fun hu => cl184 p19 hu
    let p21 := of_not_ne (fun hu => cl58 hu p20 a3)
    let p22 := fun hu => cl288 p21 hu
    let p23 := fun hu => cl345 hu a0
    let p24 := fun hu => cl318 p6 hu
    let p25 := fun hu => cl246 hu a0
    let p26 := fun hu => cl174 hu p6
    let p27 := fun hu => cl178 hu a1
    let p28 := of_not_ne (fun hu => cl10 p26 p27 hu)
    let p29 := fun hu => cl173 p28 hu
    let p30 := of_not_ne (fun hu => cl38 p25 hu p29)
    let p31 := fun hu => cl244 p30 hu
    let p32 := of_not_ne (fun hu => cl114 p24 p31 hu)
    let p33 := fun hu => cl344 hu p32
    let p34 := of_not_ne (fun hu => cl102 p23 hu p33)
    let p35 := fun hu => cl340 p34 hu
    let p36 := fun hu => cl306 hu p6
    let p37 := fun hu => cl190 p19 hu
    let p38 := of_not_ne (fun hu => cl74 p36 p37 hu)
    let p39 := fun hu => cl311 p38 hu
    cl106 p22 p35 p39
  have cl407 : col 21 = 0 → col 12 ≠ 1 → col 9 ≠ 1 → col 2 ≠ 1 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl270 hu a0
    let p1 := of_not_ne (fun hu => cl50 p0 a1 hu)
    let p2 := fun hu => cl158 hu p1
    let p3 := of_not_ne (fun hu => cl2 hu a4 p2)
    let p4 := fun hu => cl174 hu a0
    let p5 := of_not_ne (fun hu => cl10 p4 a3 hu)
    let p6 := fun hu => cl173 p5 hu
    let p7 := of_not_ne (fun hu => cl38 hu a2 p6)
    cl150 p3 p7
  have cl408 : col 14 = 0 → col 28 ≠ 1 → col 16 ≠ 1 → col 10 ≠ 1 → col 6 ≠ 1 → col 25 ≠ 1 → col 9 ≠ 1 → col 4 ≠ 1 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl219 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 a4 hu)
    let p2 := fun hu => cl200 hu p1
    let p3 := of_not_ne (fun hu => cl18 hu a7 p2)
    let p4 := fun hu => cl201 p3 hu
    let p5 := of_not_ne (fun hu => cl42 p4 a3 hu)
    let p6 := fun hu => cl155 hu p5
    let p7 := of_not_ne (fun hu => cl2 hu a8 p6)
    let p8 := fun hu => cl285 a0 hu
    let p9 := of_not_ne (fun hu => cl66 p8 a2 hu)
    let p10 := fun hu => cl302 p9 hu
    let p11 := of_not_ne (fun hu => cl102 hu a5 p10)
    let p12 := fun hu => cl342 p11 hu
    let p13 := of_not_ne (fun hu => cl114 p12 a1 hu)
    let p14 := fun hu => cl245 hu p13
    let p15 := of_not_ne (fun hu => cl38 hu a6 p14)
    cl150 p7 p15
  have cl409 : col 33 = 1 → col 21 ≠ 2 → col 14 ≠ 2 → col 32 ≠ 2 → col 3 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl160 hu a0
    let p1 := fun hu => cl205 hu a0
    let p2 := fun hu => cl406 hu a0 a1 a2 a3 a4 a5
    let p3 := of_not_ne (fun hu => cl130 p2 hu a3)
    let p4 := fun hu => cl274 hu p3
    let p5 := fun hu => cl247 hu p3
    let p6 := fun hu => cl178 hu a0
    let p7 := fun hu => cl407 hu p4 p5 p6 p0
    let p8 := of_not_ne (fun hu => cl86 p7 hu a1)
    let p9 := fun hu => cl319 p8 hu
    let p10 := fun hu => cl298 hu p8
    let p11 := fun hu => cl250 hu p8
    let p12 := fun hu => cl223 hu p8
    let p13 := fun hu => cl346 hu p3
    let p14 := fun hu => cl408 hu p9 p10 p11 p12 p13 p5 p1 p0
    let p15 := of_not_ne (fun hu => cl58 p14 hu a2)
    let p16 := fun hu => cl184 hu p15
    let p17 := of_not_ne (fun hu => cl14 a4 p16 hu)
    let p18 := fun hu => cl182 p17 hu
    let p19 := of_not_ne (fun hu => cl18 hu p1 p18)
    let p20 := fun hu => cl201 p19 hu
    let p21 := of_not_ne (fun hu => cl42 p20 p11 hu)
    let p22 := fun hu => cl155 hu p21
    let p23 := of_not_ne (fun hu => cl2 hu p0 p22)
    let p24 := fun hu => cl150 p23 hu
    let p25 := fun hu => cl385 hu p8 p18 a4
    let p26 := fun hu => cl289 p15 hu
    let p27 := of_not_ne (fun hu => cl106 p25 p26 hu)
    let p28 := fun hu => cl361 hu p3
    let p29 := of_not_ne (fun hu => cl390 p27 hu p28 a3)
    let p30 := fun hu => cl342 p29 hu
    let p31 := of_not_ne (fun hu => cl114 p30 p9 hu)
    let p32 := fun hu => cl245 hu p31
    cl38 p24 p5 p32
  have cl410 : col 0 ≠ 1 → col 32 = 1 → col 30 ≠ 0 → col 0 ≠ 0 → col 21 ≠ 2 → col 14 ≠ 2 → col 3 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl274 hu a1
    let p1 := of_not_ne (fun hu => cl2 a3 a0 hu)
    let p2 := fun hu => cl158 p1 hu
    let p3 := of_not_ne (fun hu => cl50 hu p0 p2)
    let p4 := fun hu => cl270 p3 hu
    let p5 := of_not_ne (fun hu => cl86 p4 hu a4)
    let p6 := fun hu => cl319 p5 hu
    let p7 := fun hu => cl298 hu p5
    let p8 := fun hu => cl250 hu p5
    let p9 := fun hu => cl223 hu p5
    let p10 := fun hu => cl346 hu a1
    let p11 := fun hu => cl247 hu a1
    let p12 := fun hu => cl370 hu
    let p13 := fun hu => cl242 hu a7
    let p14 := of_not_ne (fun hu => cl34 hu p12 p13)
    let p15 := fun hu => cl237 p14 hu
    let p16 := fun hu => cl322 p5 hu
    let p17 := of_not_ne (fun hu => cl122 a2 p16 hu)
    let p18 := fun hu => cl332 hu p17
    let p19 := of_not_ne (fun hu => cl94 p15 hu p18)
    let p20 := fun hu => cl313 hu p19
    let p21 := fun hu => cl317 hu a7
    let p22 := of_not_ne (fun hu => cl82 hu p20 p21)
    let p23 := fun hu => cl303 hu p22
    let p24 := fun hu => cl372 hu
    let p25 := of_not_ne (fun hu => cl70 p23 p24 hu)
    let p26 := fun hu => cl188 hu p25
    let p27 := of_not_ne (fun hu => cl14 a6 hu p26)
    let p28 := fun hu => cl181 p27 hu
    let p29 := fun hu => cl408 hu p6 p7 p8 p9 p10 p11 p28 a0
    let p30 := fun hu => cl184 p27 hu
    cl58 p29 p30 a5
  have cl411 : col 21 = 1 → col 30 ≠ 0 → col 4 ≠ 0 → col 14 ≠ 2 → col 3 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl370 hu
    let p1 := fun hu => cl242 hu a5
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl237 p2 hu
    let p4 := fun hu => cl322 a0 hu
    let p5 := of_not_ne (fun hu => cl122 a1 p4 hu)
    let p6 := fun hu => cl332 hu p5
    let p7 := of_not_ne (fun hu => cl94 p3 hu p6)
    let p8 := fun hu => cl313 hu p7
    let p9 := fun hu => cl317 hu a5
    let p10 := of_not_ne (fun hu => cl82 hu p8 p9)
    let p11 := fun hu => cl303 hu p10
    let p12 := fun hu => cl372 hu
    let p13 := of_not_ne (fun hu => cl70 p11 p12 hu)
    let p14 := fun hu => cl188 hu p13
    let p15 := of_not_ne (fun hu => cl14 a4 hu p14)
    let p16 := fun hu => cl184 p15 hu
    let p17 := of_not_ne (fun hu => cl58 hu p16 a3)
    let p18 := fun hu => cl219 hu p17
    let p19 := fun hu => cl223 hu a0
    let p20 := fun hu => cl181 p15 hu
    let p21 := of_not_ne (fun hu => cl18 a2 p20 hu)
    let p22 := fun hu => cl200 p21 hu
    cl26 p18 p19 p22
  have cl412 : col 32 = 1 → col 30 ≠ 0 → col 4 ≠ 0 → col 0 ≠ 0 → col 21 ≠ 2 → col 14 ≠ 2 → col 3 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl411 hu a1 a2 a5 a6 a7
    let p1 := of_not_ne (fun hu => cl86 hu p0 a4)
    let p2 := fun hu => cl249 hu p1
    let p3 := of_not_ne (fun hu => cl410 hu a0 a1 a3 a4 a5 a6 a7)
    let p4 := fun hu => cl154 p3 hu
    let p5 := of_not_ne (fun hu => cl42 p2 p4 hu)
    let p6 := fun hu => cl203 hu p5
    let p7 := of_not_ne (fun hu => cl18 a2 hu p6)
    let p8 := fun hu => cl181 hu p7
    let p9 := of_not_ne (fun hu => cl14 a6 p8 hu)
    let p10 := fun hu => cl306 hu p1
    let p11 := fun hu => cl346 hu a0
    let p12 := fun hu => cl297 hu p1
    let p13 := fun hu => cl388 hu p11 p12 a5
    let p14 := fun hu => cl324 p1 hu
    let p15 := fun hu => cl361 hu a0
    let p16 := of_not_ne (fun hu => cl126 p14 p15 hu)
    let p17 := fun hu => cl350 hu p16
    let p18 := of_not_ne (fun hu => cl106 p13 hu p17)
    let p19 := fun hu => cl310 hu p18
    let p20 := of_not_ne (fun hu => cl74 p10 p19 hu)
    cl191 p9 p20
  have cl413 : col 4 = 1 → col 9 ≠ 0 → col 21 = 0 → col 0 ≠ 0 → col 32 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl249 hu a2
    let p1 := fun hu => cl202 a0 hu
    let p2 := of_not_ne (fun hu => cl42 p0 p1 hu)
    let p3 := fun hu => cl155 hu p2
    let p4 := of_not_ne (fun hu => cl2 a3 hu p3)
    let p5 := fun hu => cl151 p4 hu
    let p6 := fun hu => cl181 hu a0
    let p7 := of_not_ne (fun hu => cl14 a5 p6 hu)
    let p8 := of_not_ne (fun hu => cl389 a2 p7 hu a4)
    let p9 := fun hu => cl245 hu p8
    cl38 a1 p5 p9
  have cl414 : col 14 ≠ 2 → col 32 ≠ 2 → col 3 ≠ 0 → col 22 ≠ 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl370 hu
    let p1 := fun hu => cl242 hu a4
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl237 p2 hu
    let p4 := fun hu => cl404 hu a0 a1 a2 a3 p3
    let p5 := fun hu => cl409 hu p4 a0 a1 a2 a4
    let p6 := fun hu => cl398 hu a2 a3 p3
    let p7 := of_not_ne (fun hu => cl134 hu p5 p6)
    let p8 := fun hu => cl357 hu p7
    let p9 := fun hu => cl204 hu p7
    let p10 := fun hu => cl159 hu p7
    let p11 := fun hu => cl412 hu p8 p9 p10 p4 a0 a2 a4
    let p12 := of_not_ne (fun hu => cl130 hu p11 a1)
    let p13 := fun hu => cl345 hu p12
    let p14 := fun hu => cl246 hu p12
    let p15 := fun hu => cl411 hu p8 p9 a0 a2 a4
    let p16 := of_not_ne (fun hu => cl86 hu p15 p4)
    let p17 := fun hu => cl413 hu p14 p16 p10 a1 a2
    let p18 := of_not_ne (fun hu => cl18 p9 p17 hu)
    let p19 := fun hu => cl182 hu p18
    let p20 := of_not_ne (fun hu => cl14 a2 hu p19)
    let p21 := fun hu => cl184 p20 hu
    let p22 := of_not_ne (fun hu => cl58 hu p21 a0)
    let p23 := fun hu => cl288 p22 hu
    let p24 := fun hu => cl306 hu p16
    let p25 := fun hu => cl190 p20 hu
    let p26 := of_not_ne (fun hu => cl74 p24 p25 hu)
    let p27 := fun hu => cl311 p26 hu
    let p28 := of_not_ne (fun hu => cl106 p23 hu p27)
    let p29 := fun hu => cl340 hu p28
    let p30 := of_not_ne (fun hu => cl102 p13 p29 hu)
    let p31 := fun hu => cl318 p16 hu
    let p32 := fun hu => cl249 hu p16
    let p33 := fun hu => cl203 p18 hu
    let p34 := of_not_ne (fun hu => cl42 p32 hu p33)
    let p35 := fun hu => cl154 hu p34
    let p36 := of_not_ne (fun hu => cl2 p10 p35 hu)
    let p37 := fun hu => cl158 p36 hu
    let p38 := of_not_ne (fun hu => cl399 p12 hu p10 p37)
    let p39 := fun hu => cl244 p38 hu
    let p40 := of_not_ne (fun hu => cl114 p31 p39 hu)
    cl344 p30 p40
  have cl415 : col 21 = 0 → col 12 ≠ 2 → col 0 ≠ 0 → col 16 ≠ 2 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl318 a0 hu
    let p1 := fun hu => cl270 hu a0
    let p2 := of_not_ne (fun hu => cl50 p1 hu a1)
    let p3 := fun hu => cl274 p2 hu
    let p4 := of_not_ne (fun hu => cl130 hu p3 a4)
    let p5 := of_not_ne (fun hu => cl399 p4 hu a2 a1)
    let p6 := fun hu => cl244 p5 hu
    let p7 := fun hu => cl345 hu p4
    let p8 := fun hu => cl297 hu a0
    let p9 := of_not_ne (fun hu => cl66 p8 hu a3)
    let p10 := fun hu => cl301 p9 hu
    let p11 := of_not_ne (fun hu => cl102 p7 p10 hu)
    let p12 := fun hu => cl344 p11 hu
    cl114 p0 p6 p12
  have cl416 : col 0 = 2 → col 21 ≠ 2 → col 0 ≠ 0 → col 16 ≠ 2 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl158 a0 hu
    let p1 := fun hu => cl415 hu p0 a2 a3 a4
    let p2 := of_not_ne (fun hu => cl86 p1 hu a1)
    let p3 := fun hu => cl271 hu p2
    let p4 := of_not_ne (fun hu => cl50 hu p3 p0)
    let p5 := fun hu => cl273 p4 hu
    let p6 := of_not_ne (fun hu => cl130 p5 hu a4)
    let p7 := fun hu => cl247 hu p6
    let p8 := fun hu => cl152 a0 hu
    let p9 := of_not_ne (fun hu => cl38 hu p7 p8)
    let p10 := fun hu => cl243 p9 hu
    let p11 := fun hu => cl319 p2 hu
    let p12 := fun hu => cl298 hu p2
    let p13 := of_not_ne (fun hu => cl66 hu p12 a3)
    let p14 := fun hu => cl300 p13 hu
    let p15 := fun hu => cl346 hu p6
    let p16 := of_not_ne (fun hu => cl102 p14 p15 hu)
    let p17 := fun hu => cl344 p16 hu
    cl114 p10 p11 p17
  have cl417 : col 33 = 0 → col 4 ≠ 1 → col 16 ≠ 2 → col 32 ≠ 2 → col 3 ≠ 0 → col 22 ≠ 2 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl159 hu a0
    let p1 := of_not_ne (fun hu => cl402 a0 a1 hu a4 a5 a6)
    let p2 := fun hu => cl323 hu p1
    let p3 := fun hu => cl416 hu p2 p0 a2 a3
    let p4 := of_not_ne (fun hu => cl2 p0 hu p3)
    let p5 := fun hu => cl154 p4 hu
    let p6 := fun hu => cl204 hu a0
    let p7 := of_not_ne (fun hu => cl18 p6 a1 hu)
    let p8 := fun hu => cl203 p7 hu
    let p9 := of_not_ne (fun hu => cl42 hu p5 p8)
    let p10 := fun hu => cl249 p9 hu
    let p11 := of_not_ne (fun hu => cl86 p10 hu p2)
    let p12 := fun hu => cl298 hu p11
    let p13 := of_not_ne (fun hu => cl66 hu p12 a2)
    let p14 := fun hu => cl300 p13 hu
    let p15 := fun hu => cl151 p4 hu
    let p16 := fun hu => cl177 hu a0
    let p17 := fun hu => cl175 hu p11
    let p18 := of_not_ne (fun hu => cl10 p16 p17 hu)
    let p19 := fun hu => cl173 p18 hu
    let p20 := of_not_ne (fun hu => cl38 hu p15 p19)
    let p21 := fun hu => cl246 p20 hu
    let p22 := of_not_ne (fun hu => cl130 p21 hu a3)
    let p23 := fun hu => cl346 hu p22
    let p24 := fun hu => cl243 p20 hu
    let p25 := fun hu => cl319 p11 hu
    let p26 := of_not_ne (fun hu => cl114 p24 p25 hu)
    let p27 := fun hu => cl344 hu p26
    cl102 p14 p23 p27
  have cl418 : col 0 ≠ 0 → col 33 = 1 → col 18 ≠ 1 → col 26 ≠ 2 → col 16 ≠ 2 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl160 hu a1
    let p1 := of_not_ne (fun hu => cl2 a0 p0 hu)
    let p2 := of_not_ne (fun hu => cl416 p1 hu a0 a4 a5)
    let p3 := fun hu => cl308 hu p2
    let p4 := of_not_ne (fun hu => cl74 hu a2 p3)
    let p5 := fun hu => cl309 p4 hu
    let p6 := of_not_ne (fun hu => cl106 p5 hu a3)
    let p7 := fun hu => cl158 p1 hu
    let p8 := fun hu => cl176 hu p2
    let p9 := fun hu => cl403 hu a1 p7 p8
    let p10 := of_not_ne (fun hu => cl130 hu p9 a5)
    let p11 := fun hu => cl360 hu p10
    let p12 := fun hu => cl326 p2 hu
    let p13 := of_not_ne (fun hu => cl126 p11 hu p12)
    cl349 p6 p13
  have cl419 : col 21 = 2 → col 33 = 1 → col 18 ≠ 1 → col 26 ≠ 2 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl308 hu a0
    let p1 := of_not_ne (fun hu => cl74 hu a2 p0)
    let p2 := fun hu => cl309 p1 hu
    let p3 := of_not_ne (fun hu => cl106 p2 hu a3)
    let p4 := fun hu => cl272 hu a0
    let p5 := fun hu => cl176 hu a0
    let p6 := fun hu => cl403 hu a1 p4 p5
    let p7 := of_not_ne (fun hu => cl130 hu p6 a4)
    let p8 := fun hu => cl360 hu p7
    let p9 := fun hu => cl326 a0 hu
    let p10 := of_not_ne (fun hu => cl126 p8 hu p9)
    cl349 p3 p10
  have cl420 : col 21 = 1 → col 10 ≠ 0 → col 4 ≠ 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl223 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu p0 a3)
    let p2 := fun hu => cl198 hu p1
    let p3 := fun hu => cl250 hu a0
    let p4 := of_not_ne (fun hu => cl42 a1 p3 hu)
    let p5 := fun hu => cl203 hu p4
    cl18 p2 a2 p5
  have cl421 : col 32 ≠ 2 → col 3 ≠ 0 → col 22 ≠ 2 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl414 hu a0 a1 a2 a3)
    let p1 := fun hu => cl185 hu p0
    let p2 := of_not_ne (fun hu => cl14 a1 hu p1)
    let p3 := fun hu => cl181 p2 hu
    let p4 := fun hu => cl287 p0 hu
    let p5 := fun hu => cl370 hu
    let p6 := fun hu => cl242 hu a3
    let p7 := of_not_ne (fun hu => cl34 hu p5 p6)
    let p8 := fun hu => cl237 p7 hu
    let p9 := fun hu => cl417 hu p3 p4 a0 a1 a2 p8
    let p10 := fun hu => cl398 hu a1 a2 p8
    let p11 := of_not_ne (fun hu => cl134 p9 hu p10)
    let p12 := fun hu => cl190 p2 hu
    let p13 := fun hu => cl290 p0 hu
    let p14 := of_not_ne (fun hu => cl418 hu p11 p12 p13 p4 a0)
    let p15 := fun hu => cl150 p14 hu
    let p16 := fun hu => cl153 p14 hu
    let p17 := fun hu => cl221 hu p0
    let p18 := fun hu => cl420 hu p16 p3 p17
    let p19 := fun hu => cl419 hu p11 p12 p13 a0
    let p20 := of_not_ne (fun hu => cl86 hu p18 p19)
    let p21 := fun hu => cl174 hu p20
    let p22 := fun hu => cl178 hu p11
    let p23 := of_not_ne (fun hu => cl10 p21 p22 hu)
    let p24 := fun hu => cl173 p23 hu
    let p25 := of_not_ne (fun hu => cl38 p15 hu p24)
    let p26 := fun hu => cl247 p25 hu
    let p27 := of_not_ne (fun hu => cl130 hu p26 a0)
    let p28 := fun hu => cl345 hu p27
    let p29 := fun hu => cl297 hu p20
    let p30 := of_not_ne (fun hu => cl66 p29 hu p4)
    let p31 := fun hu => cl301 p30 hu
    let p32 := fun hu => cl318 p20 hu
    let p33 := fun hu => cl244 p25 hu
    let p34 := of_not_ne (fun hu => cl114 p32 p33 hu)
    let p35 := fun hu => cl344 hu p34
    cl102 p28 p31 p35
  have cl422 : col 21 = 0 → col 14 = 2 → col 32 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl297 hu a0
    let p1 := fun hu => cl287 a1 hu
    let p2 := of_not_ne (fun hu => cl66 p0 hu p1)
    let p3 := fun hu => cl301 p2 hu
    let p4 := fun hu => cl347 hu a2
    let p5 := of_not_ne (fun hu => cl102 hu p3 p4)
    let p6 := fun hu => cl324 a0 hu
    let p7 := fun hu => cl362 hu a2
    let p8 := of_not_ne (fun hu => cl126 p6 hu p7)
    let p9 := fun hu => cl349 hu p8
    let p10 := fun hu => cl290 a1 hu
    let p11 := of_not_ne (fun hu => cl106 hu p9 p10)
    cl339 p5 p11
  have cl423 : col 14 = 2 → col 21 ≠ 2 → col 32 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl422 hu a0 a2
    let p1 := of_not_ne (fun hu => cl86 p0 hu a1)
    let p2 := fun hu => cl298 hu p1
    let p3 := fun hu => cl287 a0 hu
    let p4 := of_not_ne (fun hu => cl66 hu p2 p3)
    let p5 := fun hu => cl300 p4 hu
    let p6 := fun hu => cl347 hu a2
    let p7 := of_not_ne (fun hu => cl102 p5 hu p6)
    let p8 := fun hu => cl325 p1 hu
    let p9 := fun hu => cl362 hu a2
    let p10 := of_not_ne (fun hu => cl126 hu p8 p9)
    let p11 := fun hu => cl348 hu p10
    let p12 := fun hu => cl290 a0 hu
    let p13 := of_not_ne (fun hu => cl106 p11 hu p12)
    cl340 p7 p13
  have cl424 : col 4 = 0 → col 0 ≠ 0 → col 10 ≠ 1 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl204 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a3)
    let p2 := fun hu => cl160 hu p1
    let p3 := fun hu => cl201 a0 hu
    let p4 := of_not_ne (fun hu => cl42 p3 a2 hu)
    let p5 := fun hu => cl155 hu p4
    cl2 a1 p2 p5
  have cl425 : col 21 = 1 → col 14 ≠ 2 → col 12 ≠ 2 → col 33 ≠ 2 → col 3 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl223 hu a0
    let p1 := fun hu => cl271 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p1 a2)
    let p3 := fun hu => cl156 hu p2
    let p4 := fun hu => cl250 hu a0
    let p5 := fun hu => cl424 hu p3 p4 a3
    let p6 := of_not_ne (fun hu => cl411 a0 hu p5 a1 a4 a5)
    let p7 := fun hu => cl357 p6 hu
    let p8 := of_not_ne (fun hu => cl134 p7 hu a3)
    let p9 := fun hu => cl205 hu p8
    let p10 := of_not_ne (fun hu => cl18 p5 p9 hu)
    let p11 := fun hu => cl200 p10 hu
    let p12 := of_not_ne (fun hu => cl26 hu p0 p11)
    let p13 := fun hu => cl219 p12 hu
    let p14 := fun hu => cl182 hu p10
    let p15 := of_not_ne (fun hu => cl14 a4 hu p14)
    let p16 := fun hu => cl184 p15 hu
    cl58 p13 p16 a1
  have cl426 : col 3 = 1 → col 26 ≠ 1 → col 18 ≠ 0 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl184 a0 hu
    let p1 := of_not_ne (fun hu => cl58 hu p0 a3)
    let p2 := fun hu => cl288 p1 hu
    let p3 := fun hu => cl190 a0 hu
    let p4 := of_not_ne (fun hu => cl74 a2 p3 hu)
    let p5 := fun hu => cl311 p4 hu
    cl106 p2 a1 p5
  have cl427 : col 21 ≠ 2 → col 3 ≠ 0 → col 22 ≠ 2 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl421 hu a1 a2 a3)
    let p1 := fun hu => cl423 hu a0 p0
    let p2 := fun hu => cl275 hu p0
    let p3 := fun hu => cl383 p0 hu
    let p4 := fun hu => cl425 hu p1 p2 p3 a1 a3
    let p5 := of_not_ne (fun hu => cl86 hu p4 a0)
    let p6 := fun hu => cl249 hu p5
    let p7 := fun hu => cl321 p5 hu
    let p8 := fun hu => cl370 hu
    let p9 := fun hu => cl242 hu a3
    let p10 := of_not_ne (fun hu => cl34 hu p8 p9)
    let p11 := fun hu => cl237 p10 hu
    let p12 := fun hu => cl372 hu
    let p13 := fun hu => cl324 p5 hu
    let p14 := fun hu => cl362 hu p0
    let p15 := of_not_ne (fun hu => cl126 p13 hu p14)
    let p16 := fun hu => cl349 hu p15
    let p17 := fun hu => cl306 hu p5
    let p18 := fun hu => cl426 hu p16 p17 p1
    let p19 := of_not_ne (fun hu => cl14 a1 p18 hu)
    let p20 := fun hu => cl188 p19 hu
    let p21 := of_not_ne (fun hu => cl70 hu p12 p20)
    let p22 := fun hu => cl303 p21 hu
    let p23 := fun hu => cl317 hu a3
    let p24 := of_not_ne (fun hu => cl82 p22 hu p23)
    let p25 := fun hu => cl313 p24 hu
    let p26 := of_not_ne (fun hu => cl94 p11 p25 hu)
    let p27 := fun hu => cl332 p26 hu
    let p28 := of_not_ne (fun hu => cl122 p7 hu p27)
    let p29 := fun hu => cl358 p28 hu
    let p30 := of_not_ne (fun hu => cl134 hu p29 p3)
    let p31 := of_not_ne (fun hu => cl402 p30 hu p27 a1 a2 p11)
    let p32 := fun hu => cl202 p31 hu
    let p33 := fun hu => cl159 hu p30
    let p34 := fun hu => cl270 hu p5
    let p35 := of_not_ne (fun hu => cl50 p34 hu p2)
    let p36 := fun hu => cl157 hu p35
    let p37 := of_not_ne (fun hu => cl2 p33 p36 hu)
    let p38 := fun hu => cl155 p37 hu
    cl42 p6 p32 p38
  have cl428 : col 4 = 1 → col 14 ≠ 2 → col 28 ≠ 2 → col 16 ≠ 2 → col 6 ≠ 2 → col 2 ≠ 2 → col 25 ≠ 2 → col 9 ≠ 2 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl199 a0 hu
    let p1 := of_not_ne (fun hu => cl26 hu p0 a4)
    let p2 := fun hu => cl219 p1 hu
    let p3 := of_not_ne (fun hu => cl58 p2 hu a1)
    let p4 := fun hu => cl286 p3 hu
    let p5 := of_not_ne (fun hu => cl66 hu p4 a3)
    let p6 := fun hu => cl300 p5 hu
    let p7 := of_not_ne (fun hu => cl102 p6 hu a6)
    let p8 := fun hu => cl205 a0 hu
    let p9 := of_not_ne (fun hu => cl134 hu p8 a8)
    let p10 := fun hu => cl177 hu p9
    let p11 := of_not_ne (fun hu => cl10 p10 hu a5)
    let p12 := fun hu => cl172 p11 hu
    let p13 := of_not_ne (fun hu => cl38 hu p12 a7)
    let p14 := fun hu => cl243 p13 hu
    let p15 := of_not_ne (fun hu => cl114 p14 hu a2)
    cl343 p7 p15
  have cl429 : col 4 ≠ 2 → col 33 = 1 → col 4 ≠ 1 → col 14 ≠ 2 → col 21 = 2 → col 32 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl18 hu a2 a0)
    let p1 := fun hu => cl198 p0 hu
    let p2 := fun hu => cl224 hu a4
    let p3 := of_not_ne (fun hu => cl26 p1 hu p2)
    let p4 := fun hu => cl220 p3 hu
    let p5 := of_not_ne (fun hu => cl58 hu p4 a3)
    let p6 := fun hu => cl285 p5 hu
    let p7 := fun hu => cl299 hu a4
    let p8 := of_not_ne (fun hu => cl66 p6 hu p7)
    let p9 := fun hu => cl379 hu a3 a4 a5 a0
    let p10 := fun hu => cl176 hu a4
    let p11 := of_not_ne (fun hu => cl401 a1 p9 hu p10)
    let p12 := fun hu => cl244 p11 hu
    let p13 := fun hu => cl320 a4 hu
    let p14 := of_not_ne (fun hu => cl114 hu p12 p13)
    let p15 := fun hu => cl342 hu p14
    let p16 := fun hu => cl347 hu a5
    let p17 := of_not_ne (fun hu => cl102 p15 hu p16)
    cl301 p8 p17
  have cl430 : col 14 ≠ 2 → col 21 = 2 → col 32 = 2 → col 3 ≠ 0 → col 22 ≠ 2 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl320 a1 hu
    let p1 := fun hu => cl299 hu a1
    let p2 := fun hu => cl224 hu a1
    let p3 := fun hu => cl176 hu a1
    let p4 := fun hu => cl347 hu a2
    let p5 := fun hu => cl248 hu a2
    let p6 := fun hu => cl383 a2 hu
    let p7 := fun hu => cl428 hu a0 p0 p1 p2 p3 p4 p5 p6
    let p8 := fun hu => cl323 a1 hu
    let p9 := fun hu => cl402 hu p7 p8 a3 a4 a5
    let p10 := of_not_ne (fun hu => cl134 p9 hu p6)
    let p11 := of_not_ne (fun hu => cl429 hu p10 p7 a0 a1 a2)
    let p12 := fun hu => cl182 hu p11
    let p13 := of_not_ne (fun hu => cl14 a3 hu p12)
    let p14 := fun hu => cl184 p13 hu
    let p15 := of_not_ne (fun hu => cl58 hu p14 a0)
    let p16 := fun hu => cl285 p15 hu
    let p17 := of_not_ne (fun hu => cl66 p16 hu p1)
    let p18 := fun hu => cl178 hu p10
    let p19 := of_not_ne (fun hu => cl10 hu p18 p3)
    let p20 := fun hu => cl171 p19 hu
    let p21 := of_not_ne (fun hu => cl38 p20 hu p5)
    let p22 := fun hu => cl244 p21 hu
    let p23 := of_not_ne (fun hu => cl114 hu p22 p0)
    let p24 := fun hu => cl342 hu p23
    let p25 := of_not_ne (fun hu => cl102 p24 hu p4)
    cl301 p17 p25
  have cl431 : col 22 ≠ 2 → col 35 = 2 → col 24 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl384 hu a0 a2
    let p1 := of_not_ne (fun hu => cl427 hu p0 a0 a1)
    let p2 := of_not_ne (fun hu => cl421 hu p0 a0 a1)
    let p3 := fun hu => cl370 hu
    let p4 := fun hu => cl242 hu a1
    let p5 := of_not_ne (fun hu => cl34 hu p3 p4)
    let p6 := fun hu => cl237 p5 hu
    let p7 := of_not_ne (fun hu => cl430 hu p1 p2 p0 a0 p6)
    let p8 := fun hu => cl185 hu p7
    let p9 := of_not_ne (fun hu => cl14 p0 hu p8)
    let p10 := fun hu => cl190 p9 hu
    let p11 := fun hu => cl308 hu p1
    let p12 := of_not_ne (fun hu => cl74 hu p10 p11)
    let p13 := fun hu => cl309 p12 hu
    let p14 := fun hu => cl290 p7 hu
    let p15 := of_not_ne (fun hu => cl106 p13 hu p14)
    let p16 := fun hu => cl340 hu p15
    let p17 := fun hu => cl347 hu p2
    let p18 := of_not_ne (fun hu => cl102 hu p16 p17)
    let p19 := fun hu => cl342 p18 hu
    let p20 := fun hu => cl181 p9 hu
    let p21 := fun hu => cl323 p1 hu
    let p22 := fun hu => cl402 hu p20 p21 p0 a0 p6
    let p23 := fun hu => cl383 p2 hu
    let p24 := of_not_ne (fun hu => cl134 p22 hu p23)
    let p25 := fun hu => cl178 hu p24
    let p26 := fun hu => cl176 hu p1
    let p27 := of_not_ne (fun hu => cl10 hu p25 p26)
    let p28 := fun hu => cl171 p27 hu
    let p29 := fun hu => cl248 hu p2
    let p30 := of_not_ne (fun hu => cl38 p28 hu p29)
    let p31 := fun hu => cl244 p30 hu
    let p32 := fun hu => cl320 p1 hu
    cl114 p19 p31 p32
  have cl432 : col 22 = 2 → col 24 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl375 hu
    let p1 := fun hu => cl329 a0 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl333 hu p2
    let p4 := of_not_ne (fun hu => cl98 p3 hu a1)
    let p5 := fun hu => cl214 hu p4
    let p6 := fun hu => cl212 hu a0
    let p7 := of_not_ne (fun hu => cl22 hu p5 p6)
    let p8 := fun hu => cl374 hu
    let p9 := fun hu => cl377 hu p5 a1
    let p10 := of_not_ne (fun hu => cl118 hu p8 p9)
    cl216 p7 p10
  have cl433 : col 26 ≠ 2 → col 33 = 1 → col 21 = 2 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl308 hu a2
    let p1 := of_not_ne (fun hu => cl74 hu a3 p0)
    let p2 := fun hu => cl309 p1 hu
    let p3 := of_not_ne (fun hu => cl106 p2 hu a0)
    let p4 := fun hu => cl340 hu p3
    let p5 := of_not_ne (fun hu => cl419 a2 a1 a3 a0 hu)
    let p6 := fun hu => cl347 hu p5
    let p7 := of_not_ne (fun hu => cl102 hu p4 p6)
    let p8 := fun hu => cl178 hu a1
    let p9 := fun hu => cl176 hu a2
    let p10 := of_not_ne (fun hu => cl10 hu p8 p9)
    let p11 := fun hu => cl171 p10 hu
    let p12 := fun hu => cl248 hu p5
    let p13 := of_not_ne (fun hu => cl38 p11 hu p12)
    let p14 := fun hu => cl244 p13 hu
    let p15 := fun hu => cl320 a2 hu
    let p16 := of_not_ne (fun hu => cl114 hu p14 p15)
    cl342 p7 p16
  have cl434 : col 14 ≠ 2 → col 21 = 2 → col 23 ≠ 0 → col 3 ≠ 0 → col 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl404 a1 a0 hu a3 a4 a2)
    cl430 a0 a1 p0 a3 a4 a2
  have cl435 : col 21 = 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl338 hu a1
    let p1 := fun hu => cl432 hu p0
    let p2 := fun hu => cl384 hu p1 p0
    let p3 := fun hu => cl368 hu
    let p4 := fun hu => cl431 p1 hu p0
    let p5 := of_not_ne (fun hu => cl142 p3 hu p4)
    let p6 := fun hu => cl316 hu p5
    let p7 := fun hu => cl352 hu p5
    let p8 := fun hu => cl356 hu a1
    let p9 := of_not_ne (fun hu => cl110 hu p7 p8)
    let p10 := fun hu => cl294 hu p9
    let p11 := fun hu => cl371 hu
    let p12 := of_not_ne (fun hu => cl62 p10 p11 hu)
    let p13 := fun hu => cl293 p12 hu
    let p14 := of_not_ne (fun hu => cl82 hu p6 p13)
    let p15 := fun hu => cl312 p14 hu
    let p16 := of_not_ne (fun hu => cl434 hu a0 p15 p2 p1)
    let p17 := fun hu => cl185 hu p16
    let p18 := of_not_ne (fun hu => cl14 p2 hu p17)
    let p19 := fun hu => cl181 p18 hu
    let p20 := fun hu => cl323 a0 hu
    let p21 := fun hu => cl402 hu p19 p20 p2 p1 p15
    let p22 := fun hu => cl290 p16 hu
    let p23 := fun hu => cl190 p18 hu
    let p24 := fun hu => cl433 p22 hu a0 p23
    let p25 := fun hu => cl398 hu p2 p1 p15
    cl134 p21 p24 p25
  have cl436 : col 26 = 2 → col 0 ≠ 1 → col 14 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl338 hu a3
    let p1 := fun hu => cl432 hu p0
    let p2 := fun hu => cl384 hu p1 p0
    let p3 := fun hu => cl368 hu
    let p4 := fun hu => cl435 hu a3
    let p5 := fun hu => cl427 p4 p2 p1 hu
    let p6 := of_not_ne (fun hu => cl142 p3 hu p5)
    let p7 := fun hu => cl316 hu p6
    let p8 := fun hu => cl352 hu p6
    let p9 := fun hu => cl356 hu a3
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl294 hu p10
    let p12 := fun hu => cl371 hu
    let p13 := of_not_ne (fun hu => cl62 p11 p12 hu)
    let p14 := fun hu => cl293 p13 hu
    let p15 := of_not_ne (fun hu => cl82 hu p7 p14)
    let p16 := fun hu => cl303 hu p15
    let p17 := fun hu => cl372 hu
    let p18 := of_not_ne (fun hu => cl70 p16 p17 hu)
    let p19 := fun hu => cl188 hu p18
    let p20 := of_not_ne (fun hu => cl14 p2 hu p19)
    let p21 := fun hu => cl184 p20 hu
    let p22 := of_not_ne (fun hu => cl58 hu p21 a2)
    let p23 := fun hu => cl109 hu a0
    let p24 := of_not_ne (fun hu => cl426 p20 p23 hu a2)
    let p25 := fun hu => cl306 p24 hu
    let p26 := of_not_ne (fun hu => cl86 p25 hu p4)
    let p27 := fun hu => cl319 p26 hu
    let p28 := fun hu => cl298 hu p26
    let p29 := fun hu => cl250 hu p26
    let p30 := fun hu => cl223 hu p26
    let p31 := fun hu => cl325 p26 hu
    let p32 := fun hu => cl181 p20 hu
    let p33 := fun hu => cl219 hu p22
    let p34 := of_not_ne (fun hu => cl26 p33 p30 hu)
    let p35 := fun hu => cl200 hu p34
    let p36 := of_not_ne (fun hu => cl18 hu p32 p35)
    let p37 := fun hu => cl312 p15 hu
    let p38 := fun hu => cl398 hu p2 p1 p37
    let p39 := of_not_ne (fun hu => cl424 p36 hu p29 p38)
    let p40 := fun hu => cl156 p39 hu
    let p41 := fun hu => cl271 hu p26
    let p42 := of_not_ne (fun hu => cl50 p40 p41 hu)
    let p43 := fun hu => cl275 p42 hu
    let p44 := of_not_ne (fun hu => cl390 a0 hu p31 p43)
    let p45 := fun hu => cl103 p44 hu
    let p46 := fun hu => cl350 a0 hu
    let p47 := of_not_ne (fun hu => cl126 hu p31 p46)
    let p48 := fun hu => cl360 p47 hu
    let p49 := of_not_ne (fun hu => cl130 p48 hu p43)
    let p50 := fun hu => cl247 hu p49
    cl408 p22 p27 p28 p29 p30 p45 p50 p32 a1
  have cl437 : col 21 = 1 → col 28 ≠ 1 → col 9 ≠ 1 → col 25 ≠ 1 → col 0 ≠ 1 → col 14 = 0 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl298 hu a0
    let p1 := fun hu => cl250 hu a0
    let p2 := fun hu => cl223 hu a0
    cl408 a5 a1 p0 p1 p2 a3 a2 a6 a4
  have cl438 : col 28 ≠ 1 → col 9 ≠ 1 → col 32 ≠ 2 → col 25 ≠ 1 → col 2 ≠ 1 → col 0 ≠ 1 → col 14 = 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl183 hu a6
    let p1 := fun hu => cl368 hu
    let p2 := fun hu => cl338 hu a7
    let p3 := fun hu => cl432 hu p2
    let p4 := fun hu => cl421 a2 p0 p3 hu
    let p5 := of_not_ne (fun hu => cl142 p1 hu p4)
    let p6 := fun hu => cl316 hu p5
    let p7 := fun hu => cl352 hu p5
    let p8 := fun hu => cl356 hu a7
    let p9 := of_not_ne (fun hu => cl110 hu p7 p8)
    let p10 := fun hu => cl294 hu p9
    let p11 := fun hu => cl371 hu
    let p12 := of_not_ne (fun hu => cl62 p10 p11 hu)
    let p13 := fun hu => cl293 p12 hu
    let p14 := of_not_ne (fun hu => cl82 hu p6 p13)
    let p15 := fun hu => cl303 hu p14
    let p16 := fun hu => cl372 hu
    let p17 := of_not_ne (fun hu => cl70 p15 p16 hu)
    let p18 := fun hu => cl188 hu p17
    let p19 := of_not_ne (fun hu => cl14 p0 hu p18)
    let p20 := fun hu => cl181 p19 hu
    let p21 := fun hu => cl437 hu a0 a1 a3 a5 a6 p20
    let p22 := fun hu => cl435 hu a7
    let p23 := of_not_ne (fun hu => cl86 hu p21 p22)
    let p24 := fun hu => cl174 hu p23
    let p25 := of_not_ne (fun hu => cl10 p24 a4 hu)
    let p26 := fun hu => cl173 p25 hu
    let p27 := of_not_ne (fun hu => cl38 hu a1 p26)
    let p28 := of_not_ne (fun hu => cl407 p23 hu a1 a4 a5)
    let p29 := fun hu => cl274 p28 hu
    let p30 := of_not_ne (fun hu => cl130 hu p29 a2)
    cl246 p27 p30
  have cl439 : col 9 ≠ 1 → col 32 ≠ 2 → col 25 ≠ 1 → col 2 ≠ 1 → col 0 ≠ 1 → col 14 = 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl438 hu a0 a1 a2 a3 a4 a5 a6)
    let p1 := fun hu => cl319 hu p0
    let p2 := fun hu => cl435 hu a6
    let p3 := of_not_ne (fun hu => cl86 hu p1 p2)
    let p4 := fun hu => cl174 hu p3
    let p5 := of_not_ne (fun hu => cl10 p4 a3 hu)
    let p6 := fun hu => cl173 p5 hu
    let p7 := of_not_ne (fun hu => cl38 hu a0 p6)
    let p8 := of_not_ne (fun hu => cl407 p3 hu a0 a3 a4)
    let p9 := fun hu => cl274 p8 hu
    let p10 := of_not_ne (fun hu => cl130 hu p9 a1)
    cl246 p7 p10
  have cl440 : col 32 ≠ 2 → col 33 = 1 → col 14 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl338 hu a3
    let p1 := fun hu => cl432 hu p0
    let p2 := fun hu => cl384 hu p1 p0
    let p3 := fun hu => cl368 hu
    let p4 := fun hu => cl435 hu a3
    let p5 := fun hu => cl409 a1 p4 a2 a0 p2 hu
    let p6 := of_not_ne (fun hu => cl142 p3 hu p5)
    let p7 := fun hu => cl316 hu p6
    let p8 := fun hu => cl352 hu p6
    let p9 := fun hu => cl356 hu a3
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl294 hu p10
    let p12 := fun hu => cl371 hu
    let p13 := of_not_ne (fun hu => cl62 p11 p12 hu)
    let p14 := fun hu => cl293 p13 hu
    let p15 := of_not_ne (fun hu => cl82 hu p7 p14)
    let p16 := fun hu => cl303 hu p15
    let p17 := fun hu => cl372 hu
    let p18 := of_not_ne (fun hu => cl70 p16 p17 hu)
    let p19 := fun hu => cl188 hu p18
    let p20 := of_not_ne (fun hu => cl14 p2 hu p19)
    let p21 := fun hu => cl184 p20 hu
    let p22 := of_not_ne (fun hu => cl58 hu p21 a2)
    let p23 := fun hu => cl288 p22 hu
    let p24 := fun hu => cl160 hu a1
    let p25 := fun hu => cl436 hu p24 a2 a3
    let p26 := of_not_ne (fun hu => cl106 p23 hu p25)
    let p27 := fun hu => cl340 hu p26
    let p28 := fun hu => cl178 hu a1
    let p29 := of_not_ne (fun hu => cl439 hu a0 p27 p28 p24 p22 a3)
    let p30 := fun hu => cl247 p29 hu
    let p31 := of_not_ne (fun hu => cl130 hu p30 a0)
    let p32 := fun hu => cl405 hu p31 p24 a2 a0 p2
    let p33 := of_not_ne (fun hu => cl86 hu p32 p4)
    let p34 := fun hu => cl318 p33 hu
    let p35 := fun hu => cl244 p29 hu
    let p36 := fun hu => cl345 hu p31
    let p37 := of_not_ne (fun hu => cl102 p36 p27 hu)
    let p38 := fun hu => cl344 p37 hu
    cl114 p34 p35 p38
  have cl441 : col 33 = 1 → col 14 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl338 hu a2
    let p1 := fun hu => cl432 hu p0
    let p2 := fun hu => cl384 hu p1 p0
    let p3 := fun hu => cl368 hu
    let p4 := fun hu => cl435 hu a2
    let p5 := fun hu => cl427 p4 p2 p1 hu
    let p6 := of_not_ne (fun hu => cl142 p3 hu p5)
    let p7 := fun hu => cl316 hu p6
    let p8 := fun hu => cl352 hu p6
    let p9 := fun hu => cl356 hu a2
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl294 hu p10
    let p12 := fun hu => cl371 hu
    let p13 := of_not_ne (fun hu => cl62 p11 p12 hu)
    let p14 := fun hu => cl293 p13 hu
    let p15 := of_not_ne (fun hu => cl82 hu p7 p14)
    let p16 := fun hu => cl303 hu p15
    let p17 := fun hu => cl372 hu
    let p18 := of_not_ne (fun hu => cl70 p16 p17 hu)
    let p19 := fun hu => cl188 hu p18
    let p20 := of_not_ne (fun hu => cl14 p2 hu p19)
    let p21 := fun hu => cl184 p20 hu
    let p22 := of_not_ne (fun hu => cl58 hu p21 a1)
    let p23 := fun hu => cl288 p22 hu
    let p24 := fun hu => cl160 hu a0
    let p25 := fun hu => cl436 hu p24 a1 a2
    let p26 := of_not_ne (fun hu => cl106 p23 hu p25)
    let p27 := fun hu => cl349 p26 hu
    let p28 := of_not_ne (fun hu => cl440 hu a0 a1 a2)
    let p29 := fun hu => cl362 hu p28
    let p30 := of_not_ne (fun hu => cl126 hu p27 p29)
    let p31 := fun hu => cl324 hu p30
    let p32 := of_not_ne (fun hu => cl86 p31 hu p4)
    let p33 := fun hu => cl271 hu p32
    let p34 := fun hu => cl275 hu p28
    let p35 := of_not_ne (fun hu => cl50 hu p33 p34)
    let p36 := fun hu => cl156 hu p35
    let p37 := fun hu => cl250 hu p32
    let p38 := fun hu => cl137 a0 hu
    let p39 := fun hu => cl424 hu p36 p37 p38
    let p40 := fun hu => cl205 hu a0
    let p41 := fun hu => cl219 hu p22
    let p42 := fun hu => cl223 hu p32
    let p43 := of_not_ne (fun hu => cl26 p41 p42 hu)
    let p44 := fun hu => cl200 hu p43
    cl18 p39 p40 p44
  have cl442 : col 14 ≠ 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl338 hu a1
    let p1 := fun hu => cl432 hu p0
    let p2 := fun hu => cl384 hu p1 p0
    let p3 := fun hu => cl368 hu
    let p4 := fun hu => cl435 hu a1
    let p5 := fun hu => cl427 p4 p2 p1 hu
    let p6 := of_not_ne (fun hu => cl142 p3 hu p5)
    let p7 := fun hu => cl316 hu p6
    let p8 := fun hu => cl352 hu p6
    let p9 := fun hu => cl356 hu a1
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl294 hu p10
    let p12 := fun hu => cl371 hu
    let p13 := of_not_ne (fun hu => cl62 p11 p12 hu)
    let p14 := fun hu => cl293 p13 hu
    let p15 := of_not_ne (fun hu => cl82 hu p7 p14)
    let p16 := fun hu => cl303 hu p15
    let p17 := fun hu => cl372 hu
    let p18 := of_not_ne (fun hu => cl70 p16 p17 hu)
    let p19 := fun hu => cl188 hu p18
    let p20 := of_not_ne (fun hu => cl14 p2 hu p19)
    let p21 := fun hu => cl184 p20 hu
    let p22 := of_not_ne (fun hu => cl58 hu p21 a0)
    let p23 := fun hu => cl219 hu p22
    let p24 := fun hu => cl441 hu a0 a1
    let p25 := fun hu => cl312 p15 hu
    let p26 := fun hu => cl398 hu p2 p1 p25
    let p27 := of_not_ne (fun hu => cl134 hu p24 p26)
    let p28 := fun hu => cl204 hu p27
    let p29 := fun hu => cl181 p20 hu
    let p30 := of_not_ne (fun hu => cl18 p28 p29 hu)
    let p31 := fun hu => cl200 p30 hu
    let p32 := of_not_ne (fun hu => cl26 p23 hu p31)
    let p33 := fun hu => cl223 p32 hu
    let p34 := of_not_ne (fun hu => cl86 hu p33 p4)
    let p35 := fun hu => cl306 hu p34
    let p36 := of_not_ne (fun hu => cl426 p20 hu p35 a0)
    let p37 := fun hu => cl340 hu p36
    let p38 := fun hu => cl159 hu p27
    let p39 := fun hu => cl249 hu p34
    let p40 := fun hu => cl203 p30 hu
    let p41 := of_not_ne (fun hu => cl42 p39 hu p40)
    let p42 := fun hu => cl154 hu p41
    let p43 := of_not_ne (fun hu => cl2 p38 p42 hu)
    let p44 := fun hu => cl158 p43 hu
    let p45 := fun hu => cl324 p34 hu
    let p46 := fun hu => cl349 p36 hu
    let p47 := of_not_ne (fun hu => cl126 p45 p46 hu)
    let p48 := fun hu => cl362 p47 hu
    let p49 := of_not_ne (fun hu => cl415 p34 p44 p38 hu p48)
    let p50 := fun hu => cl302 p49 hu
    let p51 := of_not_ne (fun hu => cl102 hu p37 p50)
    let p52 := fun hu => cl270 hu p34
    let p53 := of_not_ne (fun hu => cl50 p52 hu p44)
    let p54 := fun hu => cl274 p53 hu
    let p55 := of_not_ne (fun hu => cl130 hu p54 p48)
    cl345 p51 p55
  have cl443 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl338 hu a0
    let p1 := fun hu => cl432 hu p0
    let p2 := fun hu => cl384 hu p1 p0
    let p3 := of_not_ne (fun hu => cl442 hu a0)
    let p4 := fun hu => cl185 hu p3
    let p5 := of_not_ne (fun hu => cl14 p2 hu p4)
    let p6 := fun hu => cl181 p5 hu
    let p7 := fun hu => cl287 p3 hu
    let p8 := fun hu => cl435 hu a0
    let p9 := fun hu => cl423 p3 p8 hu
    let p10 := fun hu => cl368 hu
    let p11 := fun hu => cl427 p8 p2 p1 hu
    let p12 := of_not_ne (fun hu => cl142 p10 hu p11)
    let p13 := fun hu => cl316 hu p12
    let p14 := fun hu => cl352 hu p12
    let p15 := fun hu => cl356 hu a0
    let p16 := of_not_ne (fun hu => cl110 hu p14 p15)
    let p17 := fun hu => cl294 hu p16
    let p18 := fun hu => cl371 hu
    let p19 := of_not_ne (fun hu => cl62 p17 p18 hu)
    let p20 := fun hu => cl293 p19 hu
    let p21 := of_not_ne (fun hu => cl82 hu p13 p20)
    let p22 := fun hu => cl312 p21 hu
    let p23 := fun hu => cl417 hu p6 p7 p9 p2 p1 p22
    let p24 := fun hu => cl398 hu p2 p1 p22
    let p25 := of_not_ne (fun hu => cl134 p23 hu p24)
    let p26 := fun hu => cl190 p5 hu
    let p27 := fun hu => cl290 p3 hu
    let p28 := of_not_ne (fun hu => cl418 hu p25 p26 p27 p7 p9)
    let p29 := fun hu => cl150 p28 hu
    let p30 := fun hu => cl153 p28 hu
    let p31 := fun hu => cl221 hu p3
    let p32 := fun hu => cl420 hu p30 p6 p31
    let p33 := of_not_ne (fun hu => cl86 hu p32 p8)
    let p34 := fun hu => cl174 hu p33
    let p35 := fun hu => cl178 hu p25
    let p36 := of_not_ne (fun hu => cl10 p34 p35 hu)
    let p37 := fun hu => cl173 p36 hu
    let p38 := of_not_ne (fun hu => cl38 p29 hu p37)
    let p39 := fun hu => cl247 p38 hu
    let p40 := of_not_ne (fun hu => cl130 hu p39 p9)
    let p41 := fun hu => cl345 hu p40
    let p42 := fun hu => cl297 hu p33
    let p43 := of_not_ne (fun hu => cl66 p42 hu p7)
    let p44 := fun hu => cl301 p43 hu
    let p45 := fun hu => cl318 p33 hu
    let p46 := fun hu => cl244 p38 hu
    let p47 := of_not_ne (fun hu => cl114 p45 p46 hu)
    let p48 := fun hu => cl344 hu p47
    cl102 p41 p44 p48
  have cl444 : col 36 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl376 hu
    let p1 := fun hu => cl443 hu
    cl146 a0 p0 p1
  have cl445 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl336 a0 hu
    cl444 p0
  have cl446 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl354 a0 hu
    cl444 p0
  have cl447 : col 9 = 1 → col 25 ≠ 1 → col 28 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl247 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu p0 a3)
    let p2 := fun hu => cl345 hu p1
    let p3 := fun hu => cl244 a0 hu
    let p4 := of_not_ne (fun hu => cl114 a2 p3 hu)
    let p5 := fun hu => cl344 hu p4
    cl102 p2 a1 p5
  have cl448 : col 21 = 0 → col 33 = 1 → col 32 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl297 hu a0
    let p1 := of_not_ne (fun hu => cl66 p0 hu a3)
    let p2 := fun hu => cl301 p1 hu
    let p3 := fun hu => cl318 a0 hu
    let p4 := fun hu => cl447 hu p2 p3 a2
    let p5 := fun hu => cl174 hu a0
    let p6 := fun hu => cl178 hu a1
    let p7 := of_not_ne (fun hu => cl10 p5 p6 hu)
    let p8 := fun hu => cl173 p7 hu
    let p9 := of_not_ne (fun hu => cl38 hu p4 p8)
    let p10 := fun hu => cl150 hu p9
    let p11 := fun hu => cl160 hu a1
    let p12 := fun hu => cl88 a0 hu
    let p13 := fun hu => cl416 hu p12 p10 a3 a2
    cl2 p10 p11 p13
  have cl449 : col 33 = 1 → col 14 = 2 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl423 a1 a2 hu
    let p1 := fun hu => cl287 a1 hu
    let p2 := fun hu => cl448 hu a0 p0 p1
    let p3 := of_not_ne (fun hu => cl86 p2 hu a2)
    let p4 := fun hu => cl307 hu p3
    let p5 := fun hu => cl290 a1 hu
    let p6 := of_not_ne (fun hu => cl418 hu a0 p4 p5 p1 p0)
    let p7 := fun hu => cl205 hu a0
    let p8 := fun hu => cl221 hu a1
    let p9 := of_not_ne (fun hu => cl420 p3 hu p7 p8)
    cl153 p6 p9
  have cl450 : col 27 = 2 → col 20 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl371 hu
    let p1 := fun hu => cl296 hu a0
    let p2 := of_not_ne (fun hu => cl62 hu p0 p1)
    let p3 := fun hu => cl291 p2 hu
    let p4 := fun hu => cl368 hu
    let p5 := fun hu => cl353 a0 hu
    let p6 := of_not_ne (fun hu => cl142 p4 hu p5)
    let p7 := fun hu => cl316 hu p6
    cl82 p3 p7 a1
  have cl451 : col 35 = 2 → col 24 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl431 hu a0 a1)
    cl432 p0 a1
  have cl452 : col 27 = 1 → False := fun a0 =>
    let p0 := fun hu => cl368 hu
    let p1 := fun hu => cl352 a0 hu
    let p2 := of_not_ne (fun hu => cl142 p0 p1 hu)
    let p3 := fun hu => cl367 hu
    let p4 := fun hu => cl280 hu a0
    let p5 := of_not_ne (fun hu => cl54 p3 p4 hu)
    let p6 := fun hu => cl278 p5 hu
    cl451 p2 p6
  have cl453 : col 27 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl446 hu
    let p1 := fun hu => cl452 hu
    cl110 p0 p1 a0
  have cl454 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl281 a0 hu
    cl453 p0
  have cl458 : col 13 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl367 hu
    let p1 := fun hu => cl454 hu
    cl54 p0 a0 p1
  have cl463 : col 17 = 2 → False := fun a0 =>
    let p0 := fun hu => cl305 a0 hu
    let p1 := fun hu => cl450 hu p0
    cl453 p1
  have cl464 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := fun hu => cl450 hu p0
    cl453 p1
  have cl465 : col 24 = 1 → False := fun a0 =>
    let p0 := fun hu => cl277 hu a0
    cl458 p0
  have cl466 : col 17 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl372 hu
    let p1 := fun hu => cl463 hu
    cl70 a0 p0 p1
  have cl467 : col 24 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl465 hu
    cl98 p0 p1 a0
  have cl468 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl186 a0 hu
    cl466 p0
  have cl469 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl215 a0 hu
    cl467 p0
  have cl470 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl335 hu a0
    cl467 p0
  have cl471 : col 34 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl375 hu
    let p1 := fun hu => cl470 hu
    cl138 a0 p0 p1
  have cl472 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl327 a0 hu
    cl471 p0
  have cl473 : col 21 = 1 → col 14 = 2 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl298 hu a0
    let p1 := fun hu => cl287 a1 hu
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl300 p2 hu
    let p4 := fun hu => cl468 hu
    let p5 := fun hu => cl185 hu a1
    let p6 := of_not_ne (fun hu => cl14 p4 hu p5)
    let p7 := fun hu => cl181 p6 hu
    let p8 := fun hu => cl221 hu a1
    let p9 := of_not_ne (fun hu => cl420 a0 hu p7 p8)
    let p10 := fun hu => cl153 hu p9
    let p11 := fun hu => cl423 a1 a2 hu
    let p12 := fun hu => cl416 hu a2 p10 p1 p11
    let p13 := of_not_ne (fun hu => cl2 p10 hu p12)
    let p14 := fun hu => cl151 p13 hu
    let p15 := fun hu => cl449 hu a1 a2
    let p16 := fun hu => cl223 hu a0
    let p17 := of_not_ne (fun hu => cl26 hu p16 p8)
    let p18 := fun hu => cl198 hu p17
    let p19 := of_not_ne (fun hu => cl18 p18 p7 hu)
    let p20 := fun hu => cl206 p19 hu
    let p21 := of_not_ne (fun hu => cl134 hu p15 p20)
    let p22 := fun hu => cl177 hu p21
    let p23 := fun hu => cl175 hu a0
    let p24 := of_not_ne (fun hu => cl10 p22 p23 hu)
    let p25 := fun hu => cl173 p24 hu
    let p26 := of_not_ne (fun hu => cl38 hu p14 p25)
    let p27 := fun hu => cl246 p26 hu
    let p28 := of_not_ne (fun hu => cl130 p27 hu p11)
    let p29 := fun hu => cl346 hu p28
    let p30 := fun hu => cl243 p26 hu
    let p31 := fun hu => cl319 a0 hu
    let p32 := of_not_ne (fun hu => cl114 p30 p31 hu)
    let p33 := fun hu => cl344 hu p32
    cl102 p3 p29 p33
  have cl474 : col 14 = 2 → col 21 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl473 hu a0 a1
    let p1 := of_not_ne (fun hu => cl86 hu p0 a1)
    let p2 := fun hu => cl249 hu p1
    let p3 := fun hu => cl449 hu a0 a1
    let p4 := fun hu => cl321 p1 hu
    let p5 := fun hu => cl369 hu
    let p6 := fun hu => cl472 hu
    let p7 := fun hu => cl468 hu
    let p8 := fun hu => cl185 hu a0
    let p9 := of_not_ne (fun hu => cl14 p7 hu p8)
    let p10 := fun hu => cl196 p9 hu
    let p11 := of_not_ne (fun hu => cl90 p6 p10 hu)
    let p12 := fun hu => cl230 hu p11
    let p13 := of_not_ne (fun hu => cl30 hu p5 p12)
    let p14 := fun hu => cl231 p13 hu
    let p15 := fun hu => cl464 hu
    let p16 := of_not_ne (fun hu => cl94 p14 hu p15)
    let p17 := fun hu => cl331 p16 hu
    let p18 := of_not_ne (fun hu => cl122 p4 p17 hu)
    let p19 := fun hu => cl359 p18 hu
    let p20 := of_not_ne (fun hu => cl134 hu p3 p19)
    let p21 := fun hu => cl159 hu p20
    let p22 := fun hu => cl287 a0 hu
    let p23 := fun hu => cl423 a0 a1 hu
    let p24 := fun hu => cl416 hu a1 p21 p22 p23
    let p25 := of_not_ne (fun hu => cl2 p21 hu p24)
    let p26 := fun hu => cl154 p25 hu
    let p27 := fun hu => cl204 hu p20
    let p28 := fun hu => cl181 p9 hu
    let p29 := of_not_ne (fun hu => cl18 p27 p28 hu)
    let p30 := fun hu => cl203 p29 hu
    cl42 p2 p26 p30
  have cl475 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl211 hu a0
    let p1 := fun hu => cl469 hu
    let p2 := of_not_ne (fun hu => cl22 hu p0 p1)
    let p3 := fun hu => cl207 p2 hu
    let p4 := fun hu => cl373 hu
    let p5 := fun hu => cl468 hu
    let p6 := fun hu => cl196 hu a0
    let p7 := of_not_ne (fun hu => cl14 p5 p6 hu)
    let p8 := fun hu => cl194 p7 hu
    cl78 p3 p4 p8
  have cl476 : col 22 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl472 hu
    let p1 := fun hu => cl475 hu
    cl90 p0 p1 a0
  have cl477 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl197 a0 hu
    cl476 p0
  have cl478 : col 7 = 2 → False := fun a0 =>
    let p0 := fun hu => cl230 a0 hu
    cl476 p0
  have cl479 : col 3 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl468 hu
    let p1 := fun hu => cl477 hu
    cl14 p0 a0 p1
  have cl480 : col 7 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl369 hu
    let p1 := fun hu => cl478 hu
    cl30 a0 p0 p1
  have cl481 : col 4 = 1 → False := fun a0 =>
    let p0 := fun hu => cl181 hu a0
    cl479 p0
  have cl482 : col 14 = 1 → False := fun a0 =>
    let p0 := fun hu => cl184 hu a0
    cl479 p0
  have cl483 : col 18 = 1 → False := fun a0 =>
    let p0 := fun hu => cl190 hu a0
    cl479 p0
  have cl484 : col 23 = 0 → False := fun a0 =>
    let p0 := fun hu => cl231 hu a0
    cl480 p0
  have cl485 : col 23 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl484 hu
    let p1 := fun hu => cl464 hu
    cl94 p0 a0 p1
  have cl486 : col 30 = 1 → False := fun a0 =>
    let p0 := fun hu => cl331 hu a0
    cl485 p0
  have cl487 : col 33 = 0 → col 9 ≠ 1 → col 32 ≠ 2 → col 12 ≠ 0 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl159 hu a0
    let p1 := fun hu => cl204 hu a0
    let p2 := fun hu => cl481 hu
    let p3 := of_not_ne (fun hu => cl18 p1 p2 hu)
    let p4 := fun hu => cl203 p3 hu
    let p5 := of_not_ne (fun hu => cl42 a4 hu p4)
    let p6 := fun hu => cl154 hu p5
    let p7 := of_not_ne (fun hu => cl2 p0 p6 hu)
    let p8 := fun hu => cl158 p7 hu
    let p9 := of_not_ne (fun hu => cl50 a3 hu p8)
    let p10 := fun hu => cl399 hu a1 p0 p8
    let p11 := of_not_ne (fun hu => cl130 p10 hu a2)
    cl274 p9 p11
  have cl488 : col 21 = 0 → col 14 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl479 hu)
    let p1 := fun hu => cl306 hu a0
    let p2 := of_not_ne (fun hu => cl426 p0 hu p1 a1)
    let p3 := fun hu => cl340 hu p2
    let p4 := fun hu => cl318 a0 hu
    let p5 := fun hu => cl324 a0 hu
    let p6 := fun hu => cl349 p2 hu
    let p7 := of_not_ne (fun hu => cl126 p5 p6 hu)
    let p8 := fun hu => cl362 p7 hu
    let p9 := fun hu => cl447 hu p3 p4 p8
    let p10 := fun hu => cl174 hu a0
    let p11 := fun hu => cl270 hu a0
    let p12 := fun hu => cl249 hu a0
    let p13 := fun hu => cl487 hu p9 p8 p11 p12
    let p14 := fun hu => cl321 a0 hu
    let p15 := fun hu => cl486 hu
    let p16 := of_not_ne (fun hu => cl122 p14 p15 hu)
    let p17 := fun hu => cl359 p16 hu
    let p18 := of_not_ne (fun hu => cl134 p13 hu p17)
    let p19 := fun hu => cl178 hu p18
    let p20 := of_not_ne (fun hu => cl10 p10 p19 hu)
    let p21 := fun hu => cl173 p20 hu
    let p22 := of_not_ne (fun hu => cl38 hu p9 p21)
    let p23 := fun hu => cl160 hu p18
    let p24 := of_not_ne (fun hu => cl407 a0 hu p9 p19 p23)
    let p25 := fun hu => cl274 p24 hu
    let p26 := of_not_ne (fun hu => cl130 hu p25 p8)
    cl246 p22 p26
  have cl489 : col 0 ≠ 1 → col 32 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl482 hu
    let p1 := fun hu => cl474 hu a2
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl488 hu p1
    let p4 := of_not_ne (fun hu => cl86 p3 hu a2)
    let p5 := fun hu => cl319 p4 hu
    let p6 := fun hu => cl298 hu p4
    let p7 := fun hu => cl250 hu p4
    let p8 := fun hu => cl223 hu p4
    let p9 := fun hu => cl468 hu
    let p10 := fun hu => cl405 p4 hu a0 p1 a1 p9
    let p11 := of_not_ne (fun hu => cl130 p10 hu a1)
    let p12 := fun hu => cl346 hu p11
    let p13 := fun hu => cl247 hu p11
    let p14 := fun hu => cl481 hu
    cl408 p2 p5 p6 p7 p8 p12 p13 p14 a0
  have cl490 : col 32 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl474 hu a1
    let p1 := fun hu => cl488 hu p0
    let p2 := of_not_ne (fun hu => cl86 p1 hu a1)
    let p3 := fun hu => cl319 p2 hu
    let p4 := fun hu => cl175 hu p2
    let p5 := fun hu => cl481 hu
    let p6 := fun hu => cl482 hu
    let p7 := of_not_ne (fun hu => cl58 hu p6 p0)
    let p8 := fun hu => cl219 hu p7
    let p9 := fun hu => cl223 hu p2
    let p10 := of_not_ne (fun hu => cl26 p8 p9 hu)
    let p11 := fun hu => cl200 hu p10
    let p12 := of_not_ne (fun hu => cl18 hu p5 p11)
    let p13 := of_not_ne (fun hu => cl489 hu a0 a1)
    let p14 := fun hu => cl3 hu p13
    let p15 := fun hu => cl154 p13 hu
    let p16 := of_not_ne (fun hu => cl424 p12 p14 p15 hu)
    let p17 := fun hu => cl179 hu p16
    let p18 := of_not_ne (fun hu => cl10 hu p4 p17)
    let p19 := fun hu => cl171 p18 hu
    let p20 := fun hu => cl151 p13 hu
    let p21 := of_not_ne (fun hu => cl38 p19 p20 hu)
    let p22 := fun hu => cl245 p21 hu
    let p23 := of_not_ne (fun hu => cl114 hu p3 p22)
    let p24 := fun hu => cl342 hu p23
    let p25 := fun hu => cl285 p7 hu
    let p26 := fun hu => cl298 hu p2
    let p27 := of_not_ne (fun hu => cl66 p25 p26 hu)
    let p28 := fun hu => cl302 p27 hu
    let p29 := of_not_ne (fun hu => cl102 p24 hu p28)
    let p30 := fun hu => cl288 p7 hu
    let p31 := fun hu => cl325 p2 hu
    let p32 := fun hu => cl390 hu p24 p31 a0
    let p33 := of_not_ne (fun hu => cl106 p30 hu p32)
    cl340 p29 p33
  have cl491 : col 21 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl474 hu a0
    let p1 := fun hu => cl488 hu p0
    let p2 := of_not_ne (fun hu => cl86 p1 hu a0)
    let p3 := fun hu => cl271 hu p2
    let p4 := of_not_ne (fun hu => cl490 hu a0)
    let p5 := fun hu => cl275 hu p4
    let p6 := of_not_ne (fun hu => cl50 hu p3 p5)
    let p7 := fun hu => cl156 hu p6
    let p8 := fun hu => cl250 hu p2
    let p9 := fun hu => cl383 p4 hu
    let p10 := fun hu => cl424 hu p7 p8 p9
    let p11 := fun hu => cl481 hu
    let p12 := fun hu => cl482 hu
    let p13 := of_not_ne (fun hu => cl58 hu p12 p0)
    let p14 := fun hu => cl219 hu p13
    let p15 := fun hu => cl223 hu p2
    let p16 := of_not_ne (fun hu => cl26 p14 p15 hu)
    let p17 := fun hu => cl200 hu p16
    cl18 p10 p11 p17
  have cl494 : col 2 = 2 → False := fun a0 =>
    let p0 := fun hu => cl176 a0 hu
    cl491 p0
  have cl495 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl224 a0 hu
    cl491 p0
  have cl496 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl251 a0 hu
    cl491 p0
  have cl497 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl275 a0 hu
    let p1 := fun hu => cl272 a0 hu
    cl490 p0 p1
  have cl498 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl299 a0 hu
    cl491 p0
  have cl499 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl308 a0 hu
    cl491 p0
  have cl500 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl320 hu a0
    cl491 p0
  have cl501 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl323 hu a0
    cl491 p0
  have cl502 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl362 a0 hu
    let p1 := fun hu => cl326 hu a0
    cl490 p0 p1
  have cl504 : col 30 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl486 hu
    let p1 := fun hu => cl501 hu
    cl122 a0 p0 p1
  have cl506 : col 33 = 0 → False := fun a0 =>
    let p0 := fun hu => cl357 hu a0
    cl504 p0
  have cl507 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl506 hu
    let p1 := fun hu => cl383 a0 hu
    let p2 := of_not_ne (fun hu => cl134 p0 hu p1)
    let p3 := fun hu => cl178 hu p2
    let p4 := fun hu => cl494 hu
    let p5 := of_not_ne (fun hu => cl10 hu p3 p4)
    let p6 := fun hu => cl171 p5 hu
    let p7 := fun hu => cl248 hu a0
    let p8 := of_not_ne (fun hu => cl38 p6 hu p7)
    let p9 := fun hu => cl244 p8 hu
    let p10 := fun hu => cl500 hu
    let p11 := of_not_ne (fun hu => cl114 hu p9 p10)
    let p12 := fun hu => cl342 hu p11
    let p13 := fun hu => cl482 hu
    let p14 := of_not_ne (fun hu => cl491 hu)
    let p15 := fun hu => cl483 hu
    let p16 := of_not_ne (fun hu => cl433 hu p2 p14 p15)
    let p17 := fun hu => cl290 hu p16
    let p18 := of_not_ne (fun hu => cl58 hu p13 p17)
    let p19 := fun hu => cl285 p18 hu
    let p20 := fun hu => cl498 hu
    let p21 := of_not_ne (fun hu => cl66 p19 hu p20)
    let p22 := fun hu => cl301 p21 hu
    let p23 := fun hu => cl347 hu a0
    cl102 p12 p22 p23
  have cl510 : col 26 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl502 hu
    let p1 := fun hu => cl499 hu
    let p2 := fun hu => cl497 hu
    let p3 := fun hu => cl496 hu
    let p4 := fun hu => cl495 hu
    let p5 := fun hu => cl507 hu
    let p6 := fun hu => cl506 hu
    let p7 := of_not_ne (fun hu => cl491 hu)
    let p8 := fun hu => cl483 hu
    let p9 := fun hu => cl433 a0 hu p7 p8
    let p10 := of_not_ne (fun hu => cl134 p6 p9 hu)
    let p11 := fun hu => cl206 hu p10
    let p12 := fun hu => cl161 hu p10
    let p13 := fun hu => cl468 hu
    cl397 a0 p0 p1 p2 p3 p4 p5 p11 p12 p13
  have cl512 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl290 a0 hu
    cl510 p0
  have cl513 : col 25 = 2 → False := fun a0 =>
    let p0 := fun hu => cl341 a0 hu
    cl510 p0
  have cl514 : col 14 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl482 hu
    let p1 := fun hu => cl512 hu
    cl58 a0 p0 p1
  have cl516 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl285 hu a0
    cl514 p0
  have cl518 : col 16 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl516 hu
    let p1 := fun hu => cl498 hu
    cl66 p0 a0 p1
  have cl519 : col 32 = 1 → col 0 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl274 hu a0
    let p1 := fun hu => cl497 hu
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl156 hu p2
    let p4 := of_not_ne (fun hu => cl2 p3 a1 hu)
    let p5 := fun hu => cl506 hu
    let p6 := fun hu => cl247 hu a0
    let p7 := fun hu => cl494 hu
    let p8 := fun hu => cl401 hu p3 p6 p7
    let p9 := of_not_ne (fun hu => cl134 p5 p8 hu)
    cl161 p4 p9
  have cl520 : col 25 = 1 → False := fun a0 =>
    let p0 := fun hu => cl301 hu a0
    cl518 p0
  have cl523 : col 25 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl520 hu
    let p1 := fun hu => cl513 hu
    cl102 a0 p0 p1
  have cl524 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl345 hu a0
    cl523 p0
  have cl526 : col 32 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl524 hu
    let p1 := fun hu => cl507 hu
    cl130 p0 a0 p1
  have cl529 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl160 hu a0
    let p1 := fun hu => cl519 hu p0
    cl526 p1
  have cl533 : col 33 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl506 hu
    let p1 := fun hu => cl529 hu
    cl134 p0 p1 a0
  have cl536 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl154 hu a0
    let p1 := fun hu => cl519 hu p0
    cl526 p1
  have cl537 : col 4 = 2 → False := fun a0 =>
    let p0 := fun hu => cl206 a0 hu
    cl533 p0
  have cl538 : False := 
    let p0 := fun hu => cl481 hu
    let p1 := fun hu => cl537 hu
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl536 hu
    let p4 := fun hu => cl496 hu
    let p5 := of_not_ne (fun hu => cl42 hu p3 p4)
    cl201 p2 p5
  exact cl538
