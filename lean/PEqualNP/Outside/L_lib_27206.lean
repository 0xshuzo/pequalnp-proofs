import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27206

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

end PEqualNP.Outside.L_lib_27206

open PEqualNP.Outside.L_lib_27206 in
theorem PEqualNP.Outside.L_lib_27206 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 8), (0, 10), (0, 12), (0, 14), (1, 3), (1, 12), (1, 14), (1, 16), (2, 9), (2, 16), (2, 18), (3, 15), (3, 18), (4, 6), (4, 7), (4, 8), (4, 18), (4, 19), (5, 6), (5, 17), (5, 20), (6, 19), (7, 17), (7, 19), (7, 20), (8, 9), (8, 11), (9, 10), (9, 15), (10, 18), (11, 15), (11, 18), (12, 18), (13, 14), (13, 16), (13, 18), (14, 17), (15, 16), (19, 20)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 4) (col0 19) (col0 n)
  have h : ∀ e ∈ [(0, 8), (0, 10), (0, 12), (0, 14), (1, 3), (1, 12), (1, 14), (1, 16), (2, 9), (2, 16), (2, 18), (3, 15), (3, 18), (4, 6), (4, 7), (4, 8), (4, 18), (4, 19), (5, 6), (5, 17), (5, 20), (6, 19), (7, 17), (7, 19), (7, 20), (8, 9), (8, 11), (9, 10), (9, 15), (10, 18), (11, 15), (11, 18), (12, 18), (13, 14), (13, 16), (13, 18), (14, 17), (15, 16), (19, 20)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 19) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 4 = 0 := perm_left (col0 4) (col0 19)
  have cv0 : col 19 = 1 := perm_right (col0 4) (col0 19) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e38 := (peel h).1
  have cl0 : col 4 ≠ 0 → False := fun h => h cu0
  have cl1 : col 19 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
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
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl87 : col 0 = 1 → col 8 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl88 : col 0 = 2 → col 8 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl89 : col 0 = 0 → col 10 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl90 : col 0 = 1 → col 10 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl91 : col 0 = 2 → col 10 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl92 : col 0 = 0 → col 12 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl93 : col 0 = 1 → col 12 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl94 : col 0 = 2 → col 12 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl96 : col 0 = 1 → col 14 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl97 : col 0 = 2 → col 14 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl98 : col 1 = 0 → col 3 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl99 : col 1 = 1 → col 3 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl100 : col 1 = 2 → col 3 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl101 : col 1 = 0 → col 12 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl102 : col 1 = 1 → col 12 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl103 : col 1 = 2 → col 12 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl105 : col 1 = 1 → col 14 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl106 : col 1 = 2 → col 14 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl107 : col 1 = 0 → col 16 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl108 : col 1 = 1 → col 16 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl109 : col 1 = 2 → col 16 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl110 : col 2 = 0 → col 9 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl111 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl112 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl113 : col 2 = 0 → col 16 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl114 : col 2 = 1 → col 16 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl115 : col 2 = 2 → col 16 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl117 : col 2 = 1 → col 18 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl118 : col 2 = 2 → col 18 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl119 : col 3 = 0 → col 15 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl120 : col 3 = 1 → col 15 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl121 : col 3 = 2 → col 15 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl123 : col 3 = 1 → col 18 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl124 : col 3 = 2 → col 18 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl125 : col 4 = 0 → col 6 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl128 : col 4 = 0 → col 7 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl131 : col 4 = 0 → col 8 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl134 : col 4 = 0 → col 18 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl142 : col 5 = 2 → col 6 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl144 : col 5 = 1 → col 17 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl146 : col 5 = 0 → col 20 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl150 : col 6 = 1 → col 19 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl154 : col 7 = 2 → col 17 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl156 : col 7 = 1 → col 19 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl160 : col 7 = 2 → col 20 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl162 : col 8 = 1 → col 9 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl163 : col 8 = 2 → col 9 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl165 : col 8 = 1 → col 11 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl166 : col 8 = 2 → col 11 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl167 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl168 : col 9 = 1 → col 10 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl169 : col 9 = 2 → col 10 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl170 : col 9 = 0 → col 15 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl171 : col 9 = 1 → col 15 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl172 : col 9 = 2 → col 15 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl174 : col 10 = 1 → col 18 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl175 : col 10 = 2 → col 18 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl176 : col 11 = 0 → col 15 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl180 : col 11 = 1 → col 18 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl181 : col 11 = 2 → col 18 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl183 : col 12 = 1 → col 18 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl184 : col 12 = 2 → col 18 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl186 : col 13 = 1 → col 14 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl187 : col 13 = 2 → col 14 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl188 : col 13 = 0 → col 16 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl192 : col 13 = 1 → col 18 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl193 : col 13 = 2 → col 18 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl194 : col 14 = 0 → col 17 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl198 : col 15 = 1 → col 16 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl199 : col 15 = 2 → col 16 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl201 : col 19 = 1 → col 20 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl207 : col 6 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl125 p0 a0
  have cl208 : col 7 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl128 p0 a0
  have cl209 : col 8 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl131 p0 a0
  have cl210 : col 18 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl134 p0 a0
  have cl211 : col 6 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl150 a0 p0
  have cl212 : col 6 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl207 hu
    let p1 := fun hu => cl211 hu
    cl26 p0 p1 a0
  have cl213 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl142 a0 hu
    cl212 p0
  have cl214 : col 7 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl156 a0 p0
  have cl215 : col 7 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl208 hu
    let p1 := fun hu => cl214 hu
    cl30 p0 p1 a0
  have cl216 : col 17 = 2 → False := fun a0 =>
    let p0 := fun hu => cl154 hu a0
    cl215 p0
  have cl217 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl160 hu a0
    cl215 p0
  have cl218 : col 20 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl201 p0 a0
  have cl219 : col 20 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl218 hu
    let p1 := fun hu => cl217 hu
    cl82 a0 p0 p1
  have cl220 : col 5 = 0 → False := fun a0 =>
    let p0 := fun hu => cl146 a0 hu
    cl219 p0
  have cl221 : col 5 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl220 hu
    let p1 := fun hu => cl213 hu
    cl22 p0 a0 p1
  have cl222 : col 17 = 1 → False := fun a0 =>
    let p0 := fun hu => cl144 hu a0
    cl221 p0
  have cl223 : col 17 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl222 hu
    let p1 := fun hu => cl216 hu
    cl70 a0 p0 p1
  have cl224 : col 14 = 0 → False := fun a0 =>
    let p0 := fun hu => cl194 a0 hu
    cl223 p0
  have cl225 : col 15 = 1 → col 1 ≠ 2 → col 18 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl120 hu a0
    let p1 := fun hu => cl124 hu a2
    let p2 := of_not_ne (fun hu => cl14 hu p0 p1)
    let p3 := fun hu => cl98 hu p2
    let p4 := of_not_ne (fun hu => cl6 p3 hu a1)
    let p5 := fun hu => cl102 p4 hu
    let p6 := fun hu => cl184 hu a2
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl92 hu p7
    let p9 := fun hu => cl224 hu
    let p10 := fun hu => cl105 p4 hu
    let p11 := of_not_ne (fun hu => cl58 p9 p10 hu)
    let p12 := fun hu => cl97 hu p11
    let p13 := of_not_ne (fun hu => cl2 p8 hu p12)
    let p14 := fun hu => cl90 p13 hu
    let p15 := fun hu => cl175 hu a2
    let p16 := of_not_ne (fun hu => cl42 hu p14 p15)
    let p17 := fun hu => cl167 hu p16
    let p18 := fun hu => cl171 hu a0
    let p19 := fun hu => cl209 hu
    let p20 := fun hu => cl87 p13 hu
    let p21 := of_not_ne (fun hu => cl34 p19 p20 hu)
    let p22 := fun hu => cl163 p21 hu
    cl38 p17 p18 p22
  have cl226 : col 16 = 2 → col 18 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl109 hu a0
    let p1 := fun hu => cl225 hu p0 a1
    let p2 := fun hu => cl199 hu a0
    let p3 := of_not_ne (fun hu => cl62 hu p1 p2)
    let p4 := fun hu => cl119 hu p3
    let p5 := fun hu => cl124 hu a1
    let p6 := of_not_ne (fun hu => cl14 p4 hu p5)
    let p7 := fun hu => cl99 hu p6
    let p8 := of_not_ne (fun hu => cl6 hu p7 p0)
    let p9 := fun hu => cl101 p8 hu
    let p10 := fun hu => cl184 hu a1
    let p11 := of_not_ne (fun hu => cl50 p9 hu p10)
    let p12 := fun hu => cl93 hu p11
    let p13 := fun hu => cl209 hu
    let p14 := fun hu => cl176 hu p3
    let p15 := fun hu => cl181 hu a1
    let p16 := of_not_ne (fun hu => cl46 p14 hu p15)
    let p17 := fun hu => cl165 hu p16
    let p18 := of_not_ne (fun hu => cl34 p13 p17 hu)
    let p19 := fun hu => cl88 hu p18
    let p20 := of_not_ne (fun hu => cl2 hu p12 p19)
    let p21 := fun hu => cl170 hu p3
    let p22 := fun hu => cl163 p18 hu
    let p23 := of_not_ne (fun hu => cl38 p21 hu p22)
    let p24 := fun hu => cl168 p23 hu
    let p25 := fun hu => cl175 hu a1
    let p26 := of_not_ne (fun hu => cl42 hu p24 p25)
    cl89 p20 p26
  have cl227 : col 10 = 0 → col 0 ≠ 1 → col 15 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl209 hu
    let p1 := fun hu => cl89 hu a0
    let p2 := of_not_ne (fun hu => cl2 p1 a1 hu)
    let p3 := fun hu => cl88 p2 hu
    let p4 := of_not_ne (fun hu => cl34 p0 hu p3)
    let p5 := fun hu => cl165 p4 hu
    let p6 := of_not_ne (fun hu => cl46 hu p5 a3)
    let p7 := fun hu => cl176 p6 hu
    let p8 := fun hu => cl167 hu a0
    let p9 := fun hu => cl162 p4 hu
    let p10 := of_not_ne (fun hu => cl38 p8 p9 hu)
    let p11 := fun hu => cl172 p10 hu
    cl62 p7 a2 p11
  have cl228 : col 9 = 2 → col 15 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl172 a0 hu
    let p1 := of_not_ne (fun hu => cl62 hu a1 p0)
    let p2 := fun hu => cl176 hu p1
    let p3 := fun hu => cl209 hu
    let p4 := fun hu => cl163 hu a0
    let p5 := of_not_ne (fun hu => cl34 p3 hu p4)
    let p6 := fun hu => cl165 p5 hu
    cl46 p2 p6 a2
  have cl229 : col 12 = 1 → col 15 ≠ 1 → col 18 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl224 hu
    let p1 := fun hu => cl93 hu a0
    let p2 := fun hu => cl181 hu a2
    let p3 := fun hu => cl227 hu p1 a1 p2
    let p4 := fun hu => cl175 hu a2
    let p5 := of_not_ne (fun hu => cl42 p3 hu p4)
    let p6 := fun hu => cl168 hu p5
    let p7 := fun hu => cl228 hu a1 p2
    let p8 := of_not_ne (fun hu => cl38 hu p6 p7)
    let p9 := fun hu => cl110 hu p8
    let p10 := fun hu => cl118 hu a2
    let p11 := of_not_ne (fun hu => cl10 p9 hu p10)
    let p12 := fun hu => cl114 p11 hu
    let p13 := fun hu => cl226 hu a2
    let p14 := of_not_ne (fun hu => cl66 hu p12 p13)
    let p15 := fun hu => cl188 hu p14
    let p16 := fun hu => cl193 hu a2
    let p17 := of_not_ne (fun hu => cl54 p15 hu p16)
    let p18 := fun hu => cl186 p17 hu
    let p19 := fun hu => cl107 hu p14
    let p20 := fun hu => cl102 hu a0
    let p21 := of_not_ne (fun hu => cl6 p19 p20 hu)
    let p22 := fun hu => cl106 p21 hu
    cl58 p0 p18 p22
  have cl230 : col 10 = 1 → col 15 ≠ 1 → col 18 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl168 hu a0
    let p1 := fun hu => cl181 hu a2
    let p2 := fun hu => cl228 hu a1 p1
    let p3 := of_not_ne (fun hu => cl38 hu p0 p2)
    let p4 := fun hu => cl110 hu p3
    let p5 := fun hu => cl118 hu a2
    let p6 := of_not_ne (fun hu => cl10 p4 hu p5)
    let p7 := fun hu => cl114 p6 hu
    let p8 := fun hu => cl226 hu a2
    let p9 := of_not_ne (fun hu => cl66 hu p7 p8)
    let p10 := fun hu => cl188 hu p9
    let p11 := fun hu => cl224 hu
    let p12 := fun hu => cl229 hu a1 a2
    let p13 := fun hu => cl184 hu a2
    let p14 := of_not_ne (fun hu => cl50 hu p12 p13)
    let p15 := fun hu => cl92 hu p14
    let p16 := fun hu => cl90 hu a0
    let p17 := of_not_ne (fun hu => cl2 p15 p16 hu)
    let p18 := fun hu => cl97 p17 hu
    let p19 := of_not_ne (fun hu => cl58 p11 hu p18)
    let p20 := fun hu => cl186 hu p19
    let p21 := fun hu => cl193 hu a2
    cl54 p10 p20 p21
  have cl231 : col 15 ≠ 1 → col 18 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl229 hu a0 a1
    let p1 := fun hu => cl184 hu a1
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl101 hu p2
    let p4 := fun hu => cl224 hu
    let p5 := fun hu => cl230 hu a0 a1
    let p6 := fun hu => cl175 hu a1
    let p7 := of_not_ne (fun hu => cl42 hu p5 p6)
    let p8 := fun hu => cl181 hu a1
    let p9 := of_not_ne (fun hu => cl227 p7 hu a0 p8)
    let p10 := fun hu => cl96 p9 hu
    let p11 := of_not_ne (fun hu => cl58 p4 p10 hu)
    let p12 := fun hu => cl106 hu p11
    let p13 := of_not_ne (fun hu => cl6 p3 hu p12)
    let p14 := fun hu => cl167 hu p7
    let p15 := fun hu => cl228 hu a0 p8
    let p16 := of_not_ne (fun hu => cl38 p14 hu p15)
    let p17 := fun hu => cl111 hu p16
    let p18 := fun hu => cl118 hu a1
    let p19 := of_not_ne (fun hu => cl10 hu p17 p18)
    let p20 := fun hu => cl113 p19 hu
    let p21 := fun hu => cl226 hu a1
    let p22 := of_not_ne (fun hu => cl66 p20 hu p21)
    cl108 p13 p22
  have cl232 : col 18 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl231 hu a0)
    let p1 := fun hu => cl198 p0 hu
    let p2 := fun hu => cl226 hu a0
    let p3 := of_not_ne (fun hu => cl66 hu p1 p2)
    let p4 := fun hu => cl188 hu p3
    let p5 := fun hu => cl193 hu a0
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := fun hu => cl224 hu
    let p8 := of_not_ne (fun hu => cl225 p0 hu a0)
    let p9 := fun hu => cl106 p8 hu
    let p10 := of_not_ne (fun hu => cl58 p7 hu p9)
    cl186 p6 p10
  have cl233 : col 18 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl210 hu
    let p1 := fun hu => cl232 hu
    cl74 p0 a0 p1
  have cl234 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl117 a0 hu
    cl233 p0
  have cl235 : col 3 = 1 → False := fun a0 =>
    let p0 := fun hu => cl123 a0 hu
    cl233 p0
  have cl236 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl174 a0 hu
    cl233 p0
  have cl237 : col 11 = 1 → False := fun a0 =>
    let p0 := fun hu => cl180 a0 hu
    cl233 p0
  have cl238 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl183 a0 hu
    cl233 p0
  have cl239 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl192 a0 hu
    cl233 p0
  have cl240 : col 9 = 0 → col 16 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl224 hu
    let p1 := fun hu => cl110 hu a0
    let p2 := fun hu => cl234 hu
    let p3 := of_not_ne (fun hu => cl10 p1 p2 hu)
    let p4 := fun hu => cl115 p3 hu
    let p5 := of_not_ne (fun hu => cl66 hu a1 p4)
    let p6 := fun hu => cl188 hu p5
    let p7 := fun hu => cl239 hu
    let p8 := of_not_ne (fun hu => cl54 p6 p7 hu)
    let p9 := fun hu => cl187 p8 hu
    let p10 := of_not_ne (fun hu => cl58 p0 hu p9)
    let p11 := fun hu => cl96 hu p10
    let p12 := fun hu => cl167 a0 hu
    let p13 := fun hu => cl236 hu
    let p14 := of_not_ne (fun hu => cl42 p12 p13 hu)
    let p15 := fun hu => cl91 hu p14
    let p16 := of_not_ne (fun hu => cl2 hu p11 p15)
    let p17 := fun hu => cl92 p16 hu
    let p18 := fun hu => cl238 hu
    let p19 := fun hu => cl107 hu p5
    let p20 := fun hu => cl105 hu p10
    let p21 := of_not_ne (fun hu => cl6 p19 p20 hu)
    let p22 := fun hu => cl103 p21 hu
    cl50 p17 p18 p22
  have cl241 : col 15 = 1 → False := fun a0 =>
    let p0 := fun hu => cl238 hu
    let p1 := fun hu => cl236 hu
    let p2 := fun hu => cl198 a0 hu
    let p3 := fun hu => cl240 hu p2
    let p4 := fun hu => cl171 hu a0
    let p5 := of_not_ne (fun hu => cl38 p3 p4 hu)
    let p6 := fun hu => cl169 p5 hu
    let p7 := of_not_ne (fun hu => cl42 hu p1 p6)
    let p8 := fun hu => cl89 hu p7
    let p9 := fun hu => cl209 hu
    let p10 := fun hu => cl163 hu p5
    let p11 := of_not_ne (fun hu => cl34 p9 hu p10)
    let p12 := fun hu => cl87 hu p11
    let p13 := of_not_ne (fun hu => cl2 p8 p12 hu)
    let p14 := fun hu => cl94 p13 hu
    let p15 := of_not_ne (fun hu => cl50 hu p0 p14)
    let p16 := fun hu => cl101 hu p15
    let p17 := fun hu => cl224 hu
    let p18 := fun hu => cl97 p13 hu
    let p19 := of_not_ne (fun hu => cl58 p17 hu p18)
    let p20 := fun hu => cl105 hu p19
    let p21 := fun hu => cl234 hu
    let p22 := fun hu => cl112 hu p5
    let p23 := of_not_ne (fun hu => cl10 hu p21 p22)
    let p24 := fun hu => cl113 p23 hu
    let p25 := of_not_ne (fun hu => cl66 p24 p2 hu)
    let p26 := fun hu => cl109 hu p25
    cl6 p16 p20 p26
  have cl242 : col 9 = 2 → False := fun a0 =>
    let p0 := fun hu => cl238 hu
    let p1 := fun hu => cl236 hu
    let p2 := fun hu => cl169 a0 hu
    let p3 := of_not_ne (fun hu => cl42 hu p1 p2)
    let p4 := fun hu => cl89 hu p3
    let p5 := fun hu => cl209 hu
    let p6 := fun hu => cl163 hu a0
    let p7 := of_not_ne (fun hu => cl34 p5 hu p6)
    let p8 := fun hu => cl87 hu p7
    let p9 := of_not_ne (fun hu => cl2 p4 p8 hu)
    let p10 := fun hu => cl94 p9 hu
    let p11 := of_not_ne (fun hu => cl50 hu p0 p10)
    let p12 := fun hu => cl101 hu p11
    let p13 := fun hu => cl224 hu
    let p14 := fun hu => cl97 p9 hu
    let p15 := of_not_ne (fun hu => cl58 p13 hu p14)
    let p16 := fun hu => cl105 hu p15
    let p17 := fun hu => cl241 hu
    let p18 := fun hu => cl172 a0 hu
    let p19 := of_not_ne (fun hu => cl62 hu p17 p18)
    let p20 := fun hu => cl119 hu p19
    let p21 := fun hu => cl235 hu
    let p22 := of_not_ne (fun hu => cl14 p20 p21 hu)
    let p23 := fun hu => cl100 hu p22
    cl6 p12 p16 p23
  have cl243 : col 9 = 0 → False := fun a0 =>
    let p0 := fun hu => cl238 hu
    let p1 := fun hu => cl235 hu
    let p2 := fun hu => cl170 a0 hu
    let p3 := fun hu => cl241 hu
    let p4 := of_not_ne (fun hu => cl62 p2 p3 hu)
    let p5 := fun hu => cl121 hu p4
    let p6 := of_not_ne (fun hu => cl14 hu p1 p5)
    let p7 := fun hu => cl98 hu p6
    let p8 := of_not_ne (fun hu => cl240 a0 hu)
    let p9 := fun hu => cl108 hu p8
    let p10 := of_not_ne (fun hu => cl6 p7 p9 hu)
    let p11 := fun hu => cl103 p10 hu
    let p12 := of_not_ne (fun hu => cl50 hu p0 p11)
    let p13 := fun hu => cl92 hu p12
    let p14 := fun hu => cl224 hu
    let p15 := fun hu => cl106 p10 hu
    let p16 := of_not_ne (fun hu => cl58 p14 hu p15)
    let p17 := fun hu => cl96 hu p16
    let p18 := fun hu => cl167 a0 hu
    let p19 := fun hu => cl236 hu
    let p20 := of_not_ne (fun hu => cl42 p18 p19 hu)
    let p21 := fun hu => cl91 hu p20
    cl2 p13 p17 p21
  have cl244 : col 9 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl243 hu
    let p1 := fun hu => cl242 hu
    cl38 p0 a0 p1
  have cl245 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl162 a0 hu
    cl244 p0
  have cl246 : col 8 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl209 hu
    let p1 := fun hu => cl245 hu
    cl34 p0 p1 a0
  have cl247 : col 0 = 2 → False := fun a0 =>
    let p0 := fun hu => cl88 a0 hu
    cl246 p0
  have cl248 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl166 hu a0
    cl246 p0
  have cl249 : col 11 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl237 hu
    let p1 := fun hu => cl248 hu
    cl46 a0 p0 p1
  have cl250 : col 15 = 0 → False := fun a0 =>
    let p0 := fun hu => cl176 hu a0
    cl249 p0
  have cl251 : col 15 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl250 hu
    let p1 := fun hu => cl241 hu
    cl62 p0 p1 a0
  have cl252 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl121 a0 hu
    cl251 p0
  have cl253 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl199 hu a0
    cl251 p0
  have cl254 : col 3 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl235 hu
    let p1 := fun hu => cl252 hu
    cl14 a0 p0 p1
  have cl255 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl98 a0 hu
    cl254 p0
  have cl256 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl108 a0 hu
    let p1 := fun hu => cl253 hu
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl188 hu p2
    let p4 := fun hu => cl239 hu
    let p5 := fun hu => cl224 hu
    let p6 := fun hu => cl105 a0 hu
    let p7 := of_not_ne (fun hu => cl58 p5 p6 hu)
    let p8 := fun hu => cl187 hu p7
    cl54 p3 p4 p8
  have cl257 : col 1 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl255 hu
    let p1 := fun hu => cl256 hu
    cl6 p0 p1 a0
  have cl258 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl103 hu a0
    cl257 p0
  have cl259 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl106 hu a0
    cl257 p0
  have cl260 : col 12 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl238 hu
    let p1 := fun hu => cl258 hu
    cl50 a0 p0 p1
  have cl261 : col 14 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl224 hu
    let p1 := fun hu => cl259 hu
    cl58 p0 a0 p1
  have cl262 : col 0 = 0 → False := fun a0 =>
    let p0 := fun hu => cl92 a0 hu
    cl260 p0
  have cl263 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl96 a0 hu
    cl261 p0
  have cl264 : False := 
    let p0 := fun hu => cl262 hu
    let p1 := fun hu => cl263 hu
    let p2 := fun hu => cl247 hu
    cl2 p0 p1 p2
  exact cl264
