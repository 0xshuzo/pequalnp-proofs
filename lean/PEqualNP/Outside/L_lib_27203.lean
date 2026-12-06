import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27203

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

end PEqualNP.Outside.L_lib_27203

open PEqualNP.Outside.L_lib_27203 in
theorem PEqualNP.Outside.L_lib_27203 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 5), (0, 11), (0, 18), (0, 19), (1, 10), (1, 15), (1, 16), (2, 4), (2, 6), (2, 12), (2, 20), (3, 13), (3, 16), (3, 17), (4, 10), (4, 11), (5, 8), (5, 12), (5, 18), (6, 8), (6, 18), (6, 19), (7, 14), (7, 15), (7, 17), (8, 12), (8, 18), (9, 10), (9, 11), (9, 19), (10, 16), (11, 12), (13, 14), (13, 16), (13, 20), (14, 15), (16, 17), (19, 20)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 3) (col0 16) (col0 n)
  have h : ∀ e ∈ [(0, 5), (0, 11), (0, 18), (0, 19), (1, 10), (1, 15), (1, 16), (2, 4), (2, 6), (2, 12), (2, 20), (3, 13), (3, 16), (3, 17), (4, 10), (4, 11), (5, 8), (5, 12), (5, 18), (6, 8), (6, 18), (6, 19), (7, 14), (7, 15), (7, 17), (8, 12), (8, 18), (9, 10), (9, 11), (9, 19), (10, 16), (11, 12), (13, 14), (13, 16), (13, 20), (14, 15), (16, 17), (19, 20)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 3) (col0 16) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 3 = 0 := perm_left (col0 3) (col0 16)
  have cv0 : col 16 = 1 := perm_right (col0 3) (col0 16) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e37 := (peel h).1
  have cl0 : col 3 ≠ 0 → False := fun h => h cu0
  have cl1 : col 16 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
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
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 0 = 0 → col 5 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl87 : col 0 = 1 → col 5 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl88 : col 0 = 2 → col 5 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl89 : col 0 = 0 → col 11 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl90 : col 0 = 1 → col 11 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl91 : col 0 = 2 → col 11 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl92 : col 0 = 0 → col 18 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl93 : col 0 = 1 → col 18 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl94 : col 0 = 2 → col 18 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl95 : col 0 = 0 → col 19 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl96 : col 0 = 1 → col 19 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl97 : col 0 = 2 → col 19 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl98 : col 1 = 0 → col 10 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl103 : col 1 = 2 → col 15 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl105 : col 1 = 1 → col 16 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl107 : col 2 = 0 → col 4 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl108 : col 2 = 1 → col 4 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl109 : col 2 = 2 → col 4 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl110 : col 2 = 0 → col 6 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl111 : col 2 = 1 → col 6 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl112 : col 2 = 2 → col 6 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl113 : col 2 = 0 → col 12 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl114 : col 2 = 1 → col 12 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl115 : col 2 = 2 → col 12 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl116 : col 2 = 0 → col 20 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl117 : col 2 = 1 → col 20 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl119 : col 3 = 0 → col 13 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl125 : col 3 = 0 → col 17 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl128 : col 4 = 0 → col 10 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl130 : col 4 = 2 → col 10 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl131 : col 4 = 0 → col 11 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl132 : col 4 = 1 → col 11 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl134 : col 5 = 0 → col 8 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl135 : col 5 = 1 → col 8 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl136 : col 5 = 2 → col 8 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl137 : col 5 = 0 → col 12 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl138 : col 5 = 1 → col 12 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl139 : col 5 = 2 → col 12 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl140 : col 5 = 0 → col 18 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl141 : col 5 = 1 → col 18 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl142 : col 5 = 2 → col 18 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl143 : col 6 = 0 → col 8 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl144 : col 6 = 1 → col 8 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl145 : col 6 = 2 → col 8 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl146 : col 6 = 0 → col 18 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl147 : col 6 = 1 → col 18 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl148 : col 6 = 2 → col 18 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl149 : col 6 = 0 → col 19 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl150 : col 6 = 1 → col 19 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl151 : col 6 = 2 → col 19 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl152 : col 7 = 0 → col 14 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl153 : col 7 = 1 → col 14 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl155 : col 7 = 0 → col 15 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl156 : col 7 = 1 → col 15 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl160 : col 7 = 2 → col 17 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl161 : col 8 = 0 → col 12 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl162 : col 8 = 1 → col 12 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl163 : col 8 = 2 → col 12 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl164 : col 8 = 0 → col 18 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl165 : col 8 = 1 → col 18 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl166 : col 8 = 2 → col 18 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl167 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl169 : col 9 = 2 → col 10 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl170 : col 9 = 0 → col 11 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl171 : col 9 = 1 → col 11 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl173 : col 9 = 0 → col 19 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl174 : col 9 = 1 → col 19 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl175 : col 9 = 2 → col 19 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl177 : col 10 = 1 → col 16 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl179 : col 11 = 0 → col 12 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl180 : col 11 = 1 → col 12 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl181 : col 11 = 2 → col 12 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl184 : col 13 = 2 → col 14 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl186 : col 13 = 1 → col 16 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl190 : col 13 = 2 → col 20 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl191 : col 14 = 0 → col 15 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl192 : col 14 = 1 → col 15 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl195 : col 16 = 1 → col 17 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl197 : col 19 = 0 → col 20 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl198 : col 19 = 1 → col 20 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl204 : col 1 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl105 a0 p0
  have cl205 : col 13 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl119 p0 a0
  have cl206 : col 17 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl125 p0 a0
  have cl207 : col 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl177 a0 p0
  have cl208 : col 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl186 a0 p0
  have cl209 : col 13 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl205 hu
    let p1 := fun hu => cl208 hu
    cl54 p0 p1 a0
  have cl210 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl184 hu a0
    cl209 p0
  have cl211 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl190 hu a0
    cl209 p0
  have cl212 : col 17 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl195 p0 a0
  have cl213 : col 17 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl206 hu
    let p1 := fun hu => cl212 hu
    cl70 p0 p1 a0
  have cl214 : col 7 = 2 → False := fun a0 =>
    let p0 := fun hu => cl160 a0 hu
    cl213 p0
  have cl215 : col 12 = 2 → col 4 ≠ 2 → col 18 = 2 → col 19 = 2 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl115 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a4 p0)
    let p2 := fun hu => cl107 p1 hu
    let p3 := of_not_ne (fun hu => cl18 p2 hu a1)
    let p4 := fun hu => cl132 p3 hu
    let p5 := fun hu => cl181 hu a0
    let p6 := of_not_ne (fun hu => cl46 hu p4 p5)
    let p7 := fun hu => cl89 hu p6
    let p8 := fun hu => cl94 hu a2
    let p9 := of_not_ne (fun hu => cl2 p7 hu p8)
    let p10 := fun hu => cl110 p1 hu
    let p11 := fun hu => cl148 hu a2
    let p12 := of_not_ne (fun hu => cl26 p10 hu p11)
    let p13 := fun hu => cl144 p12 hu
    let p14 := fun hu => cl163 hu a0
    let p15 := of_not_ne (fun hu => cl34 hu p13 p14)
    let p16 := fun hu => cl134 hu p15
    let p17 := fun hu => cl139 hu a0
    let p18 := of_not_ne (fun hu => cl22 p16 hu p17)
    cl87 p9 p18
  have cl218 : col 8 = 1 → col 12 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl135 hu a0
    let p1 := of_not_ne (fun hu => cl22 hu p0 a2)
    let p2 := fun hu => cl162 a0 hu
    let p3 := of_not_ne (fun hu => cl50 hu p2 a1)
    cl137 p1 p3
  have cl219 : col 12 ≠ 2 → col 18 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl142 hu a1
    let p1 := fun hu => cl218 hu a0 p0
    let p2 := fun hu => cl166 hu a1
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl134 hu p3
    let p5 := of_not_ne (fun hu => cl22 p4 hu p0)
    let p6 := fun hu => cl161 p3 hu
    let p7 := of_not_ne (fun hu => cl50 p6 hu a0)
    cl138 p5 p7
  have cl220 : col 18 = 2 → col 19 = 2 → col 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl207 hu
    let p1 := of_not_ne (fun hu => cl219 hu a0)
    let p2 := of_not_ne (fun hu => cl215 p1 hu a0 a1 a2)
    let p3 := fun hu => cl130 p2 hu
    let p4 := of_not_ne (fun hu => cl42 hu p0 p3)
    let p5 := fun hu => cl167 hu p4
    let p6 := fun hu => cl175 hu a1
    let p7 := of_not_ne (fun hu => cl38 p5 hu p6)
    let p8 := fun hu => cl171 p7 hu
    let p9 := fun hu => cl181 hu p1
    let p10 := of_not_ne (fun hu => cl46 hu p8 p9)
    let p11 := fun hu => cl89 hu p10
    let p12 := fun hu => cl115 hu p1
    let p13 := of_not_ne (fun hu => cl10 hu a2 p12)
    let p14 := fun hu => cl110 p13 hu
    let p15 := fun hu => cl148 hu a0
    let p16 := of_not_ne (fun hu => cl26 p14 hu p15)
    let p17 := fun hu => cl144 p16 hu
    let p18 := fun hu => cl166 hu a0
    let p19 := of_not_ne (fun hu => cl34 hu p17 p18)
    let p20 := fun hu => cl134 hu p19
    let p21 := fun hu => cl142 hu a0
    let p22 := of_not_ne (fun hu => cl22 p20 hu p21)
    let p23 := fun hu => cl87 hu p22
    let p24 := fun hu => cl94 hu a0
    cl2 p11 p23 p24
  have cl222 : col 8 = 0 → col 18 ≠ 2 → col 6 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl143 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 hu a2)
    let p2 := fun hu => cl164 a0 hu
    let p3 := of_not_ne (fun hu => cl74 p2 hu a1)
    cl147 p1 p3
  have cl223 : col 18 = 0 → col 5 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl92 hu a0
    let p1 := of_not_ne (fun hu => cl2 p0 hu a2)
    let p2 := fun hu => cl140 hu a0
    let p3 := of_not_ne (fun hu => cl22 p2 hu a1)
    cl87 p1 p3
  have cl224 : col 5 ≠ 2 → col 18 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl223 hu a0 a2
    let p1 := of_not_ne (fun hu => cl74 p0 hu a1)
    let p2 := fun hu => cl93 hu p1
    let p3 := of_not_ne (fun hu => cl2 hu p2 a2)
    let p4 := fun hu => cl141 hu p1
    let p5 := of_not_ne (fun hu => cl22 hu p4 a0)
    cl86 p3 p5
  have cl225 : col 19 = 2 → col 2 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl220 hu a0 a1
    let p1 := fun hu => cl151 hu a0
    let p2 := fun hu => cl222 hu p0 p1
    let p3 := fun hu => cl97 hu a0
    let p4 := of_not_ne (fun hu => cl224 hu p0 p3)
    let p5 := fun hu => cl136 p4 hu
    let p6 := of_not_ne (fun hu => cl34 p2 hu p5)
    let p7 := fun hu => cl144 hu p6
    let p8 := of_not_ne (fun hu => cl26 hu p7 p1)
    let p9 := fun hu => cl165 p6 hu
    let p10 := of_not_ne (fun hu => cl74 hu p9 p0)
    cl146 p8 p10
  have cl226 : col 18 = 0 → col 8 ≠ 2 → col 20 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl117 hu a2
    let p1 := fun hu => cl146 hu a0
    let p2 := fun hu => cl164 hu a0
    let p3 := of_not_ne (fun hu => cl34 p2 hu a1)
    let p4 := fun hu => cl144 hu p3
    let p5 := of_not_ne (fun hu => cl26 p1 p4 hu)
    let p6 := fun hu => cl112 hu p5
    let p7 := of_not_ne (fun hu => cl10 hu p0 p6)
    let p8 := fun hu => cl162 p3 hu
    let p9 := fun hu => cl140 hu a0
    let p10 := fun hu => cl135 hu p3
    let p11 := of_not_ne (fun hu => cl22 p9 p10 hu)
    let p12 := fun hu => cl139 p11 hu
    let p13 := of_not_ne (fun hu => cl50 hu p8 p12)
    cl113 p7 p13
  have cl227 : col 8 ≠ 2 → col 18 ≠ 2 → col 20 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl226 hu a0 a2
    let p1 := of_not_ne (fun hu => cl74 p0 hu a1)
    let p2 := fun hu => cl165 hu p1
    let p3 := of_not_ne (fun hu => cl34 hu p2 a0)
    let p4 := fun hu => cl134 hu p3
    let p5 := fun hu => cl141 hu p1
    let p6 := fun hu => cl198 hu a2
    let p7 := fun hu => cl117 hu a2
    let p8 := fun hu => cl225 hu p7
    let p9 := of_not_ne (fun hu => cl78 hu p6 p8)
    let p10 := fun hu => cl95 hu p9
    let p11 := fun hu => cl93 hu p1
    let p12 := of_not_ne (fun hu => cl2 p10 p11 hu)
    let p13 := fun hu => cl88 p12 hu
    cl22 p4 p5 p13
  have cl228 : col 18 ≠ 2 → col 20 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl198 hu a1
    let p1 := fun hu => cl117 hu a1
    let p2 := fun hu => cl225 hu p1
    let p3 := of_not_ne (fun hu => cl78 hu p0 p2)
    let p4 := fun hu => cl149 hu p3
    let p5 := of_not_ne (fun hu => cl227 hu a0 a1)
    let p6 := fun hu => cl145 hu p5
    let p7 := of_not_ne (fun hu => cl26 p4 hu p6)
    let p8 := fun hu => cl147 p7 hu
    let p9 := of_not_ne (fun hu => cl74 hu p8 a0)
    let p10 := fun hu => cl140 hu p9
    let p11 := fun hu => cl136 hu p5
    let p12 := of_not_ne (fun hu => cl22 p10 hu p11)
    let p13 := fun hu => cl138 p12 hu
    let p14 := fun hu => cl163 p5 hu
    let p15 := of_not_ne (fun hu => cl50 hu p13 p14)
    let p16 := fun hu => cl179 hu p15
    let p17 := of_not_ne (fun hu => cl224 p11 a0 hu)
    let p18 := fun hu => cl91 p17 hu
    let p19 := of_not_ne (fun hu => cl46 p16 hu p18)
    let p20 := fun hu => cl132 hu p19
    let p21 := fun hu => cl113 hu p15
    let p22 := of_not_ne (fun hu => cl10 p21 p1 hu)
    let p23 := fun hu => cl109 p22 hu
    let p24 := of_not_ne (fun hu => cl18 hu p20 p23)
    let p25 := fun hu => cl128 p24 hu
    let p26 := fun hu => cl207 hu
    let p27 := fun hu => cl173 hu p3
    let p28 := fun hu => cl171 hu p19
    let p29 := of_not_ne (fun hu => cl38 p27 p28 hu)
    let p30 := fun hu => cl169 p29 hu
    cl42 p25 p26 p30
  have cl229 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl198 hu a0
    let p1 := fun hu => cl117 hu a0
    let p2 := fun hu => cl225 hu p1
    let p3 := of_not_ne (fun hu => cl78 hu p0 p2)
    let p4 := fun hu => cl95 hu p3
    let p5 := of_not_ne (fun hu => cl228 hu a0)
    let p6 := fun hu => cl94 hu p5
    let p7 := of_not_ne (fun hu => cl2 p4 hu p6)
    let p8 := fun hu => cl87 p7 hu
    let p9 := fun hu => cl142 hu p5
    let p10 := of_not_ne (fun hu => cl22 hu p8 p9)
    let p11 := fun hu => cl149 hu p3
    let p12 := fun hu => cl148 hu p5
    let p13 := of_not_ne (fun hu => cl26 p11 hu p12)
    let p14 := fun hu => cl144 p13 hu
    let p15 := fun hu => cl166 hu p5
    let p16 := of_not_ne (fun hu => cl34 hu p14 p15)
    cl134 p10 p16
  have cl230 : col 20 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl229 hu
    let p1 := fun hu => cl211 hu
    cl82 a0 p0 p1
  have cl231 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl116 a0 hu
    cl230 p0
  have cl232 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl197 a0 hu
    cl230 p0
  have cl233 : col 15 = 0 → False := fun a0 =>
    let p0 := fun hu => cl155 hu a0
    let p1 := fun hu => cl214 hu
    let p2 := of_not_ne (fun hu => cl30 p0 hu p1)
    let p3 := fun hu => cl191 hu a0
    let p4 := fun hu => cl210 hu
    let p5 := of_not_ne (fun hu => cl58 p3 hu p4)
    cl153 p2 p5
  have cl234 : col 15 = 1 → False := fun a0 =>
    let p0 := fun hu => cl156 hu a0
    let p1 := fun hu => cl214 hu
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl192 hu a0
    let p4 := fun hu => cl210 hu
    let p5 := of_not_ne (fun hu => cl58 hu p3 p4)
    cl152 p2 p5
  have cl235 : col 15 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl233 hu
    let p1 := fun hu => cl234 hu
    cl62 p0 p1 a0
  have cl236 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl103 a0 hu
    cl235 p0
  have cl237 : col 1 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl204 hu
    let p1 := fun hu => cl236 hu
    cl6 a0 p0 p1
  have cl238 : col 10 = 0 → False := fun a0 =>
    let p0 := fun hu => cl98 hu a0
    cl237 p0
  have cl239 : col 10 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl238 hu
    let p1 := fun hu => cl207 hu
    cl42 p0 p1 a0
  have cl240 : col 4 = 2 → False := fun a0 =>
    let p0 := fun hu => cl130 a0 hu
    cl239 p0
  have cl241 : col 9 = 2 → False := fun a0 =>
    let p0 := fun hu => cl169 a0 hu
    cl239 p0
  have cl242 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl231 hu
    let p1 := of_not_ne (fun hu => cl219 hu a0)
    let p2 := fun hu => cl115 hu p1
    let p3 := of_not_ne (fun hu => cl10 p0 hu p2)
    let p4 := fun hu => cl108 p3 hu
    let p5 := fun hu => cl240 hu
    let p6 := of_not_ne (fun hu => cl18 hu p4 p5)
    let p7 := fun hu => cl131 p6 hu
    let p8 := fun hu => cl181 hu p1
    let p9 := of_not_ne (fun hu => cl46 p7 hu p8)
    let p10 := fun hu => cl90 hu p9
    let p11 := fun hu => cl94 hu a0
    let p12 := of_not_ne (fun hu => cl2 hu p10 p11)
    let p13 := fun hu => cl111 p3 hu
    let p14 := fun hu => cl148 hu a0
    let p15 := of_not_ne (fun hu => cl26 hu p13 p14)
    let p16 := fun hu => cl143 p15 hu
    let p17 := fun hu => cl166 hu a0
    let p18 := of_not_ne (fun hu => cl34 p16 hu p17)
    let p19 := fun hu => cl135 hu p18
    let p20 := fun hu => cl142 hu a0
    let p21 := of_not_ne (fun hu => cl22 hu p19 p20)
    cl86 p12 p21
  have cl243 : col 18 = 0 → col 8 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl92 hu a0
    let p1 := fun hu => cl140 hu a0
    let p2 := fun hu => cl164 hu a0
    let p3 := of_not_ne (fun hu => cl34 p2 hu a1)
    let p4 := fun hu => cl135 hu p3
    let p5 := of_not_ne (fun hu => cl22 p1 p4 hu)
    let p6 := fun hu => cl88 hu p5
    let p7 := of_not_ne (fun hu => cl2 p0 hu p6)
    let p8 := fun hu => cl232 hu
    let p9 := fun hu => cl146 hu a0
    let p10 := fun hu => cl144 hu p3
    let p11 := of_not_ne (fun hu => cl26 p9 p10 hu)
    let p12 := fun hu => cl151 p11 hu
    let p13 := of_not_ne (fun hu => cl78 p8 hu p12)
    cl96 p7 p13
  have cl244 : col 8 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl231 hu
    let p1 := fun hu => cl243 hu a0
    let p2 := fun hu => cl242 hu
    let p3 := of_not_ne (fun hu => cl74 p1 hu p2)
    let p4 := fun hu => cl165 hu p3
    let p5 := of_not_ne (fun hu => cl34 hu p4 a0)
    let p6 := of_not_ne (fun hu => cl222 p5 p2 hu)
    let p7 := fun hu => cl112 hu p6
    let p8 := of_not_ne (fun hu => cl10 p0 hu p7)
    let p9 := fun hu => cl161 p5 hu
    let p10 := fun hu => cl134 hu p5
    let p11 := fun hu => cl141 hu p3
    let p12 := of_not_ne (fun hu => cl22 p10 p11 hu)
    let p13 := fun hu => cl139 p12 hu
    let p14 := of_not_ne (fun hu => cl50 p9 hu p13)
    cl114 p8 p14
  have cl247 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl136 a0 hu
    cl244 p0
  have cl248 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl145 a0 hu
    cl244 p0
  have cl249 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl163 hu a0
    cl244 p0
  have cl250 : col 0 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl247 hu
    let p1 := fun hu => cl242 hu
    cl224 p0 p1 a0
  have cl253 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl181 a0 hu
    let p1 := fun hu => cl219 p0 hu
    let p2 := fun hu => cl91 hu a0
    let p3 := of_not_ne (fun hu => cl224 hu p1 p2)
    cl247 p3
  have cl254 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl97 hu a0
    cl250 p0
  have cl255 : col 19 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl232 hu
    let p1 := fun hu => cl254 hu
    cl78 p0 a0 p1
  have cl256 : col 6 = 1 → False := fun a0 =>
    let p0 := fun hu => cl150 a0 hu
    cl255 p0
  have cl257 : col 9 = 1 → False := fun a0 =>
    let p0 := fun hu => cl174 a0 hu
    cl255 p0
  have cl258 : col 6 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl256 hu
    let p1 := fun hu => cl248 hu
    cl26 a0 p0 p1
  have cl259 : col 9 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl257 hu
    let p1 := fun hu => cl241 hu
    cl38 a0 p0 p1
  have cl260 : col 18 = 0 → False := fun a0 =>
    let p0 := fun hu => cl146 hu a0
    cl258 p0
  have cl261 : col 11 = 0 → False := fun a0 =>
    let p0 := fun hu => cl170 hu a0
    cl259 p0
  have cl262 : col 18 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl260 hu
    let p1 := fun hu => cl242 hu
    cl74 p0 a0 p1
  have cl263 : col 11 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl261 hu
    let p1 := fun hu => cl253 hu
    cl46 p0 a0 p1
  have cl264 : col 5 = 1 → False := fun a0 =>
    let p0 := fun hu => cl141 a0 hu
    cl262 p0
  have cl266 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl180 hu a0
    cl263 p0
  have cl267 : col 5 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl264 hu
    let p1 := fun hu => cl247 hu
    cl22 a0 p0 p1
  have cl269 : col 12 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl266 hu
    let p1 := fun hu => cl249 hu
    cl50 a0 p0 p1
  have cl270 : False := 
    let p0 := of_not_ne (fun hu => cl267 hu)
    let p1 := of_not_ne (fun hu => cl269 hu)
    cl137 p0 p1
  exact cl270
