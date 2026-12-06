import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27204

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

end PEqualNP.Outside.L_lib_27204

open PEqualNP.Outside.L_lib_27204 in
theorem PEqualNP.Outside.L_lib_27204 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 11), (0, 19), (0, 20), (1, 7), (1, 10), (1, 11), (1, 20), (2, 8), (2, 13), (2, 14), (2, 18), (3, 12), (3, 13), (3, 14), (4, 5), (4, 7), (4, 20), (5, 6), (5, 9), (5, 10), (5, 11), (5, 12), (5, 14), (5, 15), (5, 16), (5, 18), (5, 19), (6, 7), (6, 8), (7, 17), (8, 15), (8, 17), (9, 16), (10, 17), (12, 20), (13, 15), (13, 19), (17, 18)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 5) (col0 9) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 11), (0, 19), (0, 20), (1, 7), (1, 10), (1, 11), (1, 20), (2, 8), (2, 13), (2, 14), (2, 18), (3, 12), (3, 13), (3, 14), (4, 5), (4, 7), (4, 20), (5, 6), (5, 9), (5, 10), (5, 11), (5, 12), (5, 14), (5, 15), (5, 16), (5, 18), (5, 19), (6, 7), (6, 8), (7, 17), (8, 15), (8, 17), (9, 16), (10, 17), (12, 20), (13, 15), (13, 19), (17, 18)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 5) (col0 9) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 5 = 0 := perm_left (col0 5) (col0 9)
  have cv0 : col 9 = 1 := perm_right (col0 5) (col0 9) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨e20, h⟩ := peel h
  have ⟨e21, h⟩ := peel h
  have ⟨e22, h⟩ := peel h
  have ⟨e23, h⟩ := peel h
  have ⟨e24, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e26, h⟩ := peel h
  have ⟨e27, h⟩ := peel h
  have ⟨e28, h⟩ := peel h
  have ⟨e29, h⟩ := peel h
  have ⟨e30, h⟩ := peel h
  have ⟨e31, h⟩ := peel h
  have ⟨e32, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e34, h⟩ := peel h
  have ⟨e35, h⟩ := peel h
  have ⟨e36, h⟩ := peel h
  have ⟨e37, h⟩ := peel h
  have e38 := (peel h).1
  have cl0 : col 5 ≠ 0 → False := fun h => h cu0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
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
  have cl86 : col 0 = 0 → col 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl87 : col 0 = 1 → col 3 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl88 : col 0 = 2 → col 3 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl90 : col 0 = 1 → col 11 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl91 : col 0 = 2 → col 11 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl93 : col 0 = 1 → col 19 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl94 : col 0 = 2 → col 19 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl95 : col 0 = 0 → col 20 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl96 : col 0 = 1 → col 20 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl97 : col 0 = 2 → col 20 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl98 : col 1 = 0 → col 7 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl99 : col 1 = 1 → col 7 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl100 : col 1 = 2 → col 7 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl102 : col 1 = 1 → col 10 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl103 : col 1 = 2 → col 10 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl105 : col 1 = 1 → col 11 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl106 : col 1 = 2 → col 11 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl107 : col 1 = 0 → col 20 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl108 : col 1 = 1 → col 20 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl109 : col 1 = 2 → col 20 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl110 : col 2 = 0 → col 8 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl111 : col 2 = 1 → col 8 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl112 : col 2 = 2 → col 8 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl113 : col 2 = 0 → col 13 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl114 : col 2 = 1 → col 13 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl115 : col 2 = 2 → col 13 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl117 : col 2 = 1 → col 14 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl118 : col 2 = 2 → col 14 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl120 : col 2 = 1 → col 18 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl121 : col 2 = 2 → col 18 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl123 : col 3 = 1 → col 12 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl124 : col 3 = 2 → col 12 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl125 : col 3 = 0 → col 13 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl126 : col 3 = 1 → col 13 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl127 : col 3 = 2 → col 13 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl129 : col 3 = 1 → col 14 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl130 : col 3 = 2 → col 14 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl131 : col 4 = 0 → col 5 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl135 : col 4 = 1 → col 7 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl136 : col 4 = 2 → col 7 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl138 : col 4 = 1 → col 20 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl139 : col 4 = 2 → col 20 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl140 : col 5 = 0 → col 6 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl146 : col 5 = 0 → col 10 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl149 : col 5 = 0 → col 11 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl152 : col 5 = 0 → col 12 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl155 : col 5 = 0 → col 14 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl158 : col 5 = 0 → col 15 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl164 : col 5 = 0 → col 18 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl167 : col 5 = 0 → col 19 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl171 : col 6 = 1 → col 7 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl172 : col 6 = 2 → col 7 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl174 : col 6 = 1 → col 8 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl175 : col 6 = 2 → col 8 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl176 : col 7 = 0 → col 17 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl177 : col 7 = 1 → col 17 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl178 : col 7 = 2 → col 17 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl180 : col 8 = 1 → col 15 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl181 : col 8 = 2 → col 15 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl182 : col 8 = 0 → col 17 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl183 : col 8 = 1 → col 17 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl184 : col 8 = 2 → col 17 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl189 : col 10 = 1 → col 17 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl190 : col 10 = 2 → col 17 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl192 : col 12 = 1 → col 20 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl193 : col 12 = 2 → col 20 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl195 : col 13 = 1 → col 15 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl196 : col 13 = 2 → col 15 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl198 : col 13 = 1 → col 19 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl199 : col 13 = 2 → col 19 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl201 : col 17 = 1 → col 18 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl202 : col 17 = 2 → col 18 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl207 : col 4 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl131 a0 p0
  have cl208 : col 6 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl140 p0 a0
  have cl209 : col 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl146 p0 a0
  have cl210 : col 11 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl149 p0 a0
  have cl211 : col 12 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl152 p0 a0
  have cl212 : col 14 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl155 p0 a0
  have cl213 : col 15 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl158 p0 a0
  have cl215 : col 18 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl164 p0 a0
  have cl216 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl167 p0 a0
  have cl219 : col 2 = 1 → col 13 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl114 a0 hu
    let p1 := of_not_ne (fun hu => cl54 hu p0 a1)
    let p2 := fun hu => cl125 hu p1
    let p3 := fun hu => cl212 hu
    let p4 := fun hu => cl117 a0 hu
    let p5 := of_not_ne (fun hu => cl58 p3 p4 hu)
    let p6 := fun hu => cl130 hu p5
    cl14 p2 a2 p6
  have cl220 : col 18 = 2 → col 2 ≠ 1 → col 13 ≠ 2 → col 7 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl121 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a1 p0)
    let p2 := fun hu => cl110 p1 hu
    let p3 := fun hu => cl213 hu
    let p4 := fun hu => cl113 p1 hu
    let p5 := of_not_ne (fun hu => cl54 p4 hu a2)
    let p6 := fun hu => cl195 p5 hu
    let p7 := of_not_ne (fun hu => cl62 p3 p6 hu)
    let p8 := fun hu => cl181 hu p7
    let p9 := of_not_ne (fun hu => cl34 p2 hu p8)
    let p10 := fun hu => cl183 p9 hu
    let p11 := fun hu => cl202 hu a0
    let p12 := of_not_ne (fun hu => cl70 hu p10 p11)
    let p13 := fun hu => cl176 hu p12
    let p14 := fun hu => cl208 hu
    let p15 := fun hu => cl174 hu p9
    let p16 := of_not_ne (fun hu => cl26 p14 p15 hu)
    let p17 := fun hu => cl172 p16 hu
    cl30 p13 a3 p17
  have cl221 : col 7 = 0 → col 17 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl209 hu
    let p1 := fun hu => cl98 hu a0
    let p2 := of_not_ne (fun hu => cl6 p1 hu a2)
    let p3 := fun hu => cl102 p2 hu
    let p4 := fun hu => cl176 a0 hu
    let p5 := of_not_ne (fun hu => cl70 p4 a1 hu)
    let p6 := fun hu => cl190 hu p5
    cl42 p0 p3 p6
  have cl222 : col 13 ≠ 2 → col 20 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl211 hu
    let p1 := fun hu => cl193 hu a1
    let p2 := of_not_ne (fun hu => cl50 p0 hu p1)
    let p3 := fun hu => cl123 hu p2
    let p4 := fun hu => cl219 hu a0 p3
    let p5 := fun hu => cl215 hu
    let p6 := fun hu => cl207 hu
    let p7 := fun hu => cl139 hu a1
    let p8 := of_not_ne (fun hu => cl18 p6 hu p7)
    let p9 := fun hu => cl135 p8 hu
    let p10 := fun hu => cl220 hu p4 a0 p9
    let p11 := of_not_ne (fun hu => cl74 p5 hu p10)
    let p12 := fun hu => cl201 hu p11
    let p13 := fun hu => cl109 hu a1
    let p14 := fun hu => cl221 hu p12 p13
    let p15 := of_not_ne (fun hu => cl30 p14 p9 hu)
    let p16 := fun hu => cl178 p15 hu
    let p17 := of_not_ne (fun hu => cl70 hu p12 p16)
    let p18 := fun hu => cl182 hu p17
    let p19 := fun hu => cl208 hu
    let p20 := fun hu => cl172 hu p15
    let p21 := of_not_ne (fun hu => cl26 p19 hu p20)
    let p22 := fun hu => cl174 p21 hu
    let p23 := of_not_ne (fun hu => cl34 p18 p22 hu)
    let p24 := fun hu => cl112 hu p23
    let p25 := of_not_ne (fun hu => cl10 hu p4 p24)
    let p26 := fun hu => cl113 p25 hu
    let p27 := fun hu => cl213 hu
    let p28 := fun hu => cl181 p23 hu
    let p29 := of_not_ne (fun hu => cl62 p27 hu p28)
    let p30 := fun hu => cl195 hu p29
    cl54 p26 p30 a0
  have cl223 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl211 hu
    let p1 := fun hu => cl193 hu a0
    let p2 := of_not_ne (fun hu => cl50 p0 hu p1)
    let p3 := fun hu => cl123 hu p2
    let p4 := of_not_ne (fun hu => cl222 hu a0)
    let p5 := fun hu => cl127 hu p4
    let p6 := of_not_ne (fun hu => cl14 hu p3 p5)
    let p7 := fun hu => cl86 hu p6
    let p8 := fun hu => cl216 hu
    let p9 := fun hu => cl199 p4 hu
    let p10 := of_not_ne (fun hu => cl78 p8 hu p9)
    let p11 := fun hu => cl93 hu p10
    let p12 := fun hu => cl97 hu a0
    cl2 p7 p11 p12
  have cl224 : col 7 = 2 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl216 hu
    let p1 := fun hu => cl207 hu
    let p2 := fun hu => cl136 hu a0
    let p3 := of_not_ne (fun hu => cl18 p1 hu p2)
    let p4 := fun hu => cl138 p3 hu
    let p5 := fun hu => cl223 hu
    let p6 := of_not_ne (fun hu => cl82 hu p4 p5)
    let p7 := fun hu => cl95 hu p6
    let p8 := fun hu => cl210 hu
    let p9 := fun hu => cl107 hu p6
    let p10 := fun hu => cl100 hu a0
    let p11 := of_not_ne (fun hu => cl6 p9 hu p10)
    let p12 := fun hu => cl105 p11 hu
    let p13 := of_not_ne (fun hu => cl46 p8 p12 hu)
    let p14 := fun hu => cl91 hu p13
    let p15 := of_not_ne (fun hu => cl2 p7 hu p14)
    let p16 := fun hu => cl93 p15 hu
    let p17 := of_not_ne (fun hu => cl78 p0 p16 hu)
    let p18 := fun hu => cl199 hu p17
    let p19 := fun hu => cl87 p15 hu
    let p20 := fun hu => cl219 hu p18 p19
    let p21 := fun hu => cl208 hu
    let p22 := fun hu => cl172 hu a0
    let p23 := of_not_ne (fun hu => cl26 p21 hu p22)
    let p24 := fun hu => cl174 p23 hu
    let p25 := of_not_ne (fun hu => cl34 a1 p24 hu)
    let p26 := fun hu => cl112 hu p25
    let p27 := of_not_ne (fun hu => cl10 hu p20 p26)
    let p28 := fun hu => cl213 hu
    let p29 := fun hu => cl181 p25 hu
    let p30 := of_not_ne (fun hu => cl62 p28 hu p29)
    let p31 := fun hu => cl195 hu p30
    let p32 := of_not_ne (fun hu => cl54 hu p31 p18)
    cl113 p27 p32
  have cl225 : col 3 = 1 → col 8 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl111 hu a1
    let p1 := fun hu => cl212 hu
    let p2 := fun hu => cl129 a0 hu
    let p3 := of_not_ne (fun hu => cl58 p1 p2 hu)
    let p4 := fun hu => cl118 hu p3
    let p5 := of_not_ne (fun hu => cl10 hu p0 p4)
    let p6 := fun hu => cl126 a0 hu
    let p7 := fun hu => cl213 hu
    let p8 := fun hu => cl180 a1 hu
    let p9 := of_not_ne (fun hu => cl62 p7 p8 hu)
    let p10 := fun hu => cl196 hu p9
    let p11 := of_not_ne (fun hu => cl54 hu p6 p10)
    cl113 p5 p11
  have cl226 : col 20 = 1 → col 8 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl216 hu
    let p1 := fun hu => cl225 hu a1
    let p2 := fun hu => cl211 hu
    let p3 := fun hu => cl192 hu a0
    let p4 := of_not_ne (fun hu => cl50 p2 p3 hu)
    let p5 := fun hu => cl124 hu p4
    let p6 := of_not_ne (fun hu => cl14 hu p1 p5)
    let p7 := fun hu => cl125 p6 hu
    let p8 := fun hu => cl213 hu
    let p9 := fun hu => cl180 a1 hu
    let p10 := of_not_ne (fun hu => cl62 p8 p9 hu)
    let p11 := fun hu => cl196 hu p10
    let p12 := of_not_ne (fun hu => cl54 p7 hu p11)
    let p13 := fun hu => cl198 p12 hu
    let p14 := fun hu => cl86 hu p6
    let p15 := fun hu => cl96 hu a0
    let p16 := of_not_ne (fun hu => cl2 p14 p15 hu)
    let p17 := fun hu => cl94 p16 hu
    cl78 p0 p13 p17
  have cl227 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl182 hu a0
    let p1 := fun hu => cl208 hu
    let p2 := fun hu => cl176 hu a0
    let p3 := fun hu => cl224 hu p0
    let p4 := of_not_ne (fun hu => cl30 p2 hu p3)
    let p5 := fun hu => cl171 hu p4
    let p6 := of_not_ne (fun hu => cl26 p1 p5 hu)
    let p7 := fun hu => cl175 p6 hu
    let p8 := of_not_ne (fun hu => cl34 p0 hu p7)
    let p9 := fun hu => cl225 hu p8
    let p10 := fun hu => cl226 hu p8
    let p11 := fun hu => cl223 hu
    let p12 := of_not_ne (fun hu => cl82 hu p10 p11)
    let p13 := fun hu => cl95 hu p12
    let p14 := fun hu => cl210 hu
    let p15 := fun hu => cl107 hu p12
    let p16 := fun hu => cl99 hu p4
    let p17 := of_not_ne (fun hu => cl6 p15 p16 hu)
    let p18 := fun hu => cl106 p17 hu
    let p19 := of_not_ne (fun hu => cl46 p14 hu p18)
    let p20 := fun hu => cl90 hu p19
    let p21 := of_not_ne (fun hu => cl2 p13 p20 hu)
    let p22 := fun hu => cl88 p21 hu
    let p23 := of_not_ne (fun hu => cl14 hu p9 p22)
    let p24 := fun hu => cl125 p23 hu
    let p25 := fun hu => cl216 hu
    let p26 := fun hu => cl94 p21 hu
    let p27 := of_not_ne (fun hu => cl78 p25 hu p26)
    let p28 := fun hu => cl198 hu p27
    let p29 := fun hu => cl213 hu
    let p30 := fun hu => cl180 p8 hu
    let p31 := of_not_ne (fun hu => cl62 p29 p30 hu)
    let p32 := fun hu => cl196 hu p31
    cl54 p24 p28 p32
  have cl228 : col 20 = 0 → col 0 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl210 hu
    let p1 := fun hu => cl107 hu a0
    let p2 := of_not_ne (fun hu => cl6 p1 hu a2)
    let p3 := fun hu => cl105 p2 hu
    let p4 := fun hu => cl95 hu a0
    let p5 := of_not_ne (fun hu => cl2 p4 a1 hu)
    let p6 := fun hu => cl91 p5 hu
    cl46 p0 p3 p6
  have cl229 : col 20 = 1 → col 17 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl108 hu a0
    let p1 := fun hu => cl209 hu
    let p2 := fun hu => cl189 hu a1
    let p3 := of_not_ne (fun hu => cl42 p1 p2 hu)
    let p4 := fun hu => cl103 hu p3
    let p5 := of_not_ne (fun hu => cl6 hu p0 p4)
    let p6 := fun hu => cl177 hu a1
    let p7 := fun hu => cl207 hu
    let p8 := fun hu => cl138 hu a0
    let p9 := of_not_ne (fun hu => cl18 p7 p8 hu)
    let p10 := fun hu => cl136 p9 hu
    let p11 := of_not_ne (fun hu => cl30 hu p6 p10)
    cl98 p5 p11
  have cl230 : col 17 = 1 → False := fun a0 =>
    let p0 := fun hu => cl215 hu
    let p1 := fun hu => cl201 a0 hu
    let p2 := of_not_ne (fun hu => cl74 p0 p1 hu)
    let p3 := fun hu => cl216 hu
    let p4 := fun hu => cl229 hu a0
    let p5 := fun hu => cl223 hu
    let p6 := of_not_ne (fun hu => cl82 hu p4 p5)
    let p7 := fun hu => cl209 hu
    let p8 := fun hu => cl189 hu a0
    let p9 := of_not_ne (fun hu => cl42 p7 p8 hu)
    let p10 := fun hu => cl103 hu p9
    let p11 := of_not_ne (fun hu => cl228 p6 hu p10)
    let p12 := fun hu => cl93 p11 hu
    let p13 := of_not_ne (fun hu => cl78 p3 p12 hu)
    let p14 := fun hu => cl199 hu p13
    let p15 := fun hu => cl87 p11 hu
    let p16 := fun hu => cl219 hu p14 p15
    let p17 := fun hu => cl177 hu a0
    cl220 p2 p16 p14 p17
  have cl231 : col 17 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl227 hu
    let p1 := fun hu => cl230 hu
    cl70 p0 p1 a0
  have cl233 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl184 a0 hu
    cl231 p0
  have cl234 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl190 a0 hu
    cl231 p0
  have cl235 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl202 hu a0
    cl231 p0
  have cl236 : col 10 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl209 hu
    let p1 := fun hu => cl234 hu
    cl42 p0 a0 p1
  have cl237 : col 18 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl215 hu
    let p1 := fun hu => cl235 hu
    cl74 p0 a0 p1
  have cl238 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl102 a0 hu
    cl236 p0
  have cl239 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl120 a0 hu
    cl237 p0
  have cl240 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl239 hu
    let p1 := fun hu => cl115 hu a0
    let p2 := of_not_ne (fun hu => cl10 hu p0 p1)
    let p3 := fun hu => cl110 p2 hu
    let p4 := fun hu => cl213 hu
    let p5 := fun hu => cl196 a0 hu
    let p6 := of_not_ne (fun hu => cl62 p4 hu p5)
    let p7 := fun hu => cl180 hu p6
    let p8 := fun hu => cl233 hu
    cl34 p3 p7 p8
  have cl241 : col 0 = 2 → False := fun a0 =>
    let p0 := fun hu => cl212 hu
    let p1 := fun hu => cl216 hu
    let p2 := fun hu => cl94 a0 hu
    let p3 := of_not_ne (fun hu => cl78 p1 hu p2)
    let p4 := fun hu => cl198 hu p3
    let p5 := fun hu => cl240 hu
    let p6 := of_not_ne (fun hu => cl54 hu p4 p5)
    let p7 := fun hu => cl125 hu p6
    let p8 := fun hu => cl88 a0 hu
    let p9 := of_not_ne (fun hu => cl14 p7 hu p8)
    let p10 := fun hu => cl129 p9 hu
    let p11 := fun hu => cl113 hu p6
    let p12 := fun hu => cl239 hu
    let p13 := of_not_ne (fun hu => cl10 p11 p12 hu)
    let p14 := fun hu => cl118 p13 hu
    cl58 p0 p10 p14
  have cl242 : col 20 = 0 → False := fun a0 =>
    let p0 := fun hu => cl210 hu
    let p1 := fun hu => cl95 hu a0
    let p2 := fun hu => cl241 hu
    let p3 := of_not_ne (fun hu => cl2 p1 hu p2)
    let p4 := fun hu => cl90 p3 hu
    let p5 := fun hu => cl107 hu a0
    let p6 := fun hu => cl238 hu
    let p7 := of_not_ne (fun hu => cl6 p5 p6 hu)
    let p8 := fun hu => cl106 p7 hu
    cl46 p0 p4 p8
  have cl243 : col 20 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl242 hu
    let p1 := fun hu => cl223 hu
    cl82 p0 a0 p1
  have cl244 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl96 a0 hu
    cl243 p0
  have cl246 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl192 a0 hu
    cl243 p0
  have cl247 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl226 hu a0
    cl243 p0
  have cl248 : col 0 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl244 hu
    let p1 := fun hu => cl241 hu
    cl2 a0 p0 p1
  have cl250 : col 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl211 hu
    let p1 := fun hu => cl246 hu
    cl50 p0 p1 a0
  have cl251 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl247 hu
    let p1 := fun hu => cl233 hu
    cl34 a0 p0 p1
  have cl252 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl86 hu a0
    cl248 p0
  have cl253 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl124 a0 hu
    cl250 p0
  have cl254 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl110 a0 hu
    cl251 p0
  have cl255 : col 3 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl252 hu
    let p1 := fun hu => cl253 hu
    cl14 p0 a0 p1
  have cl256 : col 2 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl254 hu
    let p1 := fun hu => cl239 hu
    cl10 p0 p1 a0
  have cl258 : col 14 = 1 → False := fun a0 =>
    let p0 := fun hu => cl129 hu a0
    cl255 p0
  have cl259 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl118 hu a0
    cl256 p0
  have cl261 : False := 
    let p0 := fun hu => cl212 hu
    let p1 := fun hu => cl258 hu
    let p2 := fun hu => cl259 hu
    cl58 p0 p1 p2
  exact cl261
