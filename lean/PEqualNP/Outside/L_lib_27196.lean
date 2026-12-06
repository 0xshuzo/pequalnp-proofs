import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27196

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

end PEqualNP.Outside.L_lib_27196

open PEqualNP.Outside.L_lib_27196 in
theorem PEqualNP.Outside.L_lib_27196 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 2), (0, 5), (0, 9), (0, 12), (0, 13), (0, 15), (0, 16), (0, 19), (1, 3), (1, 11), (2, 6), (2, 14), (3, 4), (3, 16), (3, 18), (4, 6), (4, 12), (4, 19), (5, 8), (5, 10), (6, 10), (6, 16), (7, 8), (7, 9), (7, 11), (7, 13), (8, 14), (8, 15), (9, 18), (10, 14), (10, 17), (10, 19), (11, 15), (11, 18), (12, 17), (12, 18), (13, 14), (13, 17)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 0) (col0 12) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 2), (0, 5), (0, 9), (0, 12), (0, 13), (0, 15), (0, 16), (0, 19), (1, 3), (1, 11), (2, 6), (2, 14), (3, 4), (3, 16), (3, 18), (4, 6), (4, 12), (4, 19), (5, 8), (5, 10), (6, 10), (6, 16), (7, 8), (7, 9), (7, 11), (7, 13), (8, 14), (8, 15), (9, 18), (10, 14), (10, 17), (10, 19), (11, 15), (11, 18), (12, 17), (12, 18), (13, 14), (13, 17)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 12) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 0 = 0 := perm_left (col0 0) (col0 12)
  have cv0 : col 12 = 1 := perm_right (col0 0) (col0 12) h_uv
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
  have e38 := (peel h).1
  have cl0 : col 0 ≠ 0 → False := fun h => h cu0
  have cl1 : col 12 ≠ 1 → False := fun h => h cv0
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 0 = 0 → col 1 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl85 : col 0 = 0 → col 2 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl88 : col 0 = 0 → col 5 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl91 : col 0 = 0 → col 9 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl97 : col 0 = 0 → col 13 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl100 : col 0 = 0 → col 15 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl103 : col 0 = 0 → col 16 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl106 : col 0 = 0 → col 19 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl110 : col 1 = 1 → col 3 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl111 : col 1 = 2 → col 3 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl113 : col 1 = 1 → col 11 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl114 : col 1 = 2 → col 11 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl116 : col 2 = 1 → col 6 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl117 : col 2 = 2 → col 6 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl119 : col 2 = 1 → col 14 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl120 : col 2 = 2 → col 14 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl121 : col 3 = 0 → col 4 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl123 : col 3 = 2 → col 4 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl125 : col 3 = 1 → col 16 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl126 : col 3 = 2 → col 16 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl127 : col 3 = 0 → col 18 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl129 : col 3 = 2 → col 18 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl130 : col 4 = 0 → col 6 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl132 : col 4 = 2 → col 6 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl134 : col 4 = 1 → col 12 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl138 : col 4 = 2 → col 19 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl140 : col 5 = 1 → col 8 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl141 : col 5 = 2 → col 8 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl143 : col 5 = 1 → col 10 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl144 : col 5 = 2 → col 10 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl145 : col 6 = 0 → col 10 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl146 : col 6 = 1 → col 10 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl147 : col 6 = 2 → col 10 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl149 : col 6 = 1 → col 16 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl150 : col 6 = 2 → col 16 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl151 : col 7 = 0 → col 8 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl153 : col 7 = 2 → col 8 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl155 : col 7 = 1 → col 9 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl157 : col 7 = 0 → col 11 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl158 : col 7 = 1 → col 11 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl159 : col 7 = 2 → col 11 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl161 : col 7 = 1 → col 13 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl162 : col 7 = 2 → col 13 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl163 : col 8 = 0 → col 14 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl164 : col 8 = 1 → col 14 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl165 : col 8 = 2 → col 14 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl167 : col 8 = 1 → col 15 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl168 : col 8 = 2 → col 15 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl171 : col 9 = 2 → col 18 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl172 : col 10 = 0 → col 14 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl174 : col 10 = 2 → col 14 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl175 : col 10 = 0 → col 17 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl179 : col 10 = 1 → col 19 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl180 : col 10 = 2 → col 19 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl182 : col 11 = 1 → col 15 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl183 : col 11 = 2 → col 15 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl184 : col 11 = 0 → col 18 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl186 : col 11 = 2 → col 18 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl188 : col 12 = 1 → col 17 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl191 : col 12 = 1 → col 18 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl194 : col 13 = 1 → col 14 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl195 : col 13 = 2 → col 14 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl198 : col 13 = 2 → col 17 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl203 : col 1 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl82 p0 a0
  have cl204 : col 2 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl85 p0 a0
  have cl205 : col 5 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl88 p0 a0
  have cl206 : col 9 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl91 p0 a0
  have cl207 : col 13 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl97 p0 a0
  have cl208 : col 15 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl100 p0 a0
  have cl209 : col 16 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl103 p0 a0
  have cl210 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl106 p0 a0
  have cl211 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl134 a0 p0
  have cl212 : col 17 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl188 p0 a0
  have cl213 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl191 p0 a0
  have cl214 : col 6 = 1 → col 10 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl207 hu
    let p1 := fun hu => cl146 a0 hu
    let p2 := of_not_ne (fun hu => cl42 hu p1 a1)
    let p3 := fun hu => cl172 p2 hu
    let p4 := fun hu => cl204 hu
    let p5 := fun hu => cl116 hu a0
    let p6 := of_not_ne (fun hu => cl10 p4 p5 hu)
    let p7 := fun hu => cl120 p6 hu
    let p8 := of_not_ne (fun hu => cl58 p3 hu p7)
    let p9 := fun hu => cl194 hu p8
    let p10 := fun hu => cl175 p2 hu
    let p11 := fun hu => cl212 hu
    let p12 := of_not_ne (fun hu => cl70 p10 p11 hu)
    let p13 := fun hu => cl198 hu p12
    cl54 p0 p9 p13
  have cl215 : col 8 = 2 → col 19 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl204 hu
    let p1 := fun hu => cl211 hu
    let p2 := fun hu => cl138 hu a1
    let p3 := of_not_ne (fun hu => cl18 hu p1 p2)
    let p4 := fun hu => cl130 p3 hu
    let p5 := fun hu => cl180 hu a1
    let p6 := fun hu => cl214 hu p5
    let p7 := of_not_ne (fun hu => cl26 p4 p6 hu)
    let p8 := fun hu => cl117 hu p7
    let p9 := of_not_ne (fun hu => cl10 p0 hu p8)
    let p10 := fun hu => cl205 hu
    let p11 := fun hu => cl141 hu a0
    let p12 := of_not_ne (fun hu => cl22 p10 hu p11)
    let p13 := fun hu => cl143 p12 hu
    let p14 := of_not_ne (fun hu => cl42 hu p13 p5)
    let p15 := fun hu => cl172 p14 hu
    let p16 := fun hu => cl165 a0 hu
    let p17 := of_not_ne (fun hu => cl58 p15 hu p16)
    cl119 p9 p17
  have cl216 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl207 hu
    let p1 := fun hu => cl208 hu
    let p2 := fun hu => cl213 hu
    let p3 := fun hu => cl211 hu
    let p4 := fun hu => cl138 hu a0
    let p5 := of_not_ne (fun hu => cl18 hu p3 p4)
    let p6 := fun hu => cl121 hu p5
    let p7 := fun hu => cl209 hu
    let p8 := fun hu => cl130 p5 hu
    let p9 := fun hu => cl180 hu a0
    let p10 := fun hu => cl214 hu p9
    let p11 := of_not_ne (fun hu => cl26 p8 p10 hu)
    let p12 := fun hu => cl150 p11 hu
    let p13 := of_not_ne (fun hu => cl66 p7 hu p12)
    let p14 := fun hu => cl125 hu p13
    let p15 := of_not_ne (fun hu => cl14 p6 p14 hu)
    let p16 := fun hu => cl129 p15 hu
    let p17 := of_not_ne (fun hu => cl74 hu p2 p16)
    let p18 := fun hu => cl184 hu p17
    let p19 := fun hu => cl203 hu
    let p20 := fun hu => cl111 hu p15
    let p21 := of_not_ne (fun hu => cl6 p19 hu p20)
    let p22 := fun hu => cl113 p21 hu
    let p23 := of_not_ne (fun hu => cl46 p18 p22 hu)
    let p24 := fun hu => cl183 p23 hu
    let p25 := of_not_ne (fun hu => cl62 p1 hu p24)
    let p26 := fun hu => cl167 hu p25
    let p27 := fun hu => cl215 hu a0
    let p28 := of_not_ne (fun hu => cl34 hu p26 p27)
    let p29 := fun hu => cl151 hu p28
    let p30 := fun hu => cl159 hu p23
    let p31 := of_not_ne (fun hu => cl30 p29 hu p30)
    let p32 := fun hu => cl161 p31 hu
    let p33 := fun hu => cl163 p28 hu
    let p34 := fun hu => cl204 hu
    let p35 := fun hu => cl117 hu p11
    let p36 := of_not_ne (fun hu => cl10 p34 hu p35)
    let p37 := fun hu => cl119 p36 hu
    let p38 := of_not_ne (fun hu => cl58 p33 p37 hu)
    let p39 := fun hu => cl195 hu p38
    cl54 p0 p32 p39
  have cl217 : col 19 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl210 hu
    let p1 := fun hu => cl216 hu
    cl78 p0 a0 p1
  have cl218 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl179 a0 hu
    cl217 p0
  have cl219 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl207 hu
    let p1 := fun hu => cl195 hu a0
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl161 hu p2
    let p4 := fun hu => cl213 hu
    let p5 := fun hu => cl211 hu
    let p6 := fun hu => cl218 hu
    let p7 := fun hu => cl174 hu a0
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl145 hu p8
    let p10 := fun hu => cl214 hu p7
    let p11 := of_not_ne (fun hu => cl26 p9 p10 hu)
    let p12 := fun hu => cl132 hu p11
    let p13 := of_not_ne (fun hu => cl18 hu p5 p12)
    let p14 := fun hu => cl121 hu p13
    let p15 := fun hu => cl209 hu
    let p16 := fun hu => cl150 p11 hu
    let p17 := of_not_ne (fun hu => cl66 p15 hu p16)
    let p18 := fun hu => cl125 hu p17
    let p19 := of_not_ne (fun hu => cl14 p14 p18 hu)
    let p20 := fun hu => cl129 p19 hu
    let p21 := of_not_ne (fun hu => cl74 hu p4 p20)
    let p22 := fun hu => cl184 hu p21
    let p23 := fun hu => cl203 hu
    let p24 := fun hu => cl111 hu p19
    let p25 := of_not_ne (fun hu => cl6 p23 hu p24)
    let p26 := fun hu => cl113 p25 hu
    let p27 := of_not_ne (fun hu => cl46 p22 p26 hu)
    let p28 := fun hu => cl159 hu p27
    let p29 := of_not_ne (fun hu => cl30 hu p3 p28)
    let p30 := fun hu => cl151 p29 hu
    let p31 := fun hu => cl208 hu
    let p32 := fun hu => cl183 p27 hu
    let p33 := of_not_ne (fun hu => cl62 p31 hu p32)
    let p34 := fun hu => cl167 hu p33
    let p35 := fun hu => cl165 hu a0
    cl34 p30 p34 p35
  have cl220 : col 3 = 2 → col 6 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl211 hu
    let p1 := fun hu => cl123 a0 hu
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl130 p2 hu
    let p4 := fun hu => cl209 hu
    let p5 := fun hu => cl126 a0 hu
    let p6 := of_not_ne (fun hu => cl66 p4 hu p5)
    let p7 := fun hu => cl149 hu p6
    cl26 p3 p7 a1
  have cl221 : col 18 = 2 → col 8 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl206 hu
    let p1 := fun hu => cl171 hu a0
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl155 hu p2
    let p4 := fun hu => cl153 hu a1
    let p5 := of_not_ne (fun hu => cl30 hu p3 p4)
    let p6 := fun hu => cl208 hu
    let p7 := fun hu => cl168 a1 hu
    let p8 := of_not_ne (fun hu => cl62 p6 hu p7)
    let p9 := fun hu => cl182 hu p8
    let p10 := fun hu => cl186 hu a0
    let p11 := of_not_ne (fun hu => cl46 hu p9 p10)
    cl157 p5 p11
  have cl222 : col 14 = 0 → False := fun a0 =>
    let p0 := fun hu => cl203 hu
    let p1 := fun hu => cl213 hu
    let p2 := fun hu => cl163 hu a0
    let p3 := fun hu => cl205 hu
    let p4 := fun hu => cl172 hu a0
    let p5 := fun hu => cl218 hu
    let p6 := of_not_ne (fun hu => cl42 p4 p5 hu)
    let p7 := fun hu => cl144 hu p6
    let p8 := of_not_ne (fun hu => cl22 p3 hu p7)
    let p9 := fun hu => cl140 p8 hu
    let p10 := of_not_ne (fun hu => cl34 p2 p9 hu)
    let p11 := fun hu => cl221 hu p10
    let p12 := of_not_ne (fun hu => cl74 hu p1 p11)
    let p13 := fun hu => cl127 hu p12
    let p14 := fun hu => cl147 hu p6
    let p15 := fun hu => cl220 hu p14
    let p16 := of_not_ne (fun hu => cl14 p13 hu p15)
    let p17 := fun hu => cl110 hu p16
    let p18 := fun hu => cl184 hu p12
    let p19 := fun hu => cl208 hu
    let p20 := fun hu => cl168 p10 hu
    let p21 := of_not_ne (fun hu => cl62 p19 hu p20)
    let p22 := fun hu => cl182 hu p21
    let p23 := of_not_ne (fun hu => cl46 p18 p22 hu)
    let p24 := fun hu => cl114 hu p23
    cl6 p0 p17 p24
  have cl223 : col 14 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl222 hu
    let p1 := fun hu => cl219 hu
    cl58 p0 a0 p1
  have cl224 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl119 a0 hu
    cl223 p0
  have cl225 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl164 a0 hu
    cl223 p0
  have cl226 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl194 a0 hu
    cl223 p0
  have cl227 : col 2 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl204 hu
    let p1 := fun hu => cl224 hu
    cl10 p0 p1 a0
  have cl228 : col 13 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl207 hu
    let p1 := fun hu => cl226 hu
    cl54 p0 p1 a0
  have cl229 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl117 hu a0
    cl227 p0
  have cl230 : col 7 = 2 → False := fun a0 =>
    let p0 := fun hu => cl162 a0 hu
    cl228 p0
  have cl232 : col 3 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl220 a0 hu)
    cl229 p0
  have cl238 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl203 hu
    let p1 := fun hu => cl213 hu
    let p2 := fun hu => cl221 hu a0
    let p3 := of_not_ne (fun hu => cl74 hu p1 p2)
    let p4 := fun hu => cl127 hu p3
    let p5 := fun hu => cl232 hu
    let p6 := of_not_ne (fun hu => cl14 p4 hu p5)
    let p7 := fun hu => cl110 hu p6
    let p8 := fun hu => cl184 hu p3
    let p9 := fun hu => cl208 hu
    let p10 := fun hu => cl168 a0 hu
    let p11 := of_not_ne (fun hu => cl62 p9 hu p10)
    let p12 := fun hu => cl182 hu p11
    let p13 := of_not_ne (fun hu => cl46 p8 p12 hu)
    let p14 := fun hu => cl114 hu p13
    cl6 p0 p7 p14
  have cl239 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl225 hu
    let p1 := fun hu => cl238 hu
    cl34 a0 p0 p1
  have cl240 : col 7 = 0 → False := fun a0 =>
    let p0 := fun hu => cl151 a0 hu
    cl239 p0
  have cl241 : col 7 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl240 hu
    let p1 := fun hu => cl230 hu
    cl30 p0 a0 p1
  have cl242 : col 9 = 1 → False := fun a0 =>
    let p0 := fun hu => cl155 hu a0
    cl241 p0
  have cl243 : col 11 = 1 → False := fun a0 =>
    let p0 := fun hu => cl158 hu a0
    cl241 p0
  have cl244 : col 9 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl206 hu
    let p1 := fun hu => cl242 hu
    cl38 p0 p1 a0
  have cl245 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl171 hu a0
    cl244 p0
  have cl246 : col 18 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl213 hu
    let p1 := fun hu => cl245 hu
    cl74 a0 p0 p1
  have cl247 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl127 a0 hu
    cl246 p0
  have cl248 : col 11 = 0 → False := fun a0 =>
    let p0 := fun hu => cl184 a0 hu
    cl246 p0
  have cl249 : col 3 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl247 hu
    let p1 := fun hu => cl232 hu
    cl14 p0 a0 p1
  have cl250 : col 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl248 hu
    let p1 := fun hu => cl243 hu
    cl46 p0 p1 a0
  have cl251 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl110 a0 hu
    cl249 p0
  have cl253 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl114 a0 hu
    cl250 p0
  have cl255 : False := 
    let p0 := fun hu => cl203 hu
    let p1 := fun hu => cl251 hu
    let p2 := fun hu => cl253 hu
    cl6 p0 p1 p2
  exact cl255
