import PEqualNP.Defs

namespace Row036
open Finset
theorem sum_perm_succ {n : ℕ} (g : Equiv.Perm (Fin (n + 1)) → ℂ) :
    ∑ σ, g σ = ∑ a : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
      g (Equiv.Perm.decomposeFin.symm (a, τ)) := by
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]

theorem sum_perm_four (z : Fin 4 × Fin 4 → ℂ) :
    ∑ σ : Equiv.Perm (Fin 4), ∏ i, z (σ i, i) =
      z (0, 0) * z (1, 1) * z (2, 2) * z (3, 3) +
      z (0, 0) * z (1, 1) * z (3, 2) * z (2, 3) +
      z (0, 0) * z (2, 1) * z (1, 2) * z (3, 3) +
      z (0, 0) * z (2, 1) * z (3, 2) * z (1, 3) +
      z (0, 0) * z (3, 1) * z (1, 2) * z (2, 3) +
      z (0, 0) * z (3, 1) * z (2, 2) * z (1, 3) +
      z (1, 0) * z (0, 1) * z (2, 2) * z (3, 3) +
      z (1, 0) * z (0, 1) * z (3, 2) * z (2, 3) +
      z (1, 0) * z (2, 1) * z (0, 2) * z (3, 3) +
      z (1, 0) * z (2, 1) * z (3, 2) * z (0, 3) +
      z (1, 0) * z (3, 1) * z (0, 2) * z (2, 3) +
      z (1, 0) * z (3, 1) * z (2, 2) * z (0, 3) +
      z (2, 0) * z (0, 1) * z (1, 2) * z (3, 3) +
      z (2, 0) * z (0, 1) * z (3, 2) * z (1, 3) +
      z (2, 0) * z (1, 1) * z (0, 2) * z (3, 3) +
      z (2, 0) * z (1, 1) * z (3, 2) * z (0, 3) +
      z (2, 0) * z (3, 1) * z (0, 2) * z (1, 3) +
      z (2, 0) * z (3, 1) * z (1, 2) * z (0, 3) +
      z (3, 0) * z (0, 1) * z (1, 2) * z (2, 3) +
      z (3, 0) * z (0, 1) * z (2, 2) * z (1, 3) +
      z (3, 0) * z (1, 1) * z (0, 2) * z (2, 3) +
      z (3, 0) * z (1, 1) * z (2, 2) * z (0, 3) +
      z (3, 0) * z (2, 1) * z (0, 2) * z (1, 3) +
      z (3, 0) * z (2, 1) * z (1, 2) * z (0, 3)
 := by
  rw [sum_perm_succ]
  simp only [sum_perm_succ (n := 2), sum_perm_succ (n := 1), sum_perm_succ (n := 0)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Fintype.sum_unique]
  simp (config := { decide := true }) [Equiv.swap_apply_def]
  ring

theorem eval_perm_four (z : Fin 4 × Fin 4 → ℂ) :
    MvPolynomial.eval z (PEqualNP.Gct.permPoly ℂ 4) =
      z (0, 0) * z (1, 1) * z (2, 2) * z (3, 3) +
      z (0, 0) * z (1, 1) * z (3, 2) * z (2, 3) +
      z (0, 0) * z (2, 1) * z (1, 2) * z (3, 3) +
      z (0, 0) * z (2, 1) * z (3, 2) * z (1, 3) +
      z (0, 0) * z (3, 1) * z (1, 2) * z (2, 3) +
      z (0, 0) * z (3, 1) * z (2, 2) * z (1, 3) +
      z (1, 0) * z (0, 1) * z (2, 2) * z (3, 3) +
      z (1, 0) * z (0, 1) * z (3, 2) * z (2, 3) +
      z (1, 0) * z (2, 1) * z (0, 2) * z (3, 3) +
      z (1, 0) * z (2, 1) * z (3, 2) * z (0, 3) +
      z (1, 0) * z (3, 1) * z (0, 2) * z (2, 3) +
      z (1, 0) * z (3, 1) * z (2, 2) * z (0, 3) +
      z (2, 0) * z (0, 1) * z (1, 2) * z (3, 3) +
      z (2, 0) * z (0, 1) * z (3, 2) * z (1, 3) +
      z (2, 0) * z (1, 1) * z (0, 2) * z (3, 3) +
      z (2, 0) * z (1, 1) * z (3, 2) * z (0, 3) +
      z (2, 0) * z (3, 1) * z (0, 2) * z (1, 3) +
      z (2, 0) * z (3, 1) * z (1, 2) * z (0, 3) +
      z (3, 0) * z (0, 1) * z (1, 2) * z (2, 3) +
      z (3, 0) * z (0, 1) * z (2, 2) * z (1, 3) +
      z (3, 0) * z (1, 1) * z (0, 2) * z (2, 3) +
      z (3, 0) * z (1, 1) * z (2, 2) * z (0, 3) +
      z (3, 0) * z (2, 1) * z (0, 2) * z (1, 3) +
      z (3, 0) * z (2, 1) * z (1, 2) * z (0, 3)
 := by
  rw [← sum_perm_four]
  simp [PEqualNP.Gct.permPoly, Matrix.permanent, Matrix.mvPolynomialX_apply]

noncomputable section
abbrev E := Fin 4 × Fin 4 → ℂ
def base : E := fun p => ![![-2, -1, -1, 1], ![-1, 1, -2, 2], ![2, -1, 1, 2], ![-1, -1, -2, -1]] p.1 p.2

abbrev R := Fin 4 → ℂ
abbrev P (m : E) := MvPolynomial.eval m (PEqualNP.Gct.permPoly ℂ 4)
def upd (m : E) (i : Fin 4) (u : R) : E := fun p => if p.1=i then u p.2 else m p
def inside (U : Fin 4 → Submodule ℂ R) (m : E) := ∀ i,(fun j=>m (i,j))∈U i
theorem upd_in {U : Fin 4 → Submodule ℂ R} {m : E} (ok : inside U m)
    (i : Fin 4) (u : R) (hu : u∈U i) : inside U (upd m i u) := by
  intro k
  by_cases h : k=i
  · subst k; simpa [upd] using hu
  · simpa [upd,h] using ok k
private theorem line_dir (U : Submodule ℂ R) (big : 2≤Module.finrank ℂ U) :
    ∃ u∈U,u 0=0 ∧ u≠0 := by
  let e : U →ₗ[ℂ] ℂ := (LinearMap.proj (R:=ℂ) 0).comp U.subtype
  have hn : LinearMap.ker e ≠ ⊥ := by
    intro h
    have d := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp at d
    omega
  obtain ⟨u,hm,hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨u,u.2,hm,?_⟩
  intro eq
  exact hnz (Subtype.ext eq)
def row0 (x y : ℂ) : R := ![0 * x + 0 * y, (-4) * x + 0 * y, 0 * x + (-4) * y, (-3) * x + 5 * y]
private theorem frame0 (U : Fin 4 → Submodule ℂ R) (yb : inside U base)
    (h : ∀ m,inside U m → P m=0) (big : 2≤Module.finrank ℂ (U 0)) :
    ∃ a b : ℂ,row0 a b∈U 0 ∧ (a≠0 ∨ b≠0) := by
  obtain ⟨u,hu,h0,nz⟩ := line_dir (U 0) big
  have he := h _ (upd_in yb 0 u hu)
  simp [P,eval_perm_four,upd,base,h0] at he
  let a : ℂ := u 1 / (-4)
  let b : ℂ := u 2 / (-4)
  have eq : row0 a b=u := by
    funext j
    fin_cases j <;> simp [row0,a,b,h0] <;> first | (solve | ring) | linear_combination he / 4 | linear_combination he / (-4)
  refine ⟨a,b,by rw [eq];exact hu,?_⟩
  by_contra! zeros
  apply nz
  rw [←eq,zeros.1,zeros.2]
  funext j
  fin_cases j <;> norm_num [row0]
def row1 (x y : ℂ) : R := ![0 * x + 0 * y, 4 * x + 0 * y, 0 * x + 4 * y, (-9) * x + (-5) * y]
private theorem frame1 (U : Fin 4 → Submodule ℂ R) (yb : inside U base)
    (h : ∀ m,inside U m → P m=0) (big : 2≤Module.finrank ℂ (U 1)) :
    ∃ a b : ℂ,row1 a b∈U 1 ∧ (a≠0 ∨ b≠0) := by
  obtain ⟨u,hu,h0,nz⟩ := line_dir (U 1) big
  have he := h _ (upd_in yb 1 u hu)
  simp [P,eval_perm_four,upd,base,h0] at he
  let a : ℂ := u 1 / 4
  let b : ℂ := u 2 / 4
  have eq : row1 a b=u := by
    funext j
    fin_cases j <;> simp [row1,a,b,h0] <;> first | (solve | ring) | linear_combination he / (-4) | linear_combination he / 4
  refine ⟨a,b,by rw [eq];exact hu,?_⟩
  by_contra! zeros
  apply nz
  rw [←eq,zeros.1,zeros.2]
  funext j
  fin_cases j <;> norm_num [row1]
def row2 (x y : ℂ) : R := ![0 * x + 0 * y, (-4) * x + 0 * y, 0 * x + (-4) * y, (-9) * x + (-7) * y]
private theorem frame2 (U : Fin 4 → Submodule ℂ R) (yb : inside U base)
    (h : ∀ m,inside U m → P m=0) (big : 2≤Module.finrank ℂ (U 2)) :
    ∃ a b : ℂ,row2 a b∈U 2 ∧ (a≠0 ∨ b≠0) := by
  obtain ⟨u,hu,h0,nz⟩ := line_dir (U 2) big
  have he := h _ (upd_in yb 2 u hu)
  simp [P,eval_perm_four,upd,base,h0] at he
  let a : ℂ := u 1 / (-4)
  let b : ℂ := u 2 / (-4)
  have eq : row2 a b=u := by
    funext j
    fin_cases j <;> simp [row2,a,b,h0] <;> first | (solve | ring) | linear_combination he / 4 | linear_combination he / (-4)
  refine ⟨a,b,by rw [eq];exact hu,?_⟩
  by_contra! zeros
  apply nz
  rw [←eq,zeros.1,zeros.2]
  funext j
  fin_cases j <;> norm_num [row2]
def row3 (x y : ℂ) : R := ![0 * x + 0 * y, (-4) * x + 0 * y, 0 * x + (-4) * y, 3 * x + (-1) * y]
private theorem frame3 (U : Fin 4 → Submodule ℂ R) (yb : inside U base)
    (h : ∀ m,inside U m → P m=0) (big : 2≤Module.finrank ℂ (U 3)) :
    ∃ a b : ℂ,row3 a b∈U 3 ∧ (a≠0 ∨ b≠0) := by
  obtain ⟨u,hu,h0,nz⟩ := line_dir (U 3) big
  have he := h _ (upd_in yb 3 u hu)
  simp [P,eval_perm_four,upd,base,h0] at he
  let a : ℂ := u 1 / (-4)
  let b : ℂ := u 2 / (-4)
  have eq : row3 a b=u := by
    funext j
    fin_cases j <;> simp [row3,a,b,h0] <;> first | (solve | ring) | linear_combination he / 4 | linear_combination he / (-4)
  refine ⟨a,b,by rw [eq];exact hu,?_⟩
  by_contra! zeros
  apply nz
  rw [←eq,zeros.1,zeros.2]
  funext j
  fin_cases j <;> norm_num [row3]
private theorem no012 (a b c d e f : ℂ) (ab : a≠0 ∨ b≠0) (cd : c≠0 ∨ d≠0) (ef : e≠0 ∨ f≠0)
    (h0 : (-15) * a * c + (-3) * a * d + (-9) * b * c + (-5) * b * d=0)
    (h1 : 2 * a * e + a * f + (-1) * b * e=0)
    (h2 : (-2) * c * f + (-1) * d * e + (-1) * d * f=0)
    (h3 : 3 * a * c * f + (-6) * a * d * e + (-1) * a * d * f + (-1) * b * c * f + 5 * b * d * e=0) : False := by
  have zace : (a*c*e)^2=0 := by
    linear_combination (((-232320) * a * c * e^2 + 46464 * a * d * e^2 + 46464 * a * d * f^2 + 63360 * b * c * e^2 + (-17280) * b * c * e * f + 10368 * b * c * f^2 + (-2432) * b * d * e^2 + 123905 * b * d * e * f + 33409 * b * d * f^2) * h0 + (69696 * a * d^2 * e + (-209088) * a * d^2 * f + (-570240) * b * c^2 * e + 155520 * b * c^2 * f + (-294912) * b * c * d * e + 1806186 * b * c * d * f + (-1363365) * b * d^2 * e + 830995 * b * d^2 * f) * h1 + ((-348480) * a^2 * d * f + 470223 * a * b * d * f + (-46656) * b^2 * c * f + (-1142350) * b^2 * d * e + (-167045) * b^2 * d * f) * h2 + ((-503575) * b * d * e + 28225 * b * d * f) * h3) / 3484800
  have zacf : (a*c*f)^2=0 := by
    linear_combination (((-640) * a * c * f^2 + 640 * a * d * f^2 + 384 * b * c * f^2 + 1107 * b * d * e * f + 467 * b * d * f^2) * h0 + ((-1920) * a * d^2 * f + 15390 * b * c * d * f + (-14175) * b * d^2 * e + 7625 * b * d^2 * f) * h1 + ((-3840) * a^2 * d * f + 2749 * a * b * d * f + (-1728) * b^2 * c * f + (-9450) * b^2 * d * e + (-2335) * b^2 * d * f) * h2 + ((-4725) * b * d * e + 275 * b * d * f) * h3) / 9600
  have zade : (a*d*e)^2=0 := by
    linear_combination ((128 * a * d * f^2 + 235 * b * d * e * f + 59 * b * d * f^2) * h0 + (192 * a * d^2 * e + (-576) * a * d^2 * f + 3342 * b * c * d * f + (-3063) * b * d^2 * e + 1617 * b * d^2 * f) * h1 + ((-960) * a^2 * d * f + 741 * a * b * d * f + (-2202) * b^2 * d * e + (-295) * b^2 * d * f) * h2 + ((-1053) * b * d * e + 59 * b * d * f) * h3) / 384
  have zadf : (a*d*f)^2=0 := by
    linear_combination ((512 * a * d * f^2 + 763 * b * d * e * f + 203 * b * d * f^2) * h0 + ((-1920) * a * d^2 * f + 11118 * b * c * d * f + (-10791) * b * d^2 * e + 5409 * b * d^2 * f) * h1 + ((-3840) * a^2 * d * f + 2037 * a * b * d * f + (-7194) * b^2 * d * e + (-1015) * b^2 * d * f) * h2 + ((-3597) * b * d * e + 203 * b * d * f) * h3) / 384
  have zbce : (b*c*e)^2=0 := by
    linear_combination (((-8448) * b * c * e^2 + (-1920) * b * c * e * f + 1152 * b * c * f^2 + 3328 * b * d * e^2 + 4097 * b * d * e * f + 769 * b * d * f^2) * h0 + ((-63360) * b * c^2 * e + 17280 * b * c^2 * f + 12288 * b * c * d * e + 21930 * b * c * d * f + 4539 * b * d^2 * e + 6259 * b * d^2 * f) * h1 + (3759 * a * b * d * f + (-5184) * b^2 * c * f + (-21934) * b^2 * d * e + (-3845) * b^2 * d * f) * h2 + ((-151) * b * d * e + 193 * b * d * f) * h3) / 139392
  have zbcf : (b*c*f)^2=0 := by
    linear_combination (((-15) * b * d * e * f + (-15) * b * d * f^2) * h0 + ((-246) * b * c * d * f + 267 * b * d^2 * e + 67 * b * d^2 * f) * h1 + (63 * a * b * d * f + (-64) * b^2 * c * f + 178 * b^2 * d * e + 75 * b^2 * d * f) * h2 + (89 * b * d * e + 49 * b * d * f) * h3) / 128
  have zbde : (b*d*e)^2=0 := by
    linear_combination ((17 * b * d * e * f + b * d * f^2) * h0 + (138 * b * c * d * f + (-21) * b * d^2 * e + 67 * b * d^2 * f) * h1 + (63 * a * b * d * f + (-142) * b^2 * d * e + (-5) * b^2 * d * f) * h2 + ((-7) * b * d * e + b * d * f) * h3) / 128
  have zbdf : (b*d*f)^2=0 := by
    linear_combination (((-63) * b * d * e * f + (-79) * b * d * f^2) * h0 + ((-918) * b * c * d * f + 891 * b * d^2 * e + 339 * b * d^2 * f) * h1 + (399 * a * b * d * f + 594 * b^2 * d * e + 267 * b^2 * d * f) * h2 + (297 * b * d * e + 177 * b * d * f) * h3) / 128
  rcases ab with ha|hb <;> rcases cd with hc|hd <;> rcases ef with he|hf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hc) he)) zace
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hc) hf)) zacf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hd) he)) zade
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hd) hf)) zadf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hc) he)) zbce
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hc) hf)) zbcf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hd) he)) zbde
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hd) hf)) zbdf
theorem exclude012 (U : Fin 4 → Submodule ℂ R) (yb : inside U base) (flat : ∀ m,inside U m → P m=0)
    (hi : 2≤Module.finrank ℂ (U 0)) (hj : 2≤Module.finrank ℂ (U 1)) (hk : 2≤Module.finrank ℂ (U 2)) : False := by
  obtain ⟨a,b,mi,ni⟩:=frame0 U yb flat hi
  obtain ⟨c,d,mj,nj⟩:=frame1 U yb flat hj
  obtain ⟨e,f,mk,nk⟩:=frame2 U yb flat hk
  apply no012 a b c d e f ni nj nk
  · have h:=flat _ (upd_in (upd_in yb 0 (row0 a b) mi) 1 (row1 c d) mj)
    simp [P,eval_perm_four,upd,base,row0,row1] at h
    linear_combination h / 8
  · have h:=flat _ (upd_in (upd_in yb 0 (row0 a b) mi) 2 (row2 e f) mk)
    simp [P,eval_perm_four,upd,base,row0,row2] at h
    linear_combination h / 96
  · have h:=flat _ (upd_in (upd_in yb 1 (row1 c d) mj) 2 (row2 e f) mk)
    simp [P,eval_perm_four,upd,base,row1,row2] at h
    linear_combination h / 24
  · have h:=flat _ (upd_in (upd_in (upd_in yb 0 (row0 a b) mi) 1 (row1 c d) mj) 2 (row2 e f) mk)
    simp [P,eval_perm_four,upd,base,row0,row1,row2] at h
    linear_combination h / 32
private theorem no013 (a b c d e f : ℂ) (ab : a≠0 ∨ b≠0) (cd : c≠0 ∨ d≠0) (ef : e≠0 ∨ f≠0)
    (h0 : (-15) * a * c + (-3) * a * d + (-9) * b * c + (-5) * b * d=0)
    (h1 : a * f + 2 * b * e + (-1) * b * f=0)
    (h2 : (-4) * c * e + c * f + (-1) * d * e=0)
    (h3 : (-3) * a * c * f + (-2) * a * d * f + (-6) * b * c * e + (-2) * b * c * f + (-5) * b * d * e=0) : False := by
  have zace : (a*c*e)^2=0 := by
    linear_combination (((-13200) * a * c * e^2 + 13200 * a * d * e^2 + (-2640) * a * d * e * f + 7920 * b * c * e^2 + 2376 * b * c * e * f + (-864) * b * c * f^2 + 83600 * b * d * e^2 + 93754 * b * d * e * f + (-66625) * b * d * f^2) * h0 + ((-7920) * a * d^2 * e + 35640 * b * c^2 * e + (-12960) * b * c^2 * f + 39693 * b * c * d * e + (-202467) * b * c * d * f + (-861608) * b * d^2 * e + 333125 * b * d^2 * f) * h1 + ((-39600) * a^2 * d * e + (-332640) * a * b * d * e + (-20736) * b^2 * c * f + 663159 * b^2 * d * e + (-273412) * b^2 * d * f) * h2 + ((-560875) * b * d * e + 266500 * b * d * f) * h3) / 198000
  have zacf : (a*c*f)^2=0 := by
    linear_combination (((-880) * a * c * f^2 + 176 * a * d * f^2 + 240 * b * c * f^2 + 1742 * b * d * e * f + (-751) * b * d * f^2) * h0 + (528 * a * d^2 * f + (-4320) * b * c^2 * f + 11955 * b * c * d * e + (-6461) * b * c * d * f + (-5280) * b * d^2 * e + 3755 * b * d^2 * f) * h1 + ((-2160) * b^2 * c * f + 13065 * b^2 * d * e + (-7420) * b^2 * d * f) * h2 + ((-4725) * b * d * e + 2300 * b * d * f) * h3) / 13200
  have zade : (a*d*e)^2=0 := by
    linear_combination ((192 * a * d * e^2 + (-48) * a * d * e * f + 1088 * b * d * e^2 + 1294 * b * d * e * f + (-919) * b * d * f^2) * h0 + ((-144) * a * d^2 * e + 267 * b * c * d * e + (-2757) * b * c * d * f + (-11984) * b * d^2 * e + 4595 * b * d^2 * f) * h1 + ((-720) * a^2 * d * e + (-4512) * a * b * d * e + 9297 * b^2 * d * e + (-3676) * b^2 * d * f) * h2 + ((-7741) * b * d * e + 3676 * b * d * f) * h3) / 144
  have zadf : (a*d*f)^2=0 := by
    linear_combination ((30 * b * d * e * f + (-15) * b * d * f^2) * h0 + (16 * a * d^2 * f + 123 * b * c * d * e + (-69) * b * c * d * f + (-160) * b * d^2 * e + 75 * b * d^2 * f) * h1 + (225 * b^2 * d * e + (-100) * b^2 * d * f) * h2 + ((-109) * b * d * e + 52 * b * d * f) * h3) / 16
  have zbce : (b*c*e)^2=0 := by
    linear_combination ((88 * b * c * e * f + (-32) * b * c * f^2 + (-178) * b * d * e * f + (-235) * b * d * f^2) * h0 + (1320 * b * c^2 * e + (-480) * b * c^2 * f + (-2001) * b * c * d * e + (-801) * b * c * d * f + (-264) * b * d^2 * e + 1175 * b * d^2 * f) * h1 + ((-768) * b^2 * c * f + (-1203) * b^2 * d * e + (-1196) * b^2 * d * f) * h2 + (135 * b * d * e + 940 * b * d * f) * h3) / 2640
  have zbcf : (b*c*f)^2=0 := by
    linear_combination (((-32) * b * c * f^2 + (-178) * b * d * e * f + (-191) * b * d * f^2) * h0 + ((-480) * b * c^2 * f + (-1869) * b * c * d * e + (-669) * b * c * d * f + 955 * b * d^2 * f) * h1 + ((-240) * b^2 * c * f + (-1335) * b^2 * d * e + (-1020) * b^2 * d * f) * h2 + (267 * b * d * e + 764 * b * d * f) * h3) / 528
  have zbde : (b*d*e)^2=0 := by
    linear_combination (((-2) * b * d * e * f + (-7) * b * d * f^2) * h0 + ((-69) * b * c * d * e + (-21) * b * c * d * f + (-32) * b * d^2 * e + 35 * b * d^2 * f) * h1 + ((-15) * b^2 * d * e + (-28) * b^2 * d * f) * h2 + ((-13) * b * d * e + 28 * b * d * f) * h3) / 16
  have zbdf : (b*d*f)^2=0 := by
    linear_combination (((-18) * b * d * e * f + (-23) * b * d * f^2) * h0 + ((-189) * b * c * d * e + (-93) * b * c * d * f + 99 * b * d^2 * f) * h1 + ((-135) * b^2 * d * e + (-132) * b^2 * d * f) * h2 + (27 * b * d * e + 84 * b * d * f) * h3) / 16
  rcases ab with ha|hb <;> rcases cd with hc|hd <;> rcases ef with he|hf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hc) he)) zace
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hc) hf)) zacf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hd) he)) zade
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hd) hf)) zadf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hc) he)) zbce
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hc) hf)) zbcf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hd) he)) zbde
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hd) hf)) zbdf
theorem exclude013 (U : Fin 4 → Submodule ℂ R) (yb : inside U base) (flat : ∀ m,inside U m → P m=0)
    (hi : 2≤Module.finrank ℂ (U 0)) (hj : 2≤Module.finrank ℂ (U 1)) (hk : 2≤Module.finrank ℂ (U 3)) : False := by
  obtain ⟨a,b,mi,ni⟩:=frame0 U yb flat hi
  obtain ⟨c,d,mj,nj⟩:=frame1 U yb flat hj
  obtain ⟨e,f,mk,nk⟩:=frame3 U yb flat hk
  apply no013 a b c d e f ni nj nk
  · have h:=flat _ (upd_in (upd_in yb 0 (row0 a b) mi) 1 (row1 c d) mj)
    simp [P,eval_perm_four,upd,base,row0,row1] at h
    linear_combination h / 8
  · have h:=flat _ (upd_in (upd_in yb 0 (row0 a b) mi) 3 (row3 e f) mk)
    simp [P,eval_perm_four,upd,base,row0,row3] at h
    linear_combination h / 48
  · have h:=flat _ (upd_in (upd_in yb 1 (row1 c d) mj) 3 (row3 e f) mk)
    simp [P,eval_perm_four,upd,base,row1,row3] at h
    linear_combination h / 48
  · have h:=flat _ (upd_in (upd_in (upd_in yb 0 (row0 a b) mi) 1 (row1 c d) mj) 3 (row3 e f) mk)
    simp [P,eval_perm_four,upd,base,row0,row1,row3] at h
    linear_combination h / 64
private theorem no023 (a b c d e f : ℂ) (ab : a≠0 ∨ b≠0) (cd : c≠0 ∨ d≠0) (ef : e≠0 ∨ f≠0)
    (h0 : 2 * a * c + a * d + (-1) * b * c=0)
    (h1 : a * f + 2 * b * e + (-1) * b * f=0)
    (h2 : 15 * c * e + (-12) * c * f + 9 * d * e + (-4) * d * f=0)
    (h3 : 6 * a * c * f + 4 * a * d * f + 3 * b * c * e + (-2) * b * c * f + b * d * e=0) : False := by
  have zace : (a*c*e)^2=0 := by
    linear_combination ((3168 * a * c * e^2 + (-9504) * a * d * e^2 + 6336 * a * d * e * f + 1584 * b * c * e^2 + (-396) * b * c * e * f + (-144) * b * c * f^2 + (-54384) * b * d * e^2 + 116880 * b * d * e * f + (-47360) * b * d * f^2) * h0 + ((-2112) * a * d^2 * e + 792 * b * c^2 * e + 288 * b * c^2 * f + 582 * b * c * d * e + 23896 * b * c * d * f + 6700 * b * d^2 * e + 48 * b * d^2 * f) * h1 + (1056 * a^2 * d * e + 6512 * a * b * d * e + (-12) * b^2 * c * f + 1279 * b^2 * d * e + (-12) * b^2 * d * f) * h2 + ((-24911) * b * d * e + 11828 * b * d * f) * h3) / 6336
  have zacf : (a*c*f)^2=0 := by
    linear_combination ((1056 * a * c * f^2 + (-528) * a * d * f^2 + 288 * b * c * f^2 + 1068 * b * d * e * f + (-672) * b * d * f^2) * h0 + (528 * a * d^2 * f + 480 * b * c^2 * f + 4182 * b * c * d * e + (-2472) * b * c * d * f + 2088 * b * d^2 * e + (-800) * b * d^2 * f) * h1 + ((-64) * b^2 * c * f + (-347) * b^2 * d * e + 200 * b^2 * d * f) * h2 + ((-1053) * b * d * e + 500 * b * d * f) * h3) / 2112
  have zade : (a*d*e)^2=0 := by
    linear_combination (((-2880) * a * d * e^2 + 2304 * a * d * e * f + (-16320) * b * d * e^2 + 36012 * b * d * e * f + (-14704) * b * d * f^2) * h0 + ((-768) * a * d^2 * e + 534 * b * c * d * e + 7352 * b * c * d * f + 2120 * b * d^2 * e) * h1 + (384 * a^2 * d * e + 1984 * a * b * d * e + 389 * b^2 * d * e) * h2 + ((-7741) * b * d * e + 3676 * b * d * f) * h3) / 576
  have zadf : (a*d*f)^2=0 := by
    linear_combination ((204 * b * d * e * f + (-112) * b * d * f^2) * h0 + (64 * a * d^2 * f + 246 * b * c * d * e + (-88) * b * c * d * f + 104 * b * d^2 * e + (-32) * b * d^2 * f) * h1 + ((-11) * b^2 * d * e + 8 * b^2 * d * f) * h2 + ((-109) * b * d * e + 52 * b * d * f) * h3) / 64
  have zbce : (b*c*e)^2=0 := by
    linear_combination (((-528) * b * c * e * f + (-192) * b * c * f^2 + 828 * b * d * e * f + (-432) * b * d * f^2) * h0 + (1056 * b * c^2 * e + 384 * b * c^2 * f + 6 * b * c * d * e + 504 * b * c * d * f + (-72) * b * d^2 * e + 64 * b * d^2 * f) * h1 + ((-16) * b^2 * c * f + 37 * b^2 * d * e + (-16) * b^2 * d * f) * h2 + ((-189) * b * d * e + 92 * b * d * f) * h3) / 2112
  have zbcf : (b*c*f)^2=0 := by
    linear_combination (((-960) * b * c * f^2 + (-84) * b * d * e * f + (-48) * b * d * f^2) * h0 + (1920 * b * c^2 * f + 294 * b * c * d * e + 936 * b * c * d * f + 168 * b * d^2 * e + (-32) * b * d^2 * f) * h1 + ((-256) * b^2 * c * f + (-35) * b^2 * d * e + 8 * b^2 * d * f) * h2 + ((-21) * b * d * e + 20 * b * d * f) * h3) / 2112
  have zbde : (b*d*e)^2=0 := by
    linear_combination ((108 * b * d * e * f + (-112) * b * d * f^2) * h0 + ((-138) * b * c * d * e + 56 * b * c * d * f + (-56) * b * d^2 * e) * h1 + (21 * b^2 * d * e) * h2 + ((-13) * b * d * e + 28 * b * d * f) * h3) / 64
  have zbdf : (b*d*f)^2=0 := by
    linear_combination ((108 * b * d * e * f + (-240) * b * d * f^2) * h0 + ((-378) * b * c * d * e + (-24) * b * c * d * f + (-216) * b * d^2 * e + (-96) * b * d^2 * f) * h1 + (45 * b^2 * d * e + 8 * b^2 * d * f) * h2 + (27 * b * d * e + 84 * b * d * f) * h3) / 64
  rcases ab with ha|hb <;> rcases cd with hc|hd <;> rcases ef with he|hf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hc) he)) zace
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hc) hf)) zacf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hd) he)) zade
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hd) hf)) zadf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hc) he)) zbce
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hc) hf)) zbcf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hd) he)) zbde
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hd) hf)) zbdf
theorem exclude023 (U : Fin 4 → Submodule ℂ R) (yb : inside U base) (flat : ∀ m,inside U m → P m=0)
    (hi : 2≤Module.finrank ℂ (U 0)) (hj : 2≤Module.finrank ℂ (U 2)) (hk : 2≤Module.finrank ℂ (U 3)) : False := by
  obtain ⟨a,b,mi,ni⟩:=frame0 U yb flat hi
  obtain ⟨c,d,mj,nj⟩:=frame2 U yb flat hj
  obtain ⟨e,f,mk,nk⟩:=frame3 U yb flat hk
  apply no023 a b c d e f ni nj nk
  · have h:=flat _ (upd_in (upd_in yb 0 (row0 a b) mi) 2 (row2 c d) mj)
    simp [P,eval_perm_four,upd,base,row0,row2] at h
    linear_combination h / 96
  · have h:=flat _ (upd_in (upd_in yb 0 (row0 a b) mi) 3 (row3 e f) mk)
    simp [P,eval_perm_four,upd,base,row0,row3] at h
    linear_combination h / 48
  · have h:=flat _ (upd_in (upd_in yb 2 (row2 c d) mj) 3 (row3 e f) mk)
    simp [P,eval_perm_four,upd,base,row2,row3] at h
    linear_combination h / 8
  · have h:=flat _ (upd_in (upd_in (upd_in yb 0 (row0 a b) mi) 2 (row2 c d) mj) 3 (row3 e f) mk)
    simp [P,eval_perm_four,upd,base,row0,row2,row3] at h
    linear_combination h / 32
private theorem no123 (a b c d e f : ℂ) (ab : a≠0 ∨ b≠0) (cd : c≠0 ∨ d≠0) (ef : e≠0 ∨ f≠0)
    (h0 : (-2) * a * d + (-1) * b * c + (-1) * b * d=0)
    (h1 : (-4) * a * e + a * f + (-1) * b * e=0)
    (h2 : 15 * c * e + (-12) * c * f + 9 * d * e + (-4) * d * f=0)
    (h3 : 6 * a * d * e + (-4) * a * d * f + (-3) * b * c * e + 2 * b * c * f + (-1) * b * d * e=0) : False := by
  have zace : (a*c*e)^2=0 := by
    linear_combination (((-78408) * a * c * e * f + 34848 * a * c * f^2 + (-143748) * b * c * e^2 + (-193461) * b * c * e * f + 41988 * b * c * f^2 + 132288 * b * d * e^2 + (-58695) * b * d * e * f + (-9028) * b * d * f^2) * h0 + ((-574992) * a * c^2 * e + (-209088) * a * c^2 * f + 143748 * b * c^2 * e + 140976 * b * c^2 * f + 71874 * b * c * d * e + 154200 * b * c * d * f + (-130206) * b * d^2 * e + 74040 * b * d^2 * f) * h1 + ((-17424) * a^2 * c * f + 8844 * a * b * c * f + (-3499) * b^2 * c * f + (-4514) * b^2 * d * e + 2257 * b^2 * d * f) * h2 + ((-42708) * b * d * e + 23024 * b * d * f) * h3) / 2299968
  have zacf : (a*c*f)^2=0 := by
    linear_combination (((-313632) * a * c * e * f + 139392 * a * c * f^2 + (-155688) * b * c * e * f + 7968 * b * c * f^2 + (-3171) * b * d * e^2 + (-12525) * b * d * e * f + (-604) * b * d * f^2) * h0 + ((-261360) * a * c^2 * f + 145728 * b * c^2 * f + 157440 * b * c * d * f + 906 * b * d^2 * e + 11832 * b * d^2 * f) * h1 + ((-69696) * a^2 * c * f + 528 * a * b * c * f + (-664) * b^2 * c * f + (-302) * b^2 * d * e + 151 * b^2 * d * f) * h2 + ((-453) * b * d * e + 3260 * b * d * f) * h3) / 574992
  have zade : (a*d*e)^2=0 := by
    linear_combination (((-264) * a * d * e^2 + (-15) * b * c * e * f + 12 * b * c * f^2 + 453 * b * d * e^2 + (-318) * b * d * e * f + (-184) * b * d * f^2) * h0 + (66 * b * c * d * e + 24 * b * c * d * f + (-120) * b * d^2 * e + 384 * b * d^2 * f) * h1 + ((-1) * b^2 * c * f + 40 * b^2 * d * e + 46 * b^2 * d * f) * h2 + (27 * b * d * e + 188 * b * d * f) * h3) / 528
  have zadf : (a*d*f)^2=0 := by
    linear_combination (((-264) * a * d * f^2 + (-240) * b * c * e * f + 192 * b * c * f^2 + 1869 * b * d * e^2 + (-1293) * b * d * e * f + (-700) * b * d * f^2) * h0 + (120 * b * c * d * f + (-534) * b * d^2 * e + 1392 * b * d^2 * f) * h1 + ((-16) * b^2 * c * f + 178 * b^2 * d * e + 175 * b^2 * d * f) * h2 + (267 * b * d * e + 764 * b * d * f) * h3) / 528
  have zbce : (b*c*e)^2=0 := by
    linear_combination (((-528) * b * c * e^2 + (-60) * b * c * e * f + 48 * b * c * f^2 + 261 * b * d * e^2 + 15 * b * d * e * f + (-76) * b * d * f^2) * h0 + (264 * b * c * d * e + 96 * b * c * d * f + (-414) * b * d^2 * e + 216 * b * d^2 * f) * h1 + ((-4) * b^2 * c * f + (-38) * b^2 * d * e + 19 * b^2 * d * f) * h2 + ((-189) * b * d * e + 92 * b * d * f) * h3) / 528
  have zbcf : (b*c*f)^2=0 := by
    linear_combination (((-960) * b * c * e * f + 240 * b * c * f^2 + (-147) * b * d * e^2 + 75 * b * d * e * f + (-28) * b * d * f^2) * h0 + (480 * b * c * d * f + 42 * b * d^2 * e + 24 * b * d^2 * f) * h1 + ((-64) * b^2 * c * f + (-14) * b^2 * d * e + 7 * b^2 * d * f) * h2 + ((-21) * b * d * e + 20 * b * d * f) * h3) / 528
  have zbde : (b*d*e)^2=0 := by
    linear_combination ((69 * b * d * e^2 + (-29) * b * d * e * f + (-28) * b * d * f^2) * h0 + ((-54) * b * d^2 * e + 56 * b * d^2 * f) * h1 + (2 * b^2 * d * e + 7 * b^2 * d * f) * h2 + ((-13) * b * d * e + 28 * b * d * f) * h3) / 16
  have zbdf : (b*d*f)^2=0 := by
    linear_combination ((189 * b * d * e^2 + (-69) * b * d * e * f + (-108) * b * d * f^2) * h0 + ((-54) * b * d^2 * e + 120 * b * d^2 * f) * h1 + (18 * b^2 * d * e + 23 * b^2 * d * f) * h2 + (27 * b * d * e + 84 * b * d * f) * h3) / 16
  rcases ab with ha|hb <;> rcases cd with hc|hd <;> rcases ef with he|hf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hc) he)) zace
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hc) hf)) zacf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hd) he)) zade
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero ha hd) hf)) zadf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hc) he)) zbce
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hc) hf)) zbcf
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hd) he)) zbde
  · exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hb hd) hf)) zbdf
theorem exclude123 (U : Fin 4 → Submodule ℂ R) (yb : inside U base) (flat : ∀ m,inside U m → P m=0)
    (hi : 2≤Module.finrank ℂ (U 1)) (hj : 2≤Module.finrank ℂ (U 2)) (hk : 2≤Module.finrank ℂ (U 3)) : False := by
  obtain ⟨a,b,mi,ni⟩:=frame1 U yb flat hi
  obtain ⟨c,d,mj,nj⟩:=frame2 U yb flat hj
  obtain ⟨e,f,mk,nk⟩:=frame3 U yb flat hk
  apply no123 a b c d e f ni nj nk
  · have h:=flat _ (upd_in (upd_in yb 1 (row1 a b) mi) 2 (row2 c d) mj)
    simp [P,eval_perm_four,upd,base,row1,row2] at h
    linear_combination h / 24
  · have h:=flat _ (upd_in (upd_in yb 1 (row1 a b) mi) 3 (row3 e f) mk)
    simp [P,eval_perm_four,upd,base,row1,row3] at h
    linear_combination h / 48
  · have h:=flat _ (upd_in (upd_in yb 2 (row2 c d) mj) 3 (row3 e f) mk)
    simp [P,eval_perm_four,upd,base,row2,row3] at h
    linear_combination h / 8
  · have h:=flat _ (upd_in (upd_in (upd_in yb 1 (row1 a b) mi) 2 (row2 c d) mj) 3 (row3 e f) mk)
    simp [P,eval_perm_four,upd,base,row1,row2,row3] at h
    linear_combination h / 64

private def form (A : Fin 4 → Fin 4 → ℂ) : R →ₗ[ℂ] Module.Dual ℂ R :=
  LinearMap.mk₂ ℂ (fun u v => ∑ b,(∑ a,A a b*u a)*v b)
    (fun x y z => by simp [mul_add, sum_add_distrib, add_mul])
    (fun c x y => by simp [mul_left_comm _ c, ← mul_sum, mul_assoc])
    (fun x y z => by simp [mul_add, sum_add_distrib])
    (fun c x y => by simp [mul_left_comm _ c, ← mul_sum])
private theorem formEval (A : Fin 4 → Fin 4 → ℂ) (u v : R) :
    form A u v = ∑ b,(∑ a,A a b*u a)*v b := rfl
private theorem rowsum (U V : Submodule ℂ R) (F : R →ₗ[ℂ] Module.Dual ℂ R)
    (nd : Function.Injective F) (h : ∀ u∈U,∀ v∈V,F u v=0) : Module.finrank ℂ U+Module.finrank ℂ V≤4 := by
  have orth (u:U) : F u ∈ V.dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr (h _ u.2)
  have inj : Function.Injective ((F.domRestrict U).codRestrict V.dualAnnihilator orth) :=
    fun _ _ e=>Subtype.ext (nd (congrArg Subtype.val e))
  have a := LinearMap.finrank_le_finrank_of_injective inj
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  have c : Module.finrank ℂ R=4 := by simp [R]
  omega
private def form01 : Fin 4 → Fin 4 → ℂ := ![![0, -5, -1, 1], ![-5, 0, -4, -5], ![-1, -4, 0, -1], ![1, -5, -1, 0]]
set_option maxHeartbeats 1500000 in
private theorem pair01 (U : Fin 4 → Submodule ℂ R) (yb : inside U base) (flat : ∀ m,inside U m → P m=0) :
    Module.finrank ℂ (U 0)+Module.finrank ℂ (U 1)≤4 := by
  apply rowsum _ _ (form form01)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have get (p : Fin 4) : (∑ a,form01 a p*u a)=0 := by
      have hp : form form01 u (Pi.single p 1)=0 := by rw [hu];rfl
      rw [formEval] at hp
      simpa [Pi.single_apply] using hp
    have a0:=get 0
    have a1:=get 1
    have a2:=get 2
    have a3:=get 3
    simp [Fin.sum_univ_four,form01] at a0 a1 a2 a3
    funext x; fin_cases x
    · change u 0=0
      linear_combination ((-10)*a0 + (-1)*a1 + (-5)*a2 + (14)*a3) / 24
    · change u 1=0
      linear_combination ((-2)*a0 + (1)*a1 + (-7)*a2 + (-2)*a3) / 48
    · change u 2=0
      linear_combination ((-10)*a0 + (-7)*a1 + (25)*a2 + (-10)*a3) / 48
    · change u 3=0
      linear_combination ((14)*a0 + (-1)*a1 + (-5)*a2 + (-10)*a3) / 24
  · intro u hu v hv
    have h:=flat _ (upd_in (upd_in yb 0 u hu) 1 v hv)
    simp [P,eval_perm_four,upd,base] at h
    rw [formEval]
    simp [Fin.sum_univ_four,form01]
    linear_combination h
private def form02 : Fin 4 → Fin 4 → ℂ := ![![0, -2, -3, 0], ![-2, 0, -1, 4], ![-3, -1, 0, 0], ![0, 4, 0, 0]]
set_option maxHeartbeats 1500000 in
private theorem pair02 (U : Fin 4 → Submodule ℂ R) (yb : inside U base) (flat : ∀ m,inside U m → P m=0) :
    Module.finrank ℂ (U 0)+Module.finrank ℂ (U 2)≤4 := by
  apply rowsum _ _ (form form02)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have get (p : Fin 4) : (∑ a,form02 a p*u a)=0 := by
      have hp : form form02 u (Pi.single p 1)=0 := by rw [hu];rfl
      rw [formEval] at hp
      simpa [Pi.single_apply] using hp
    have a0:=get 0
    have a1:=get 1
    have a2:=get 2
    have a3:=get 3
    simp [Fin.sum_univ_four,form02] at a0 a1 a2 a3
    have a3 : (4:ℂ) * u 1 = 0 := by rw [a3,mul_zero]
    funext x; fin_cases x
    · change u 0=0
      linear_combination ((-4)*a2 + (-1)*a3) / 12
    · change u 1=0
      linear_combination ((1)*a3) / 4
    · change u 2=0
      linear_combination ((-2)*a0 + (-1)*a3) / 6
    · change u 3=0
      linear_combination ((-1)*a0 + (3)*a1 + (-2)*a2 + (-1)*a3) / 12
  · intro u hu v hv
    have h:=flat _ (upd_in (upd_in yb 0 u hu) 2 v hv)
    simp [P,eval_perm_four,upd,base] at h
    rw [formEval]
    simp [Fin.sum_univ_four,form02]
    linear_combination h
private def form03 : Fin 4 → Fin 4 → ℂ := ![![0, -2, 0, 3], ![-2, 0, 2, -5], ![0, 2, 0, 3], ![3, -5, 3, 0]]
set_option maxHeartbeats 1500000 in
private theorem pair03 (U : Fin 4 → Submodule ℂ R) (yb : inside U base) (flat : ∀ m,inside U m → P m=0) :
    Module.finrank ℂ (U 0)+Module.finrank ℂ (U 3)≤4 := by
  apply rowsum _ _ (form form03)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have get (p : Fin 4) : (∑ a,form03 a p*u a)=0 := by
      have hp : form form03 u (Pi.single p 1)=0 := by rw [hu];rfl
      rw [formEval] at hp
      simpa [Pi.single_apply] using hp
    have a0:=get 0
    have a1:=get 1
    have a2:=get 2
    have a3:=get 3
    simp [Fin.sum_univ_four,form03] at a0 a1 a2 a3
    funext x; fin_cases x
    · change u 0=0
      linear_combination ((-5)*a0 + (-3)*a1 + (2)*a3) / 12
    · change u 1=0
      linear_combination ((-1)*a0 + (1)*a2) / 4
    · change u 2=0
      linear_combination ((3)*a1 + (5)*a2 + (2)*a3) / 12
    · change u 3=0
      linear_combination ((1)*a0 + (1)*a2) / 6
  · intro u hu v hv
    have h:=flat _ (upd_in (upd_in yb 0 u hu) 3 v hv)
    simp [P,eval_perm_four,upd,base] at h
    rw [formEval]
    simp [Fin.sum_univ_four,form03]
    linear_combination h
private def form12 : Fin 4 → Fin 4 → ℂ := ![![0, -1, 0, 3], ![-1, 0, 1, 5], ![0, 1, 0, 3], ![3, 5, 3, 0]]
set_option maxHeartbeats 1500000 in
private theorem pair12 (U : Fin 4 → Submodule ℂ R) (yb : inside U base) (flat : ∀ m,inside U m → P m=0) :
    Module.finrank ℂ (U 1)+Module.finrank ℂ (U 2)≤4 := by
  apply rowsum _ _ (form form12)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have get (p : Fin 4) : (∑ a,form12 a p*u a)=0 := by
      have hp : form form12 u (Pi.single p 1)=0 := by rw [hu];rfl
      rw [formEval] at hp
      simpa [Pi.single_apply] using hp
    have a0:=get 0
    have a1:=get 1
    have a2:=get 2
    have a3:=get 3
    simp [Fin.sum_univ_four,form12] at a0 a1 a2 a3
    funext x; fin_cases x
    · change u 0=0
      linear_combination ((5)*a0 + (-3)*a1 + (1)*a3) / 6
    · change u 1=0
      linear_combination ((-1)*a0 + (1)*a2) / 2
    · change u 2=0
      linear_combination ((3)*a1 + (-5)*a2 + (1)*a3) / 6
    · change u 3=0
      linear_combination ((1)*a0 + (1)*a2) / 6
  · intro u hu v hv
    have h:=flat _ (upd_in (upd_in yb 1 u hu) 2 v hv)
    simp [P,eval_perm_four,upd,base] at h
    rw [formEval]
    simp [Fin.sum_univ_four,form12]
    linear_combination h
private def form13 : Fin 4 → Fin 4 → ℂ := ![![0, -1, -3, 0], ![-1, 0, -2, -4], ![-3, -2, 0, 0], ![0, -4, 0, 0]]
set_option maxHeartbeats 1500000 in
private theorem pair13 (U : Fin 4 → Submodule ℂ R) (yb : inside U base) (flat : ∀ m,inside U m → P m=0) :
    Module.finrank ℂ (U 1)+Module.finrank ℂ (U 3)≤4 := by
  apply rowsum _ _ (form form13)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have get (p : Fin 4) : (∑ a,form13 a p*u a)=0 := by
      have hp : form form13 u (Pi.single p 1)=0 := by rw [hu];rfl
      rw [formEval] at hp
      simpa [Pi.single_apply] using hp
    have a0:=get 0
    have a1:=get 1
    have a2:=get 2
    have a3:=get 3
    simp [Fin.sum_univ_four,form13] at a0 a1 a2 a3
    have a3 : (-4:ℂ) * u 1 = 0 := by rw [a3,mul_zero]
    funext x; fin_cases x
    · change u 0=0
      linear_combination ((-2)*a2 + (1)*a3) / 6
    · change u 1=0
      linear_combination ((-1)*a3) / 4
    · change u 2=0
      linear_combination ((-4)*a0 + (1)*a3) / 12
    · change u 3=0
      linear_combination ((2)*a0 + (-3)*a1 + (1)*a2 + (-1)*a3) / 12
  · intro u hu v hv
    have h:=flat _ (upd_in (upd_in yb 1 u hu) 3 v hv)
    simp [P,eval_perm_four,upd,base] at h
    rw [formEval]
    simp [Fin.sum_univ_four,form13]
    linear_combination h
private def form23 : Fin 4 → Fin 4 → ℂ := ![![0, -4, -1, 1], ![-4, 0, -5, 5], ![-1, -5, 0, -1], ![1, 5, -1, 0]]
set_option maxHeartbeats 1500000 in
private theorem pair23 (U : Fin 4 → Submodule ℂ R) (yb : inside U base) (flat : ∀ m,inside U m → P m=0) :
    Module.finrank ℂ (U 2)+Module.finrank ℂ (U 3)≤4 := by
  apply rowsum _ _ (form form23)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have get (p : Fin 4) : (∑ a,form23 a p*u a)=0 := by
      have hp : form form23 u (Pi.single p 1)=0 := by rw [hu];rfl
      rw [formEval] at hp
      simpa [Pi.single_apply] using hp
    have a0:=get 0
    have a1:=get 1
    have a2:=get 2
    have a3:=get 3
    simp [Fin.sum_univ_four,form23] at a0 a1 a2 a3
    funext x; fin_cases x
    · change u 0=0
      linear_combination ((25)*a0 + (-7)*a1 + (-10)*a2 + (10)*a3) / 48
    · change u 1=0
      linear_combination ((-7)*a0 + (1)*a1 + (-2)*a2 + (2)*a3) / 48
    · change u 2=0
      linear_combination ((-5)*a0 + (-1)*a1 + (-10)*a2 + (-14)*a3) / 24
    · change u 3=0
      linear_combination ((5)*a0 + (1)*a1 + (-14)*a2 + (-10)*a3) / 24
  · intro u hu v hv
    have h:=flat _ (upd_in (upd_in yb 2 u hu) 3 v hv)
    simp [P,eval_perm_four,upd,base] at h
    rw [formEval]
    simp [Fin.sum_univ_four,form23]
    linear_combination h

theorem rectangular (U : Fin 4 → Submodule ℂ R) (yb : inside U base) (flat : ∀ m,inside U m → P m=0) :
    (∑ i,Module.finrank ℂ (U i))≤6 := by
  have p01:=pair01 U yb flat
  have p02:=pair02 U yb flat
  have p03:=pair03 U yb flat
  have p12:=pair12 U yb flat
  have p13:=pair13 U yb flat
  have p23:=pair23 U yb flat
  have t012:=exclude012 U yb flat
  have t013:=exclude013 U yb flat
  have t023:=exclude023 U yb flat
  have t123:=exclude123 U yb flat
  rw [Fin.sum_univ_four]
  by_cases h0 : 2≤Module.finrank ℂ (U 0) <;> by_cases h1 : 2≤Module.finrank ℂ (U 1) <;> by_cases h2 : 2≤Module.finrank ℂ (U 2) <;> by_cases h3 : 2≤Module.finrank ℂ (U 3)
  all_goals first | exact (t012 h0 h1 h2).elim | exact (t013 h0 h1 h3).elim | exact (t023 h0 h2 h3).elim | exact (t123 h1 h2 h3).elim | omega

theorem rectangularCeiling (L : Submodule ℂ E) (U : Fin 4 → Submodule ℂ R)
    (yb : inside U base) (flat : ∀ m,inside U m → P m=0) (closed : ∀ m∈L,inside U m) :
    Module.finrank ℂ L≤6 := by
  let rows : L →ₗ[ℂ] (∀ i,U i) :=
    { toFun := fun m i => ⟨fun j=>(m:E) (i,j),closed _ m.2 i⟩
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have inj : Function.Injective rows := by
    intro m t e
    apply Subtype.ext
    funext p
    exact congrFun (congrArg Subtype.val (congrFun e p.1)) p.2
  have d:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at d
  exact d.trans (rectangular U yb flat)

end
end Row036
