import Mathlib
import PEqualNP.Gct.Helpers.Sigma4Space

namespace PEqualNP.Outside.L_gct_229_aux.Klein
noncomputable section

abbrev A := Fin 4 → ℂ
abbrev E := Fin 4 × Fin 4 → ℂ

def quart (a b c d : ℂ) : ℂ := (a^2+b^2+c^2+d^2)^2+8*a*b*c*d
def Q (a : A) := quart (a 0) (a 1) (a 2) (a 3)

theorem noChart (a b c d : ℂ) (h : ∀ x y, quart x y (a*x+b*y) (c*x+d*y)=0) : False := by
  have p : 1+a^2+c^2=0 := by
    apply (pow_eq_zero_iff (n:=2) (by decide)).mp
    unfold quart at h
    linear_combination h 1 0
  have q : 1+b^2+d^2=0 := by
    apply (pow_eq_zero_iff (n:=2) (by decide)).mp
    unfold quart at h
    linear_combination h 0 1
  have simpQ (x y : ℂ) : x^2+y^2+(a*x+b*y)^2+(c*x+d*y)^2 = 2*x*y*(a*b+c*d) := by
    linear_combination x^2*p+y^2*q
  have eqn (x y : ℂ) : (2*x*y*(a*b+c*d))^2+8*x*y*(a*x+b*y)*(c*x+d*y)=0 := by
    simpa only [quart,simpQ] using h x y
  have p1 : a*c=0 := by linear_combination ((6)*eqn 1 1 + (-2)*eqn 1 (-1) + (-1)*eqn 1 2)/48
  have p2 : b*d=0 := by linear_combination ((-3)*eqn 1 1 + (-1)*eqn 1 (-1) + (1)*eqn 1 2)/48
  have cross : (a*b+c*d)^2+2*(a*d+b*c)=0 := by linear_combination (eqn 1 1+eqn 1 (-1))/8
  rcases mul_eq_zero.mp p1 with ha|hc <;> rcases mul_eq_zero.mp p2 with hb|hd
  · subst a; subst b
    have hz : (c*d)^2=0 := by linear_combination cross
    rcases mul_eq_zero.mp ((pow_eq_zero_iff (n:=2) (by decide)).mp hz) with h|h
    · simp [h] at p
    · simp [h] at q
  · subst a; subst d
    have hz : b*c=0 := by linear_combination cross/2
    rcases mul_eq_zero.mp hz with h|h
    · simp [h] at q
    · simp [h] at p
  · subst c; subst b
    have hz : a*d=0 := by linear_combination cross/2
    rcases mul_eq_zero.mp hz with h|h
    · simp [h] at p
    · simp [h] at q
  · subst c; subst d
    have hz : (a*b)^2=0 := by linear_combination cross
    rcases mul_eq_zero.mp ((pow_eq_zero_iff (n:=2) (by decide)).mp hz) with h|h
    · simp [h] at p
    · simp [h] at q

theorem chartCoords (p q : A) (i j : Fin 4) (ne : i≠j)
    (hi : p i=1) (hj : p j=0) (qi : q i=0) (qj : q j=1)
    (h : ∀ x y : ℂ, Q (x • p+y • q)=0) : False := by
  have hs (x y : ℂ) := h x y
  simp only [Q,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hs
  fin_cases i <;> fin_cases j
  · exact ne rfl
  · apply noChart (p 2) (q 2) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 0=1 at hi
    change p 1=0 at hj
    change q 0=0 at qi
    change q 1=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 1) (q 1) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 0=1 at hi
    change p 2=0 at hj
    change q 0=0 at qi
    change q 2=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 1) (q 1) (p 2) (q 2)
    intro x y
    have e := hs x y
    change p 0=1 at hi
    change p 3=0 at hj
    change q 0=0 at qi
    change q 3=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 2) (q 2) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 1=1 at hi
    change p 0=0 at hj
    change q 1=0 at qi
    change q 0=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · exact ne rfl
  · apply noChart (p 0) (q 0) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 1=1 at hi
    change p 2=0 at hj
    change q 1=0 at qi
    change q 2=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 0) (q 0) (p 2) (q 2)
    intro x y
    have e := hs x y
    change p 1=1 at hi
    change p 3=0 at hj
    change q 1=0 at qi
    change q 3=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 1) (q 1) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 2=1 at hi
    change p 0=0 at hj
    change q 2=0 at qi
    change q 0=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 0) (q 0) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 2=1 at hi
    change p 1=0 at hj
    change q 2=0 at qi
    change q 1=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · exact ne rfl
  · apply noChart (p 0) (q 0) (p 1) (q 1)
    intro x y
    have e := hs x y
    change p 2=1 at hi
    change p 3=0 at hj
    change q 2=0 at qi
    change q 3=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 1) (q 1) (p 2) (q 2)
    intro x y
    have e := hs x y
    change p 3=1 at hi
    change p 0=0 at hj
    change q 3=0 at qi
    change q 0=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 0) (q 0) (p 2) (q 2)
    intro x y
    have e := hs x y
    change p 3=1 at hi
    change p 1=0 at hj
    change q 3=0 at qi
    change q 1=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 0) (q 0) (p 1) (q 1)
    intro x y
    have e := hs x y
    change p 3=1 at hi
    change p 2=0 at hj
    change q 3=0 at qi
    change q 2=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · exact ne rfl

theorem coordinateZero (W : Submodule ℂ A) (total : ∀ w∈W,Q w=0)
    (u : A) (hu : u∈W) (i : Fin 4) (nz : u i≠0) (v : A) (hv : v∈W) (zero : v i=0) : v=0 := by
  by_contra vn
  obtain ⟨j,hj⟩ : ∃ j,v j≠0 := by
    by_contra! h
    exact vn (funext h)
  have ij : i≠j := fun eq => hj (eq ▸ zero)
  let p := (1/u i) • u - (u j/(u i*v j)) • v
  let q := (1/v j) • v
  apply chartCoords p q i j ij
  · simp [p,zero,nz]
  · simp [p]; field_simp
  · simp [q,zero]
  · simp [q,hj]
  · intro x y
    exact total _ (W.add_mem (W.smul_mem _ (W.sub_mem (W.smul_mem _ hu) (W.smul_mem _ hv)))
      (W.smul_mem _ (W.smul_mem _ hv)))

theorem oneCoordinate (W : Submodule ℂ A) (total : ∀ w∈W,Q w=0) :
    ∃ i : Fin 4, ∀ v∈W,v i=0 → v=0 := by
  by_cases ex : ∃ u∈W,∃ i : Fin 4,u i≠0
  · obtain ⟨u,hu,i,hi⟩ := ex
    exact ⟨i,coordinateZero W total u hu i hi⟩
  · push Not at ex
    exact ⟨0,fun v hv _ => funext (ex v hv)⟩
end
end PEqualNP.Outside.L_gct_229_aux.Klein
