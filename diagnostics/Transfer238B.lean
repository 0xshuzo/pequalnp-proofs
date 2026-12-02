import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238_aux.Transfer
open Polynomial
open scoped BigOperators
abbrev P := Polynomial ℝ
noncomputable abbrev total (s:Fin 3 → ℝ) (g:Fin 3 → P) := ∑i, C (s i) * g i^3
abbrev Prior := ∀(s:Fin 3 → ℝ)(g:Fin 3 → P),(∀i,s i=1 ∨ s i= -1)  → 
  (∀i,(g i).support.card≤2)  →  total s g≠0  →  ∀x:ℝ,0<x → rootMultiplicity x (total s g)≤9
abbrev SparseOrder := ∀x:ℝ,x≠0 → ∀p:P,p≠0 → rootMultiplicity x p<p.support.card

theorem transfer (prior:Prior) (s:Fin 3 → ℝ) (g h:Fin 3 → P) (H:P) (fac:∀i,g i=H*h i)
    (sign:∀i,s i=1 ∨ s i= -1) (small:∀i,(h i).support.card≤2) (ne:total s g≠0)
    (x:ℝ) (hx:0<x) : H≠0 ∧ rootMultiplicity x (total s g)≤3*rootMultiplicity x H+9 := by
  have eq:total s g=H^3*total s h:=by
    simp only [total,Fin.sum_univ_three,fac,mul_pow]
    ring
  have nz:H^3*total s h≠0:=by rwa [←eq]
  have hn:H≠0:=by rintro rfl; simp at nz
  have qn:=right_ne_zero_of_mul nz
  have bd:=prior s h sign small qn x hx
  have p3:rootMultiplicity x (H^3)=3*rootMultiplicity x H:=by
    have th:H^3=(H*H)*H:=by ring
    rw [th,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hn hn) hn),
      rootMultiplicity_mul (mul_ne_zero hn hn)]
    omega
  rw [eq,rootMultiplicity_mul nz,p3]
  exact ⟨hn,by omega⟩

theorem physical (prior:Prior) (order:SparseOrder) (s:Fin 3 → ℝ) (g h:Fin 3 → P) (H:P)
    (fac:∀i,g i=H*h i) (sign:∀i,s i=1 ∨ s i= -1) (small:∀i,(h i).support.card≤2)
    (phys:∀i,(g i).support.card≤4) (ne:total s g≠0) (x:ℝ) (hx:0<x) :
    rootMultiplicity x (total s g)≤18 ∧ (H.eval x≠0 → rootMultiplicity x (total s g)≤9) ∧
      (H.support.card≤2 → rootMultiplicity x (total s g)≤12) := by
  obtain ⟨hn,bound⟩:=transfer prior s g h H fac sign small ne x hx
  obtain ⟨i,gi⟩:∃i,g i≠0:=by
    by_contra! e
    exact ne (by simp [total,e])
  have prod:H*h i≠0:=by rwa [←fac i]
  have eq:rootMultiplicity x (g i)=rootMultiplicity x H+rootMultiplicity x (h i):=by
    rw [fac i,rootMultiplicity_mul prod]
  have ord:=order x hx.ne' (g i) gi
  have smalli:=phys i
  refine ⟨by omega,?_,?_⟩
  · intro non
    have z:=rootMultiplicity_eq_zero non
    omega
  · intro h2
    have f:=order x hx.ne' H hn
    omega
end PEqualNP.Outside.L_gct_238_aux.Transfer
