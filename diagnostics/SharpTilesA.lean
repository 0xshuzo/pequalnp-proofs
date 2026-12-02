import PEqualNP.Gct.Helpers.Sigma4Space

namespace PEqualNP.Outside.L_gct_230_aux.Sharp
noncomputable section
abbrev E := Fin 4 × Fin 4 → ℂ

theorem root (b c : ℂ) : ∃ t : ℂ,t^2+b*t+c=0 := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq ((b/2)^2-c) (by decide : 0<2)
  exact ⟨d-b/2, by linear_combination hd⟩

theorem parameters : ∃ x y z : ℂ,
    27*x^2+10*x-27=0 ∧ 86*y-108*x+9=0 ∧ 485*z^2+(1431-816*x)*z+207-1692*x=0 := by
  obtain ⟨x,hx⟩ := root (10/27) (-1)
  obtain ⟨z,hz⟩ := root ((1431-816*x)/485) ((207-1692*x)/485)
  refine ⟨x,(108*x-9)/86,z,?_,?_,?_⟩
  · linear_combination 27*hx
  · ring
  · linear_combination 485*hz

def entry (x y z : ℂ) (v : Fin 3 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![(11-16*x)*v 0+(11-11*y)*v 1,x*(11-16*x)*v 0,
       y*(11-11*y)*v 1+(11-11*z)*v 2,z*(11-11*z)*v 2],
    ![(-16-11*x)*v 0+(-16-11*y)*v 1,-x*(-16-11*x)*v 0,
       -y*(-16-11*y)*v 1+(-11-11*z)*v 2,-z*(-11-11*z)*v 2],
    ![0,0,0,0], ![0,0,0,0]]

def param (x y z : ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] E where
  toFun v := fun p=>entry x y z v p.1 p.2
  map_add' v w := by funext ⟨i,j⟩; fin_cases i <;> fin_cases j <;> simp [entry] <;> ring
  map_smul' c w := by funext ⟨i,j⟩; fin_cases i <;> fin_cases j <;> simp [entry] <;> ring

theorem entryParam (x y z : ℂ) (v : Fin 3 → ℂ) (i j : Fin 4) :
    param x y z v (i,j)=entry x y z v i j := rfl

theorem nonzero (x y z : ℂ) (hx : 27*x^2+10*x-27=0) (hy : 86*y-108*x+9=0) (hz : 485*z^2+(1431-816*x)*z+207-1692*x=0) : ( (x) ≠0) ∧ ( (11 - 16*x) ≠0) ∧ ( (-11*x - 16) ≠0) ∧ ( (y) ≠0) ∧ ( (11 - 11*y) ≠0) ∧ ( (-11*y - 16) ≠0) ∧ ( (z) ≠0) ∧ ( (11 - 11*z) ≠0) ∧ ( (-11*z - 11) ≠0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hn
    have no : (1:ℂ)=0 := by linear_combination ( (-1/27)  * hx) +  (x + 10/27)  * hn
    norm_num at no
  · intro hn
    have no : (1:ℂ)=0 := by linear_combination ( (-256/1885)  * hx) +  (-432*x/1885 - 457/1885)  * hn
    norm_num at no
  · intro hn
    have no : (1:ℂ)=0 := by linear_combination ( (121/1885)  * hx) +  (297*x/1885 - 322/1885)  * hn
    norm_num at no
  · intro hn
    have no : (1:ℂ)=0 := by linear_combination ( (-12*x/1247 - 49/11223)  * hy) + ( (-48/1247)  * hx) +  (24*x/29 + 98/261)  * hn
    norm_num at no
  · intro hn
    have no : (1:ℂ)=0 := by linear_combination ( (4*x/43 + 5/43)  * hy) + ( (16/43)  * hx) +  (8*x/11 + 10/11)  * hn
    norm_num at no
  · intro hn
    have no : (1:ℂ)=0 := by linear_combination ( (341/12685 - 484*x/12685)  * hy) + ( (-1936/12685)  * hx) +  (62/295 - 88*x/295)  * hn
    norm_num at no
  · intro hn
    have no : (1:ℂ)=0 := by linear_combination ( (-564*x/896765 - 2501/8070885)  * hz) + ( (-51136*z/2690295 - 35344/896765)  * hx) +  (564*x*z/1849 + 36*x/43 + 2501*z/16641 - 3/43)  * hn
    norm_num at no
  · intro hn
    have no : (1:ℂ)=0 := by linear_combination ( (2052*x/154715 + 227/14065)  * hz) + ( (62016*z/154715 + 128592/154715)  * hx) +  (2052*x*z/3509 + 5184*x/3509 + 227*z/319 + 6412/3509)  * hn
    norm_num at no
  · intro hn
    have no : (1:ℂ)=0 := by linear_combination ( (3731/4149175 - 7884*x/4149175)  * hz) + ( (-238272*z/4149175 - 494064/4149175)  * hx) +  (-7884*x*z/94105 - 26568*x/94105 + 3731*z/94105 + 20542/94105)  * hn
    norm_num at no


theorem pins (x y z : ℂ) (hx : 27*x^2+10*x-27=0) (hy : 86*y-108*x+9=0) (hz : 485*z^2+(1431-816*x)*z+207-1692*x=0) : Function.Injective (param x y z) := by
  obtain ⟨nx,dx,_,_,dy,_,nz,dz,_⟩ := nonzero x y z hx hy hz
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hh (j : Fin 4) : entry x y z v 0 j=0 := by rw [←entryParam,hv]; rfl
  have e0 := hh 1
  have e2 := hh 3
  simp [entry] at e0 e2
  have u : v 0 = 0 := (mul_eq_zero.mp e0).resolve_left (mul_ne_zero nx dx)
  have w : v 2 = 0 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero nz dz)
  have e1 := hh 0
  simp [entry,u] at e1
  have v1 : v 1 = 0 := (mul_eq_zero.mp e1).resolve_left dy
  funext i; fin_cases i <;> assumption

theorem three : ∃ L : Submodule ℂ E, Module.finrank ℂ L=3 ∧ ∀ t∈L,
    Matrix.permanent (Matrix.of fun (i j : Fin 4)=>(if i=j then (2:ℂ) else 1)+t (i,j))=65 := by
  obtain ⟨x,y,z,hx,hy,hz⟩ := parameters
  refine ⟨LinearMap.range (param x y z),by rw [LinearMap.finrank_range_of_inj (pins x y z hx hy hz),Module.finrank_fin_fun],?_⟩
  rintro t ⟨v,rfl⟩
  simp [PEqualNP.Gct.Helpers.Sigma4Space.permanent_four,entryParam,entry]
  linear_combination ( ((v 0)*(v 2)*(-891*x^2/485 - 66*x/97 + 891/485) + (v 1)*(v 2)*(-484*y^2/485 - 22*y/97 + 891/485))  * hz) + ( ((v 0)*(v 1)*(-24057*x^3/1849 - 891*x^2*y/86 - 38801*x^2/7396 - 165*x*y/43 - 17481*x/3698 + 891*y/86 - 8019/7396) + (v 1)*(v 2)*(-10663488*x^2*z/896765 - 22111056*x^2/896765 - 197472*x*y*z/20855 - 409464*x*y/20855 + 17659092*x*z/896765 + 546084*x/896765 + 346302*y*z/20855 + 50094*y/20855 + 8019891*z/896765 + 264132/896765))  * hy) + ( ((v 0)*(v 1)*(-96228*x^2/1849 + 4858*x/1849 - 2673/7396) + (v 0)*(v 2)*(-26928*x*z/485 - 55836*x/485 + 47223*z/485 + 22836/485) + (v 1)*(v 2)*(-42653952*x*z/896765 - 88444224*x/896765 + 89988624*z/896765 + 42311808/896765))  * hx)

end
end PEqualNP.Outside.L_gct_230_aux.Sharp
