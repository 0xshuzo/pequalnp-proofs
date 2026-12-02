import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_230_aux
noncomputable section

-- In a star cofactor, x and y measure the changes in the two central
-- coordinates after division by their nonzero base coordinates. The two
-- leaf sums have opposite constant terms q and −q.
theorem starSplit {E : Type*} [AddCommGroup E] [Module ℂ E]
    (x y u v : E →ₗ[ℂ] ℂ) (q : ℂ)
    (level : ∀ t : E, (1+x t)*(-q+v t)+(q+u t)*(1+y t)=0) :
    (∀ t, x t=y t) ∨ (∀ t,u t=q*x t) := by
  have product (t : E) : (x t-y t)*(q*x t-u t)=0 := by
    have e := level t
    have m := level (-t)
    simp only [map_neg] at m
    linear_combination x t * ((e-m)/2) - (e+m)/2
  by_cases same : ∀ t,x t=y t
  · exact Or.inl same
  right
  push Not at same
  obtain ⟨s,hs⟩ := same
  have us : u s=q*x s := by
    have h := (mul_eq_zero.mp (product s)).resolve_left (sub_ne_zero.mpr hs)
    linear_combination -h
  intro t
  rcases mul_eq_zero.mp (product t) with xy|ut
  · have combined := product (s+t)
    simp only [map_add,us] at combined
    have yx : x t=y t := sub_eq_zero.mp xy
    rw [yx] at combined ⊢
    have first : x s+y t-(y s+y t) ≠ 0 := by
      intro h; apply hs; linear_combination h
    have leaf := (mul_eq_zero.mp combined).resolve_left first
    linear_combination -leaf
  · linear_combination -ut

end
end PEqualNP.Outside.L_gct_230_aux
