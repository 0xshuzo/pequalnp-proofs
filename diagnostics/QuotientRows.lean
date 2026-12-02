import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_230_aux.QuotientRows
noncomputable section

theorem equal_constants (l₀ l₁ l₂ k₀ k₁ k₂ : ℂ)
    (hne : l₀ ≠ 0 ∨ l₁ ≠ 0 ∨ l₂ ≠ 0)
    (h₀ : (k₁-k₂)*l₀^2 = 0) (h₁ : (k₀-k₂)*l₁^2 = 0)
    (h₂ : (k₀-k₁)*l₂^2 = 0) : k₁ = k₂ ∨ k₀ = k₂ ∨ k₀ = k₁ := by
  rcases hne with h | h | h
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (pow_ne_zero _ h)))
  · exact Or.inr (Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (pow_ne_zero _ h))))
  · exact Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right (pow_ne_zero _ h))))

theorem two_rows_zero (a b c d e f g h i l m n q : ℂ)
    (he : ∀ x y z : ℂ, x*(a*x+b*y+c*z) = y*(d*x+e*y+f*z))
    (hs : ∀ x y z : ℂ, x*(a*x+b*y+c*z) - z*(g*x+h*y+i*z) = q*(l*x+m*y+n*z)^2) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have ha := he 1 0 0
  have ee := he 0 1 0
  have hbd := he 1 1 0
  have hca := he 1 0 1
  have hfe := he 0 1 1
  have hq := hs 1 0 0
  have hqxy := hs 1 1 0
  have hqy := hs 0 1 0
  simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] at *
  have hl : q*l^2 = 0 := by linear_combination ha - hq
  have hm : q*m^2 = 0 := by linear_combination -hqy
  have hlm : q*l*m=0 := by
    rcases mul_eq_zero.mp hl with hq0 | hl0
    · simp [hq0]
    · have h0 := (pow_eq_zero_iff (n:=2) (by decide)).mp hl0
      simp [h0]
  have hb : b=0 := by linear_combination hqxy - ha + hl + 2*hlm + hm
  exact ⟨ha, hb, by linear_combination hca-ha, by linear_combination ha+hb+ee-hbd,
    ee.symm, by linear_combination ee-hfe⟩

end
end PEqualNP.Outside.L_gct_230_aux.QuotientRows
