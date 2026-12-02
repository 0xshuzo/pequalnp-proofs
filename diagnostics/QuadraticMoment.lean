import PEqualNP.Defs
namespace PEqualNP.Outside.QuadraticMoment238
/-- The order-two input's first four moments bound the degree of the only free
real parameter by two when the two lower cubands have equal first two invariants. -/
theorem degreeTwo {K : Type*} [Field K] [CharZero K]
    (a b s z h₁ h₂ α β : K)
    (divNext : z=a+s)
    (jet₁ : 3*h₁=z/5+s)
    (jet₂ : 3*h₂+3*h₁^2=(2*a*z+2*b-a^2)/30+s*z/5+(a*s+b)/3+s^2/4)
    (split : 12*h₂=α*(3*h₁)+β) :
    3*s^2=(44*a-30*α)*s+(2*a^2+40*b-5*a*α-25*β) := by
  subst z
  have H : h₁=(a+6*s)/15 := by linear_combination jet₁/3
  rw [H] at jet₂ split
  linear_combination 100*jet₂-25*split
end PEqualNP.Outside.QuadraticMoment238
