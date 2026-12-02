import PEqualNP.Defs
namespace PEqualNP.Outside.EqualQuartics238

theorem centeredMoments (c C d D : ℚ) (x y : ℝ)
    (diff : c≠C) (h4 : (c-C : ℚ)*x+(d-D:ℚ)=0)
    (h5 : (c-C : ℚ)*y+(d-D:ℚ)*x=0) :
    x=(((D-d)/(c-C):ℚ):ℝ) ∧ y=x^2 := by
  have n : ((c-C:ℚ):ℝ)≠0 := by exact_mod_cast sub_ne_zero.mpr diff
  constructor
  · push_cast at *
    apply (eq_div_iff n).mpr
    linarith
  · apply mul_left_cancel₀ n
    linear_combination h5 - x*h4

theorem centeredDifference {K : Type*} [Field K]
    (a c C d u v p δ : K) (delta : δ=(c-C)*u) (nonzero : δ≠0)
    (four : p=a*u+d) (seven : δ*v=a*δ+(c-C)*p) :
    u≠0 ∧ d=u*(v-2*a) := by
  have n : c-C≠0 := fun h => nonzero (by rw [delta,h,zero_mul])
  have un : u≠0 := fun h => nonzero (by rw [delta,h,mul_zero])
  refine ⟨un,?_⟩
  apply mul_left_cancel₀ n
  rw [delta,four] at seven
  linear_combination -seven

theorem degreeTwo {K : Type*} [Field K] [CharZero K]
    (a b v h₁ h₂ α β : K) (first : 3*h₁=v/7)
    (second : 3*h₂+3*h₁^2=(2*a*v+2*b-a^2)/56)
    (high : 12*h₂=α*(3*h₁)+β) :
    8*v^2=42*(a-α)*v+42*b-21*a^2-294*β := by
  have H : h₁=v/21 := by linear_combination first/3
  rw [H] at second high
  linear_combination 1176*second-294*high
end PEqualNP.Outside.EqualQuartics238
