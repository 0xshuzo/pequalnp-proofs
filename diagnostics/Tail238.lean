import PEqualNP.Defs
namespace PEqualNP.Outside.Tail238

/-- Two isolated frequencies give either immediately different first transported moments,
or a double root of the two-pole recurrence. The three binomial prices exclude that root. -/
theorem terminal {K : Type*} [Field K] (a b x y₀ y₁ y₂ : K)
    (unit : a≠0 ∨ b≠0) (good : (90:K)≠0) (agree : a*x=b*x)
    (transport : y₂=(a+b)*y₁-a*b*y₀)
    (price₀ : y₀=2730*x) (price₁ : y₁=3360*(a*x)) (price₂ : y₂=4080*(a^2*x)) :
    x=0 := by
  by_contra nx
  have ab : a=b := mul_right_cancel₀ nx agree
  subst b
  have anu : a≠0 := unit.elim id id
  have prod : (90:K)*a^2*x=0 := by
    rw [price₀,price₁,price₂] at transport
    linear_combination transport
  exact (mul_ne_zero (mul_ne_zero good (pow_ne_zero _ anu)) nx) prod

theorem good_prime : (90:ZMod 23)≠0 := by decide +kernel

/-- In the order pattern (2,2,3) the apparently free common third moment is rational.
The coefficients A through H are the signed quartic recurrence coefficients. -/
theorem rational223 (A B C D E F G H sumRoots : ℚ) (z v : ℝ)
    (M₄ M₅ N₅ u : ℝ)
    (pa : M₄=A*z+B) (qa : M₄=E*z+F)
    (p5 : M₅=A*M₄+B*z+C) (q5 : N₅=E*M₄+F*z+G)
    (scale : u=M₅-N₅) (nz : u≠0)
    (next : u*v=(A*M₅+B*M₄+C*z+D)-(E*N₅+F*M₄+G*z+H))
    (linearJet : 2*v+8*z=9*sumRoots) : ∃ t : ℚ, z=(t:ℝ) := by
  by_cases same : A=E
  · subst E
    have bf : (B:ℝ)=(F:ℝ) := by linarith
    have bfq : B=F := by exact_mod_cast bf
    subst F
    have uu : u=(C:ℝ)-G := by linarith
    have cg : C-G≠0 := by
      intro eq
      apply nz
      rw [uu]
      exact_mod_cast eq
    refine ⟨(9*sumRoots-2*A-2*(D-H)/(C-G))/10,?_⟩
    push_cast
    have den : (C:ℝ)-G≠0 := by exact_mod_cast cg
    field_simp [den]
    nlinarith [congrArg (fun t : ℝ => A*t) scale,
      congrArg (fun t : ℝ => v*t) uu,congrArg (fun t : ℝ => A*t) uu,
      congrArg (fun t : ℝ => t*((C:ℝ)-G)) linearJet]
  · have den : (A:ℝ)-(E:ℝ)≠0 := by exact_mod_cast sub_ne_zero.mpr same
    refine ⟨(F-B)/(A-E),?_⟩
    push_cast
    apply (eq_div_iff den).2
    linarith

end PEqualNP.Outside.Tail238
