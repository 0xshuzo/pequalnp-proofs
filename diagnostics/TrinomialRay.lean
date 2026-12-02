import PEqualNP.Defs
namespace PEqualNP.Outside.Trinomial238
/-- Fixed three-root highest cuband supplies the rational first logarithmic jet. -/
theorem rational (A B C E F G T : ℚ) (s z m p q δ : ℝ)
    (p3 : m=A*s+B) (q3 : m=E*s+F)
    (p4 : p=A*m+B*s+C) (q4 : q=E*m+F*s+G)
    (scale : δ=p-q) (nz : δ≠0)
    (p5 : δ*z=(A*p+B*m+C*s)-(E*q+F*m+G*s))
    (linearJet : z+5*s=5*T) : ∃ a b:ℚ,s=(a:ℝ) ∧ z=(b:ℝ) := by
  suffices hh : ∃ a:ℚ,s=(a:ℝ) by
    obtain ⟨a,ha⟩ := hh
    refine ⟨a,5*T-5*a,ha,?_⟩
    push_cast
    linarith
  by_cases same : A=E
  · subst E
    have bf : (B:ℝ)=(F:ℝ) := by linarith
    have bfq : B=F := by exact_mod_cast bf
    subst F
    have dk : δ=(C:ℝ)-G := by linarith
    have zz : z=(A:ℝ)+s := by
      apply mul_left_cancel₀ nz
      calc
        δ*z=(A*p+B*m+C*s)-(A*q+B*m+G*s) := p5
        _=A*(p-q)+(C-G)*s := by ring
        _=δ*(A+s) := by rw [←scale,←dk];ring
    refine ⟨(5*T-A)/6,?_⟩
    push_cast
    linarith
  · have den : (A:ℝ)-(E:ℝ)≠0 := by exact_mod_cast sub_ne_zero.mpr same
    refine ⟨(F-B)/(A-E),?_⟩
    push_cast
    apply (eq_div_iff den).mpr
    linarith
end PEqualNP.Outside.Trinomial238
