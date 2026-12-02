import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_230.Ratios
noncomputable section

def arrows (a b c d : ℂ) : Prop :=
  (a+b)*(a+c)*(a+d)=0 ∧ (b+a)*(b+c)*(b+d)=0 ∧
  (c+a)*(c+b)*(c+d)=0 ∧ (d+a)*(d+b)*(d+c)=0

def exceptional (a b c d : ℂ) : Prop :=
  (a = b ∧ b = c ∧ c = -d) ∨ (a = b ∧ b = d ∧ d = -c) ∨
  (a = c ∧ c = d ∧ d = -b) ∨ (b = c ∧ c = d ∧ d = -a)

theorem oppositeCase (a b c d : ℂ) (ab : a+b=0) (total : a+b+c+d≠0)
    (hc : (c+a)*(c+b)*(c+d)=0) (hd : (d+a)*(d+b)*(d+c)=0) :
    (c=a ∧ d=a) ∨ (c=b ∧ d=b) := by
  have nc : c+d≠0 := by intro h;apply total;linear_combination ab+h
  have nd : d+c≠0 := by simpa [add_comm] using nc
  have ac := (mul_eq_zero.mp hc).resolve_right nc
  have ad := (mul_eq_zero.mp hd).resolve_right nd
  rcases mul_eq_zero.mp ac with hca|hcb <;> rcases mul_eq_zero.mp ad with hda|hdb
  · right;constructor
    · linear_combination hca-ab
    · linear_combination hda-ab
  · exfalso;apply nc;linear_combination hca+hdb-ab
  · exfalso;apply nc;linear_combination hcb+hda-ab
  · left;constructor
    · linear_combination hcb-ab
    · linear_combination hdb-ab

theorem signs (a b c d : ℂ) (h : arrows a b c d) (total : a+b+c+d≠0) :
    exceptional a b c d := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  rcases mul_eq_zero.mp ha with h | ad
  · rcases mul_eq_zero.mp h with ab | ac
    · obtain z|z := oppositeCase a b c d ab total hc hd
      · exact Or.inr (Or.inr (Or.inl ⟨z.1.symm,z.1.trans z.2.symm,by linear_combination z.2+ab⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨z.1.symm,z.1.trans z.2.symm,by linear_combination z.2+ab⟩))
    · have sum : a+c+b+d ≠0 := by simpa [add_assoc,add_comm,add_left_comm] using total
      obtain z|z := oppositeCase a c b d ac sum
        (by simpa [mul_assoc,mul_comm,mul_left_comm] using hb)
        (by simpa [mul_assoc,mul_comm,mul_left_comm] using hd)
      · exact Or.inr (Or.inl ⟨z.1.symm,z.1.trans z.2.symm,by linear_combination z.2+ac⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨z.1,z.2.symm,by linear_combination z.2+ac⟩))
  · have sum : a+d+b+c ≠0 := by simpa [add_assoc,add_comm,add_left_comm] using total
    obtain z|z := oppositeCase a d b c ad sum
      (by simpa [mul_assoc,mul_comm,mul_left_comm] using hb)
      (by simpa [mul_assoc,mul_comm,mul_left_comm] using hc)
    · exact Or.inl ⟨z.1.symm,z.1.trans z.2.symm,by linear_combination z.2+ad⟩
    · exact Or.inr (Or.inr (Or.inr ⟨z.1.trans z.2.symm,z.2,by linear_combination ad⟩))

-- The two displayed equations are the triangle- and full-determinant consequences
-- of rank at most two of the hollow matrix with complementary pair sums.
theorem classify (a b c d : ℂ) (nz : a*b*c*d ≠ 0) (h : arrows a b c d)
    (det : (a+b+c+d)*(a*b*c+a*b*d+a*c*d+b*c*d)=4*a*b*c*d) : exceptional a b c d := by
  apply signs a b c d h
  intro total
  rw [total,zero_mul] at det
  apply nz
  linear_combination -det/4

end
end PEqualNP.Outside.L_gct_230.Ratios
