import PEqualNP.Defs

namespace G239.CenterPowers
open scoped BigOperators

/-- A finite power-sum measure is determined by its first card(T) moments. -/
theorem zero_weights (T : Finset ℝ) (w : ℝ → ℝ)
    (h : ∀ j < T.card, ∑ x ∈ T, w x * x^j = 0) :
    ∀ x ∈ T, w x = 0 := by
  classical
  induction T using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a S outside ih =>
    have inside (j : ℕ) (hj : j < S.card) :
        ∑ x ∈ S, (w x * (x-a)) * x^j = 0 := by
      have h0 := h j (by rw [Finset.card_insert_of_notMem outside]; omega)
      have h1 := h (j+1) (by rw [Finset.card_insert_of_notMem outside]; omega)
      rw [Finset.sum_insert outside] at h0 h1
      calc
        _ = ∑ x ∈ S, (w x * x^(j+1) - a*(w x*x^j)) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = (∑ x ∈ S, w x*x^(j+1)) - a*(∑ x ∈ S, w x*x^j) := by
          rw [Finset.sum_sub_distrib,Finset.mul_sum]
        _ = 0 := by linear_combination h1 - a*h0
    have old (x : ℝ) (hx : x∈S) : w x = 0 := by
      have z:= ih (fun x => w x*(x-a)) inside x hx
      exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (fun eq => outside (eq ▸ hx)))
    have init:=h 0 (by rw [Finset.card_insert_of_notMem outside]; omega)
    have sum0 : ∑ x ∈ S, w x = 0 := Finset.sum_eq_zero (fun x hx => old x hx)
    simp only [Finset.sum_insert outside,pow_zero,mul_one,sum0,add_zero] at init
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | mem
    · exact init
    · exact old _ mem

/-- A distinguished center atom cannot cancel a nonzero multiple of three. -/
theorem distinguished (T : Finset ℝ) (d e : ℝ) (b : ℝ → ℤ) (hd : d∈T)
    (power : ∀ j < T.card, ∑ x ∈ T,
      (((3*b x + (if x=d then 1 else 0) - (if x=e then 1 else 0) : ℤ) : ℝ))*x^j = 0) :
    d=e := by
  classical
  by_contra ne
  have z:=zero_weights T _ power d hd
  have zi : 3*b d+1=0 := by
    exact_mod_cast (show ((3*b d+1 : ℤ):ℝ)=0 by simpa [ne] using z)
  omega

end G239.CenterPowers
