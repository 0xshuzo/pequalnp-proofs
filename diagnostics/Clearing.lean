import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_239.Clearing
variable {K : Type*} [Field K]

def cubicRow (a b c u v w : K) : K := b^2*c^2*u + a^2*c^2*v + a^2*b^2*w

theorem transport (r s a b c d e f u v w : K)
    (ha : r*d=s*a) (hb : r*e=s*b) (hc : r*f=s*c) :
    r^4*cubicRow d e f u v w = s^4*cubicRow a b c u v w := by
  unfold cubicRow
  calc
    _ = (r*e)^2*(r*f)^2*u + (r*d)^2*(r*f)^2*v + (r*d)^2*(r*e)^2*w := by ring
    _ = _ := by rw [ha,hb,hc]; ring

theorem change_anchor (r s a b c d e f u v w : K) (hr : r ≠ 0)
    (ha : r*d=s*a) (hb : r*e=s*b) (hc : r*f=s*c)
    (z : cubicRow a b c u v w = 0) : cubicRow d e f u v w = 0 := by
  have h := transport r s a b c d e f u v w ha hb hc
  rw [z,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hr)

theorem geometric_row {n : ℕ} (v : Fin (n+1) → K) (c t : K) (a : ℕ → K)
    (agree : ∀ i : Fin (n+1), a i=t*c^(i:ℕ))
    (annihilator : (∑ i : Fin (n+1), v i * a i) = 0)
    (outside : (∑ i : Fin (n+1), v i * c^(i:ℕ)) ≠ 0) :
    t = 0 := by
  have h : t * (∑ i : Fin (n+1), v i * c^(i:ℕ)) = 0 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i : Fin (n+1), v i * a i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [agree i]
        ring
      _ = 0 := annihilator
  exact (mul_eq_zero.mp h).resolve_right outside

end PEqualNP.Outside.L_gct_239.Clearing
