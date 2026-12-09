import Mathlib
namespace MatchingRectangleFloor.BoundedFaces
open Finset
/-- Bounded part of a two-level truncation. Every orientation may select a different
row event and every accepted row may receive a different signed multiplier. -/
theorem bounded {I J : Type} [Fintype J] (w : I→ℚ) (K R : ℚ)
    (nonnegative : ∀i,0≤w i) (kp : 0≤K)
    (price : ∀A : Finset I,(∑i∈A,w i)^2 ≤ R*(A.card:ℚ))
    (A : J→Finset I) (u : J→I→ℚ) (small : ∀j i,|u j i|≤K) :
    (∑j,∑i∈A j,w i*u j i)^2 ≤ (Fintype.card J:ℚ)*K^2*R*(∑j,((A j).card:ℚ)) := by
  classical
  let v := fun j => ∑i∈A j,w i*u j i
  have each (j) : |v j|≤K*∑i∈A j,w i := by
    apply (abs_sum_le_sum_abs ..).trans
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (nonnegative i),mul_comm K]
    exact mul_le_mul_of_nonneg_left (small j i) (nonnegative i)
  have square (j) : (v j)^2≤K^2*R*((A j).card:ℚ) := by
    have sq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg kp (sum_nonneg (fun i _ => nonnegative i)))).mpr (each j)
    rw [sq_abs,mul_pow] at sq
    exact sq.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (price (A j)) (sq_nonneg K))
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℚ)) v
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
  have z := sum_le_sum (s:=univ) (fun j _ => square j)
  rw [←mul_sum] at z
  have total := cs.trans (mul_le_mul_of_nonneg_left z (by positivity))
  simpa only [mul_assoc] using total

/-- Combine the bounded term, the discarded large amplitudes, and the high-mode
Gram contribution using rational data and no choice of square roots. -/
theorem combine (s t u c B T G : ℚ) (p : s^2≤c*B) (q : t^2≤c*T) (r : u^2≤c*G) :
    (s+t+u)^2≤3*c*(B+T+G) := by
  nlinarith only [p,q,r,sq_nonneg (s-t),sq_nonneg (s-u),sq_nonneg (t-u)]
end MatchingRectangleFloor.BoundedFaces
