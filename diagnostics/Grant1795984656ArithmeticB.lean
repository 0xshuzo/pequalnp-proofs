import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60340
theorem barrier {v h j s i o : ℕ}
    (jpos : 0<j) (odd : h % 2 = 1) (atJ : j*i+o ≤ j*s) (atH : h*s < h*i+o)
    (parity : (s+i+o)%2 = 0) (volume : s+i+3*o ≤ v) :
    3*h+7 ≤ v ∧ (v=3*h+7 → s=1 ∧ i=0 ∧ o=h+2 ∧ s+i+3*o=v) := by
  have pos : i<s := by
    by_contra! rev
    have u := Nat.mul_le_mul_left j rev
    have eo : o=0 := by omega
    have eq : s=i := by
      by_contra! ne
      have strict := Nat.mul_lt_mul_of_pos_left (show s < i by omega) jpos
      omega
    subst s; omega
  have dif : h*s = h*i+h*(s-i) := by
    rw [← Nat.mul_add]; congr 1; omega
  have bound : h*(s-i)<o := by omega
  have gp : (h*(s-i))%2 = (s-i)%2 := by rw [Nat.mul_mod,odd]; simp
  have add : h*(s-i)+2 ≤ o := by omega
  have mh := Nat.mul_le_mul_left h (show 1≤s-i by omega)
  have two : h+2≤o := by simpa using (show h*1+2≤o by omega)
  constructor
  · omega
  · intro eq; omega
end PEqualNP.Outside.L_meta_60340
