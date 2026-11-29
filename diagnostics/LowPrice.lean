import Mathlib

namespace LowPrice
/-- With physical multiplicity at most nine, q is the sum of the
squares of excesses of at most eight, while d is their sum. -/
theorem anyRow {d q : ℚ} (bound : q ≤ 8*d) :
    10*(125*q-5*d^2) < 9*((25+d)^2+125*q-5*d^2) := by
  nlinarith [sq_nonneg (28*d-550)]

/-- A row with u repeated cells all of multiplicity six has d=5u and q=25u. -/
theorem sixRow (u : ℚ) :
    20*(125*u-5*u^2) < 17*((5+u)^2+125*u-5*u^2) := by
  nlinarith [sq_nonneg (64*u-205)]

theorem largeShore {active high : ℕ} (sub : high ≤ active) (small : high ≤ 7)
    (price : 280 ≤ 18*high+17*(active-high)) : 17 ≤ active := by omega

theorem otherShore {active : ℕ} (price : 140 ≤ 9*active) : 16 ≤ active := by omega

/-- The fees of at least 13 independent heavy singleton components
already exceed the entire pair budget even after a full 3-by-2 block. -/
theorem ledger {single : ℕ} {outside block : ℤ} (n : 13 ≤ single)
    (lo : (15:ℤ)*single ≤ outside) (refund : -36 ≤ block)
    (budget : outside+block ≤ 136) : False := by omega

end LowPrice
