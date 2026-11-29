import Mathlib

noncomputable section
namespace LeaderLoss
open Finset
open scoped BigOperators

def num (d q : ℝ) := 125*q-5*d^2
def ratio (d q : ℝ) := num d q/(25+d)^2
def squash (x : ℝ) := x/(1+x)
def loss (d q : ℝ) := squash (ratio d q)
def ceilingLoss (t : ℝ) := 5*t^2/(5*t^2+4*(t+1))
def singleton (t : ℝ) := loss t (t^2)

theorem maxLoss {d q t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t)
    (valid : 0 ≤ num d q) (bounded : q ≤ t*d) : loss d q ≤ ceilingLoss t := by
  have pos : 0 < (25+d)^2 := by positivity
  have nr : 0 ≤ ratio d q := div_nonneg valid pos.le
  have cp : 0 < 5*t^2+4*(t+1) := by positivity
  have rp : 0 < 1+ratio d q := by linarith
  unfold loss squash ceilingLoss
  rw [div_le_div_iff₀ rp cp]
  suffices h : ratio d q*(4*(t+1)) ≤ 5*t^2 by nlinarith only [h]
  unfold ratio
  rw [div_mul_eq_mul_div, div_le_iff₀ pos]
  have b := mul_le_mul_of_nonneg_right bounded (show 0 ≤ 125*(4*(t+1)) by positivity)
  unfold num
  nlinarith only [b,sq_nonneg (25*t-(t+2)*d)]

/-- A tariff pays for a shore leader, one ticket for a singleton and at least
two for a group with additional cells. -/
theorem charge {g h price lambda mu refund l : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (um : 0 ≤ mu) (ug : n=1 → l ≤ g) (uh : l ≤ h)
    (one : g ≤ lambda*price+mu+refund) (many : h ≤ lambda*price+2*mu+refund) :
    l ≤ lambda*price+mu*(n:ℝ)+refund := by
  by_cases e : n=1
  · simpa [e] using (ug e).trans one
  · have two : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith only [mul_le_mul_of_nonneg_left two um,many,uh]

end LeaderLoss
