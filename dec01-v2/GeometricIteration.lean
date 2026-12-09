import Mathlib

/-! Public scalar estimates for an iteration with a concave one-step error. -/

namespace GeometricIteration

private def q : ℝ := 1 / 2^64
private def a : ℝ := (6031/10000 + 1/100000) / 2^96
private def b : ℝ := (6031/10000 + 1/100000 + 1/2000) / 2^96
private def e : ℝ := 500/2^32

private lemma absorb {x : ℝ} (hx : 0 ≤ x) :
    q * Real.sqrt x + a*x ≤ b*x + e := by
  have hh := Real.sq_sqrt hx
  have hs := sq_nonneg (Real.sqrt x - 1000 * (2:ℝ)^32)
  norm_num [q,a,b,e] at hs ⊢
  nlinarith only [hh, hs]

private theorem step_bound (v : ℕ → ℝ) (L : ℝ) (hn : ∀ j, 0 ≤ v j)
    (hi : v 0 ≤ L)
    (h : ∀ j, v (j+1) ≤ q * Real.sqrt (v j) + a * v j) (j : ℕ) :
    v j ≤ 1 + b^j * L := by
  induction j with
  | zero => simpa using (show v 0 ≤ 1 + L by linarith)
  | succ j ih =>
    have hbudget : e + b ≤ 1 := by norm_num [e,b]
    have hb : 0 ≤ b := by norm_num [b]
    calc
      v (j+1) ≤ b*(v j)+e := (h j).trans (absorb (hn j))
      _ ≤ b*(1+b^j*L)+e := by gcongr
      _ ≤ 1 + b^(j+1)*L := by rw [pow_succ]; linarith only [hbudget]

private theorem grid {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    ∃ j : ℕ, q^(j+1) ≤ p ∧ p ≤ q^j := by
  have hq : 0 < q := by norm_num [q]
  have hqsmall : 2*q ≤ 1 := by norm_num [q]
  have low (j : ℕ) : q^j * (j+1 : ℝ) ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have hj : (0:ℝ) ≤ j := by positivity
      have hfac : q*((j:ℝ)+1+1) ≤ j+1 := by
        calc
          _ ≤ q*(2*((j:ℝ)+1)) := by gcongr <;> linarith
          _ = (2*q)*((j:ℝ)+1) := by ring
          _ ≤ 1*((j:ℝ)+1) := by gcongr
          _ = _ := one_mul _
      calc
        _ = q^j * (q*((j:ℝ)+1+1)) := by ring
        _ ≤ q^j * ((j:ℝ)+1) := by gcongr
        _ ≤ 1 := ih
  obtain ⟨k,hk⟩ := exists_nat_gt (1/p)
  have hbig : 1 < (k:ℝ)*p := (div_lt_iff₀ hp).mp hk
  have hsmall : q^k ≤ p := by
    by_contra! hu
    have hlt : p*((k:ℝ)+1) < q^k*((k:ℝ)+1) :=
      mul_lt_mul_of_pos_right hu (by positivity)
    nlinarith only [low k, hp, hbig, hlt]
  clear hk hbig
  induction k with
  | zero =>
    have hge : 1 ≤ p := by simpa using hsmall
    exact ⟨0, by simpa using (le_trans (show q ≤ 1 by norm_num [q]) hge), by simpa using h1⟩
  | succ k ih =>
    by_cases hle : p ≤ q^k
    · exact ⟨k,hsmall,hle⟩
    · exact ih (le_of_not_ge hle)

/-- A monotone nonnegative rate curve satisfying the one-step estimate on the
geometric grid has a uniform power estimate. Integer powers encode exponent
133/88 without choosing a convention for real powers at the origin. -/
theorem power_bound (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hmono : Monotone f)
    (hf : ∀ p, 0 < p → 0 ≤ f p) (hstart : f 1 ≤ L)
    (hstep : ∀ j : ℕ, f ((1 / 2^64 : ℝ)^(j+1)) ≤
      (1 / 2^64 : ℝ) * Real.sqrt (f ((1 / 2^64 : ℝ)^j)) +
      ((6031/10000 + 1/100000 : ℝ)/2^96) * f ((1 / 2^64 : ℝ)^j))
    {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    (max 0 (f p - 1))^88 ≤ (2:ℝ)^8512 * p^133 * L^88 := by
  obtain ⟨j,hlo,hhi⟩ := grid hp h1
  have hq : 0 < q := by norm_num [q]
  have hb : 0 ≤ b := by norm_num [b]
  have hv := step_bound (fun j => f (q^j)) L
    (fun k => hf _ (pow_pos hq _)) (by simpa using hstart) hstep j
  have hcut : max 0 (f p-1) ≤ b^j*L := by
    apply max_le (by positivity)
    have := hmono hhi
    linarith
  have hpow : b^88 ≤ q^133 := by norm_num [b,q]
  have hscale : q^j ≤ (2:ℝ)^64*p := by
    rw [pow_succ] at hlo
    dsimp [q] at hlo
    norm_num at hlo ⊢
    linarith only [hlo]
  calc
    _ ≤ (b^j*L)^88 := by gcongr
    _ = (b^88)^j*L^88 := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j 88]
    _ ≤ (q^133)^j * L^88 := by gcongr
    _ = (q^j)^133 * L^88 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 133 j]
    _ ≤ ((2:ℝ)^64*p)^133*L^88 := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]

end GeometricIteration
