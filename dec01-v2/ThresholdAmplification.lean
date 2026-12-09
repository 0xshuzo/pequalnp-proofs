import Mathlib

namespace MatchingRectangleFloor.ThresholdAmplification

def step (q : ℚ) : ℚ := 3*q^2-2*q^3

def err (q : ℚ) : ℕ → ℚ
  | 0 => q
  | i+1 => step (err q i)

private theorem closed {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) :
    0 ≤ step q ∧ step q ≤ q := by
  constructor
  · unfold step
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 3-2*q by linarith)]
  · unfold step
    nlinarith [mul_nonneg (mul_nonneg hq (show 0 ≤ 1-q by linarith)) (show 0 ≤ 1-2*q by linarith)]

private theorem valid {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) (i : ℕ) :
    0 ≤ err q i ∧ err q i ≤ 1/2 := by
  induction i with
  | zero => exact ⟨hq,hb⟩
  | succ i ih => exact ⟨(closed ih.1 ih.2).1, (closed ih.1 ih.2).2.trans ih.2⟩

private theorem bias {q : ℚ} (hq : 1/4 ≤ q) (hb : q ≤ 1/2) :
    (11/8)*(1/2-q) ≤ 1/2-step q := by
  unfold step
  nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 1/2-q by linarith) (show 0 ≤ 3/4-q by linarith))
    (show 0 ≤ q-1/4 by linarith)]

private theorem first_phase {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) (i : ℕ) :
    err q i ≤ 1/4 ∨ (11/8 : ℚ)^i*(1/2-q) ≤ 1/2-err q i := by
  induction i with
  | zero => right; simp [err]
  | succ i ih =>
    obtain ⟨h0,h1⟩ := valid hq hb i
    by_cases small : err q i ≤ 1/4
    · exact Or.inl ((closed h0 h1).2.trans small)
    · have h := ih.resolve_left small
      have b := bias (le_of_not_ge small) h1
      right
      change _ ≤ 1/2-step (err q i)
      rw [pow_succ]
      nlinarith

private theorem second_phase {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) (i t : ℕ) :
    3*err q (i+t) ≤ (3*err q i)^(2^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hz,_⟩ := valid hq hb (i+t)
    have hp : 0 ≤ 3*err q (i+t) := by linarith
    have bound := mul_self_le_mul_self hp ih
    change 3*step (err q (i+t)) ≤ (3*err q i)^(2^(t+1))
    rw [pow_succ 2, pow_mul, pow_two]
    unfold step
    nlinarith [mul_nonneg (sq_nonneg (err q (i+t))) hz]

/-- Each starting error at least `1/(4m)` below one half becomes smaller
than `2^(-m)` using `4h+2` recursive majorities, for every `m ≤ 2^h`. -/
theorem amplified (m h : ℕ) (hm : 0 < m) (hh : m ≤ 2^h)
    (q : ℚ) (hq : 0 ≤ q) (start : 4*(m:ℚ)*(1/2-q) ≥ 1) :
    (2:ℚ)^m * err q (3*h+(h+2)) < 1 := by
  have p : 0 < (m:ℚ) := by exact_mod_cast hm
  have hb : q ≤ 1/2 := by
    by_contra ng
    have hn := mul_neg_of_pos_of_neg (show 0 < 4*(m:ℚ) by positivity) (show 1/2-q < 0 by linarith)
    linarith
  have head : err q (3*h) ≤ 1/4 := by
    rcases first_phase hq hb (3*h) with ok | budget
    · exact ok
    · have base : (2:ℚ) ≤ (11/8:ℚ)^3 := by norm_num
      have a : (m:ℚ) ≤ (2:ℚ)^h := by exact_mod_cast hh
      have grow := (a.trans (pow_le_pow_left₀ (by norm_num) base h))
      rw [←pow_mul] at grow
      have scale := mul_le_mul_of_nonneg_right grow (show 0 ≤ 1/2-q by linarith)
      linarith
  have tail := second_phase hq hb (3*h) (h+2)
  have sane := valid hq hb (3*h)
  have monot := pow_le_pow_left₀ (show 0 ≤ 3*err q (3*h) by linarith [sane.1])
    (show 3*err q (3*h) ≤ (3:ℚ)/4 by linarith) (2^(h+2))
  have space : 4*m ≤ 2^(h+2) := by rw [pow_add]; omega
  have decrease := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num : (3:ℚ)/4 ≤ 1) space
  have bound : 3*err q (3*h+(h+2)) ≤ (1/2:ℚ)^m := by
    apply ((tail.trans monot).trans decrease).trans
    rw [pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num
  have prod := mul_le_mul_of_nonneg_left bound (show 0 ≤ (2:ℚ)^m by positivity)
  rw [←mul_pow] at prod
  norm_num at prod
  linarith

end MatchingRectangleFloor.ThresholdAmplification
