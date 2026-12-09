import Mathlib

namespace ParityTree

/-- A pointwise squared-live lower bound passes to the square of the mean live count. -/
theorem square_mean {I : Type} [Fintype I] (w k charge : I → ℝ)
    (positive : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1)
    (localBound : ∀ i, (k i)^2 ≤ charge i) :
    (∑ i, w i * k i)^2 ≤ ∑ i, w i * charge i := by
  let μ := ∑ i, w i * k i
  have v := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => mul_nonneg (positive i) (sq_nonneg (k i - μ)))
  have expand (i : I) : w i * (k i-μ)^2 =
      w i * (k i)^2 - (w i * k i)*(2*μ) + w i * μ^2 := by ring
  simp_rw [expand] at v
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ←Finset.sum_mul,←Finset.sum_mul,unit] at v
  have hm : μ^2 ≤ ∑ i, w i * (k i)^2 := by
    change 0 ≤ (∑ i, w i*(k i)^2) - μ*(2*μ)+1*μ^2 at v
    nlinarith only [v]
  exact hm.trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (localBound i) (positive i)))

/-- A necessary scalar condition from balanced parity witnesses of size 4^m:
if the quadratic-live lower bound and a uniform G-shrinkage upper both hold at every
power-of-two width and every fixed p, the exponent is at most two. -/
theorem max_shrink_exponent (c G : ℝ)
    (tests : ∀ (m : ℕ) (p : ℝ), 0 < p → p ≤ 1 →
      (p*(2:ℝ)^m)^2 ≤ c*(p^G*((2:ℝ)^m)^2+1)) :
    G ≤ 2 := by
  have rate (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) : p^2 ≤ c*p^G := by
    by_contra! h
    let δ := p^2-c*p^G
    have hδ : 0 < δ := sub_pos.mpr h
    obtain ⟨m,hm⟩ := exists_nat_gt (c/δ)
    have hmc := (div_lt_iff₀ hδ).mp hm
    have growth : ∀ j : ℕ, (j:ℝ)+1 ≤ (2:ℝ)^j := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih =>
        rw [pow_succ,Nat.cast_succ]
        linarith
    have one : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    have size : (m:ℝ) ≤ ((2:ℝ)^m)^2 := by
      nlinarith only [growth m,one,sq_nonneg ((2:ℝ)^m-1)]
    have expensive := mul_le_mul_of_nonneg_right size hδ.le
    have assumption := tests m p hp hp1
    dsimp [δ] at hmc expensive
    nlinarith only [hmc,expensive,assumption]
  by_contra! bad
  let δ := G-2
  have hd : 0 < δ := sub_pos.mpr bad
  let M := max 1 c + 1
  have Mpos : 0 < M := by dsimp [M]; linarith [le_max_left (1:ℝ) c]
  have Mone : 1 ≤ M := by dsimp [M]; linarith [le_max_left (1:ℝ) c]
  let p := (1/M)^(1/δ)
  have hp : 0 < p := Real.rpow_pos_of_pos (by positivity) _
  have hp1 : p ≤ 1 := Real.rpow_le_one (by positivity) (by exact (div_le_one Mpos).mpr Mone) (by positivity)
  have ident : p^δ = 1/M := by
    dsimp only [p]
    rw [←Real.rpow_mul (by positivity),one_div_mul_cancel (ne_of_gt hd),Real.rpow_one]
  have factor : p^G = p^2 * (1/M) := by
    calc
      p^G = p^((2:ℝ)+δ) := by rw [show (2:ℝ)+δ = G by dsimp [δ]; ring]
      _ = p^(2:ℝ)*p^δ := Real.rpow_add hp _ _
      _ = _ := by rw [ident]; norm_cast
  have cost := rate p hp hp1
  rw [factor] at cost
  have impossible : p^2*M ≤ p^2*c := by
    calc
      p^2*M ≤ (c*(p^2*(1/M)))*M := mul_le_mul_of_nonneg_right cost Mpos.le
      _ = p^2*c := by field_simp; ring
  have less : c < M := by dsimp [M]; linarith [le_max_right (1:ℝ) c]
  exact (not_le_of_gt (mul_lt_mul_of_pos_left less (by positivity : 0 < p^2))) impossible

end ParityTree
