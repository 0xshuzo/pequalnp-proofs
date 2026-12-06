import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_285

theorem quad_core (a c D x y : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (h : a * x ^ 2 + c * y ^ 2 ≤ D * (x * y)) : 4 * c * a ≤ D ^ 2 := by
  have h0 : 0 ≤ a * x ^ 2 + c * y ^ 2 := by positivity
  have h1 : (a * x ^ 2 + c * y ^ 2) ^ 2 ≤ (D * (x * y)) ^ 2 := by
    exact pow_le_pow_left₀ h0 h 2
  have h2 : 4 * c * a * (x * y) ^ 2 ≤ D ^ 2 * (x * y) ^ 2 := by
    nlinarith [sq_nonneg (a * x ^ 2 - c * y ^ 2)]
  have hxy : 0 < (x * y) ^ 2 := by positivity
  exact le_of_mul_le_mul_right h2 hxy

end PEqualNP.Outside.L_clb_285

theorem PEqualNP.Outside.L_clb_285 :
∀ N s t : ℕ, s+2 ≤ N → ∀ (q eta : ℝ), 0 < q → q < 1 → eta ≤ 1 →
  ∀ b : Fin t → ℕ → ℕ,
  let B := fun j => ∑ i : Fin t, b i j
  let w := fun j => q^j*(1-q)^(N-j)
  (∀ j < s+1, N.choose j ≤ B j) →
  (∑ i : Fin t, ∑ j ∈ Finset.range (N+1), (b i j : ℝ)*w j) ≤
    eta*(∑ j ∈ Finset.range (s+2), (N.choose j : ℝ)*w j) →
  4*(1-eta)*(N.choose s : ℝ)*(B (s+2) : ℝ) ≤
    (eta*(N.choose (s+1) : ℝ)-(B (s+1) : ℝ))^2 := by
  intro N s t hN q eta hq0 hq1 heta b B w hcov hsum
  have hp : 0 < 1 - q := by linarith
  have hw : ∀ j, 0 ≤ w j := fun j => by positivity

  have hswap : (∑ i : Fin t, ∑ j ∈ Finset.range (N+1), (b i j : ℝ)*w j)
      = ∑ j ∈ Finset.range (N+1), (B j : ℝ) * w j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [B, Nat.cast_sum, Finset.sum_mul]
  rw [hswap] at hsum
  have hsub : ∑ j ∈ Finset.range (s+3), (B j : ℝ) * w j
      ≤ ∑ j ∈ Finset.range (N+1), (B j : ℝ) * w j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j _ _; exact mul_nonneg (Nat.cast_nonneg _) (hw j)
  have hlow : ∑ j ∈ Finset.range (s+1), (N.choose j : ℝ) * w j
      ≤ ∑ j ∈ Finset.range (s+1), (B j : ℝ) * w j := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcov j hj) (hw j)
  have hS : (N.choose s : ℝ) * w s ≤ ∑ j ∈ Finset.range (s+1), (N.choose j : ℝ) * w j := by
    rw [Finset.sum_range_succ]
    have : 0 ≤ ∑ j ∈ Finset.range s, (N.choose j : ℝ) * w j :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j))
    linarith
  rw [show s + 3 = s + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ] at hsub
  rw [Finset.sum_range_succ (fun j => (N.choose j : ℝ) * w j) (s+1)] at hsum
  set S := ∑ j ∈ Finset.range (s+1), (N.choose j : ℝ) * w j
  set T := ∑ j ∈ Finset.range (s+1), (B j : ℝ) * w j
  have hS0 : 0 ≤ (N.choose s : ℝ) * w s := mul_nonneg (Nat.cast_nonneg _) (hw s)
  have key : (B (s+2) : ℝ) * w (s+2) + (1 - eta) * ((N.choose s : ℝ) * w s)
      ≤ (eta * (N.choose (s+1) : ℝ) - (B (s+1) : ℝ)) * w (s+1) := by
    have h1 : (1 - eta) * ((N.choose s : ℝ) * w s) ≤ (1 - eta) * S :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, N = s + 2 + m := ⟨N - (s+2), by omega⟩
  have e0 : w s = q^s*(1-q)^m * (1-q)^2 := by
    simp only [w]; rw [show s + 2 + m - s = m + 2 by omega]; ring
  have e1 : w (s+1) = q^s*(1-q)^m * (q*(1-q)) := by
    simp only [w]; rw [show s + 2 + m - (s+1) = m + 1 by omega]; ring
  have e2 : w (s+2) = q^s*(1-q)^m * q^2 := by
    simp only [w]; rw [show s + 2 + m - (s+2) = m by omega]; ring
  rw [e0, e1, e2] at key
  have hu : 0 < q^s*(1-q)^m := by positivity
  have key2 : (B (s+2) : ℝ) * q^2 + ((1 - eta) * (Nat.choose (s+2+m) s : ℝ)) * (1-q)^2
      ≤ (eta * (Nat.choose (s+2+m) (s+1) : ℝ) - (B (s+1) : ℝ)) * (q*(1-q)) := by
    have := key
    have h' : q^s*(1-q)^m * ((B (s+2) : ℝ) * q^2 + ((1 - eta) * (Nat.choose (s+2+m) s : ℝ)) * (1-q)^2)
      ≤ q^s*(1-q)^m * ((eta * (Nat.choose (s+2+m) (s+1) : ℝ) - (B (s+1) : ℝ)) * (q*(1-q))) := by
      linarith
    exact le_of_mul_le_mul_left h' hu
  have := PEqualNP.Outside.L_clb_285.quad_core (B (s+2) : ℝ) ((1 - eta) * (Nat.choose (s+2+m) s : ℝ)) _ q (1-q)
    (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hq0 hp key2
  linarith
