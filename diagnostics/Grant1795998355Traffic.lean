import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577.Traffic
open scoped BigOperators

theorem sq_path {B : Type*} (p : Finset B) (d : B → ℝ) :
    (∑ b ∈ p, d b)^2 ≤ (p.card : ℝ) * ∑ b ∈ p, (d b)^2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq p (fun _ => (1 : ℝ)) d)

theorem traffic {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (paths : A → Finset B) (L K : ℕ)
    (lengths : ∀ a, (paths a).card ≤ L)
    (loads : ∀ b, (Finset.univ.filter (fun a => b ∈ paths a)).card ≤ K)
    (d : B → ℝ) :
    (∑ a, (∑ b ∈ paths a, d b)^2) ≤ (L : ℝ) * K * ∑ b, (d b)^2 := by
  classical
  have expand (a : A) : (∑ b ∈ paths a, (d b)^2) =
      ∑ b : B, if b ∈ paths a then (d b)^2 else 0 := by
    rw [← Finset.sum_filter]
    simp
  have gather (b : B) : (∑ a : A, if b ∈ paths a then (d b)^2 else 0) =
      ((Finset.univ.filter (fun a => b ∈ paths a)).card : ℝ) * (d b)^2 := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ ≤ ∑ a : A, (L : ℝ) * ∑ b ∈ paths a, (d b)^2 := by
      apply Finset.sum_le_sum
      intro a _
      exact (sq_path (paths a) d).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast lengths a) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = (L : ℝ) * ∑ b : B, ((Finset.univ.filter (fun a => b ∈ paths a)).card : ℝ) * (d b)^2 := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [expand]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun b _ => gather b)
    _ ≤ (L : ℝ) * ∑ b : B, (K : ℝ) * (d b)^2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast loads b) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

theorem repair_code_bound {A E S : Type*} [Fintype A] [Fintype E] [Fintype S]
    (code : A → S × (Fin 6 → Option E) × Bool) (injective : Function.Injective code) :
    Fintype.card A ≤ Fintype.card S * ((Fintype.card E + 1)^6 * 2) := by
  simpa using Fintype.card_le_of_injective code injective

end PEqualNP.Outside.L_meta_32577.Traffic
