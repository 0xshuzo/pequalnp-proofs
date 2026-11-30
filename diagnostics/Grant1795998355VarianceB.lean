import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577.Variance
open scoped BigOperators

theorem total_pair_variance {S : Type*} [Fintype S] (f : S → ℝ)
    (centered : ∑ s, f s = 0) :
    ∑ s : S, ∑ t : S, (f s-f t)^2 = 2*(Fintype.card S : ℝ)*∑ s, (f s)^2 := by
  classical
  have ep (s t : S) : (f s-f t)^2 = f s^2 + f t^2 - (2*f s)*f t := by ring
  have row (s : S) : (∑ t : S, (f s-f t)^2) =
      (Fintype.card S : ℝ) * (f s)^2 + ∑ t : S, (f t)^2 := by
    calc
      _ = ∑ t : S, (f s^2 + f t^2 - (2*f s)*f t) :=
        Finset.sum_congr rfl (fun t _ => ep s t)
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, centered]
        simp [nsmul_eq_mul]
  simp_rw [row]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [nsmul_eq_mul] <;> ring

theorem sum_permuted_square {S : Type*} [Fintype S] (p : Equiv.Perm S) (f : S → ℝ) :
    ∑ s : S, f (p s)^2 = ∑ s : S, f s^2 :=
  Equiv.sum_comp p (fun s => f s^2)

noncomputable def meanStep {S A : Type*} [Fintype A] (p : A → Equiv.Perm S) (f : S → ℝ) (s : S) : ℝ :=
  (∑ a : A, (f s + f (p a s))) / (2*(Fintype.card A : ℝ))

theorem local_jensen {S A : Type*} [Fintype A] [Nonempty A]
    (p : A → Equiv.Perm S) (f : S → ℝ) (s : S) :
    4*(Fintype.card A : ℝ)*(meanStep p f s)^2 ≤ ∑ a : A, (f s+f (p a s))^2 := by
  have hp : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
    (fun _ => (1:ℝ)) (fun a => f s+f (p a s))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  unfold meanStep
  rw [div_pow]
  field_simp [ne_of_gt hp]
  nlinarith [mul_nonneg (le_of_lt hp) (sub_nonneg.mpr hs)]

set_option maxHeartbeats 1500000 in
theorem energy_step {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (p : A → Equiv.Perm S) (f : S → ℝ) :
    (4*(Fintype.card A : ℝ)) * (∑ s : S, (meanStep p f s)^2) +
    (∑ s : S, ∑ a : A, (f s-f (p a s))^2) ≤
    (4*(Fintype.card A : ℝ)) * ∑ s : S, (f s)^2 := by
  classical
  have loc (s : S) :
      4*(Fintype.card A : ℝ)*(meanStep p f s)^2 + (∑ a : A, (f s-f (p a s))^2) ≤
        ∑ a : A, (2*f s^2+2*f (p a s)^2) := by
    calc
      _ ≤ (∑ a : A, (f s+f (p a s))^2) + ∑ a : A, (f s-f (p a s))^2 :=
        add_le_add (local_jensen p f s) (le_refl (∑ a : A, (f s-f (p a s))^2))
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
  have summ := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => loc s)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at summ
  refine summ.trans_eq ?_
  rw [Finset.sum_comm]
  have fixed (a : A) : (∑ s : S, (2*f s^2+2*f (p a s)^2)) = 4 * ∑ s : S, f s^2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_permuted_square]
    ring
  simp_rw [fixed]
  simp [nsmul_eq_mul]
  <;> ring

end PEqualNP.Outside.L_meta_32577.Variance
