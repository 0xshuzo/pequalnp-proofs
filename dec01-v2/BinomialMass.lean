import Mathlib

namespace AndreevFloor.BlockHit

noncomputable def atom (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1-p)/2

noncomputable def dead (p : ℝ) (r : Option Bool) : ℝ := if r = none then 0 else atom p r

theorem atom_total (p : ℝ) : ∑ r : Option Bool, atom p r = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [atom] <;> ring

theorem dead_total (p : ℝ) : ∑ r : Option Bool, dead p r = 1-p := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [dead, atom] <;> ring

noncomputable def allWeight (p : ℝ) (x : Fin b → Option Bool) : ℝ := ∏ j, atom p (x j)
end AndreevFloor.BlockHit
namespace ParityTree
open AndreevFloor.BlockHit

private def aliveSet (r : Fin n → Option Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => r i = none)

/-- Exact probability of a prescribed set of free bits. -/
theorem live_set_mass (p : ℝ) (S : Finset (Fin n)) :
    (∑ r : Fin n → Option Bool, if aliveSet r = S then allWeight p r else 0) =
      p^S.card * (1-p)^(n-S.card) := by
  classical
  let allowed (i : Fin n) (t : Option Bool) := (i ∈ S ↔ t = none)
  let factor (i : Fin n) (t : Option Bool) : ℝ := if allowed i t then atom p t else 0
  have product (r : Fin n → Option Bool) : (∏ i, factor i (r i)) =
      if aliveSet r = S then allWeight p r else 0 := by
    by_cases ok : aliveSet r = S
    · have h (i : Fin n) : allowed i (r i) := by
        dsimp only [allowed]
        rw [←ok]
        simp [aliveSet]
      simp only [factor,h,ite_true,ok,allWeight]
    · have wrong : ∃ i, ¬allowed i (r i) := by
        by_contra! h
        apply ok
        ext i
        simpa [aliveSet] using (h i).symm
      obtain ⟨i,hi⟩ := wrong
      rw [if_neg ok]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [factor,hi])
  simp_rw [←product]
  rw [←Fintype.prod_sum]
  have sums (i : Fin n) : (∑ t, factor i t) = if i ∈ S then p else 1-p := by
    by_cases h : i ∈ S <;> simp [factor,allowed,h,atom] <;> ring
  simp_rw [sums]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
  have l : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have r : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [l,r,Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simp

/-- Exact probability that k of the n independently restricted coordinates survive. -/
theorem live_count_mass (p : ℝ) (n k : ℕ) :
    (∑ r : Fin n → Option Bool, if (aliveSet r).card = k then allWeight p r else 0) =
      (n.choose k : ℝ)*p^k*(1-p)^(n-k) := by
  classical
  let A := (Finset.univ : Finset (Fin n)).powersetCard k
  have choices (r : Fin n → Option Bool) :
      (if (aliveSet r).card = k then allWeight p r else 0) =
      ∑ S ∈ A, if aliveSet r = S then allWeight p r else 0 := by
    by_cases h : (aliveSet r).card = k <;> simp [A,h,Finset.mem_powersetCard]
  simp_rw [choices]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _S ∈ A, p^k*(1-p)^(n-k) := by
      apply Finset.sum_congr rfl
      intro S h
      rw [live_set_mass, (Finset.mem_powersetCard.mp h).2]
    _ = _ := by simp [A,Finset.card_powersetCard,mul_assoc]
end ParityTree
