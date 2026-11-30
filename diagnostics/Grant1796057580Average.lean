import PEqualNP.Defs
import PEqualNP.Defs.ComparatorBank
import Mathlib.Tactic
namespace PEqualNP.Outside.L_meta_95798
open scoped BigOperators
namespace Local.Sorting32Average

variable {r : ℕ}

theorem count_three {Ω : Type*} [Fintype Ω] (a b : Ω ≃ Ω) (separates : Ω → ℕ)
    (h : ∀ π, 2 ≤ separates π + separates (a π) + separates (b π)) :
    2 * Fintype.card Ω ≤ 3 * ∑ π, separates π := by
  classical
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun π _ => h π)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, a.sum_comp, b.sum_comp] at hsum
  simp at hsum
  omega

def permutePositions (τ : Equiv.Perm (Fin (r+1))) :
    Equiv.Perm (Equiv.Perm (Fin (r+1))) where
  toFun π := τ.trans π
  invFun π := τ.symm.trans π
  left_inv π := by ext i; simp
  right_inv π := by ext i; simp

def choiceCount (s : Fin r) : ℕ := r - s.val

theorem sum_reroot {Ω A : Type*} [Fintype Ω] [Fintype A]
    (move : A → Ω ≃ Ω) (f : Ω → ℕ) :
    (∑ π, ∑ a, f (move a π)) = Fintype.card A * ∑ π, f π := by
  classical
  rw [Finset.sum_comm]
  simp [Equiv.sum_comp]

theorem rank_from_pair_counts {Ω A : Type*} [Fintype Ω] [Fintype A]
    (D : ℕ) (num : Fintype.card A = D - 1) (charge : Ω → ℕ) (diff : Ω → A → ℕ)
    (triple : ∀ a, 2 * Fintype.card Ω ≤ 3 * ∑ π, diff π a)
    (decisions : 2 * (∑ π, ∑ a, diff π a) ≤ D * ∑ π, charge π) :
    4 * (D - 1) * Fintype.card Ω ≤ 3 * D * ∑ π, charge π := by
  classical
  calc
    4 * (D - 1) * Fintype.card Ω = 2 * ∑ _ : A, (2 * Fintype.card Ω) := by
      simp [num] <;> ring
    _ ≤ 2 * ∑ a, (3 * ∑ π, diff π a) :=
      Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun a _ => triple a)
    _ = 3 * (2 * ∑ π, ∑ a, diff π a) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      ring
    _ ≤ 3 * (D * ∑ π, charge π) := Nat.mul_le_mul_left 3 decisions
    _ = _ := by ring

def rankWeight (s : Fin r) : ℚ :=
  4 * ((choiceCount s - 1 : ℕ) : ℚ) / (3 * (choiceCount s : ℚ))

def halfBound (r : ℕ) : ℚ :=
  (4 / 3 : ℚ) * ((r : ℚ) - ((List.range r).map (fun s => (1 : ℚ) / ((s + 1 : ℕ) : ℚ))).sum)

theorem weights_total (r : ℕ) : (∑ s : Fin r, rankWeight s) = halfBound r := by
  induction r with
  | zero => simp [halfBound]
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    have shift (s : Fin r) : rankWeight s.succ = rankWeight s := by
      simp [rankWeight, choiceCount, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    simp_rw [shift]
    rw [ih]
    have nz : (r : ℚ) + 1 ≠ 0 := by positivity
    simp [rankWeight, choiceCount, halfBound, List.range_succ, Nat.cast_succ] <;>
      field_simp <;> ring

private theorem sum_charges {Ω : Type*} [Fintype Ω] (charge : Fin r → Ω → ℕ)
    (h : ∀ s, 4 * (choiceCount s - 1) * Fintype.card Ω ≤
      3 * choiceCount s * ∑ π, charge s π) :
    halfBound r * Fintype.card Ω ≤ ∑ π, ∑ s, (charge s π : ℚ) := by
  classical
  have point (s : Fin r) : rankWeight s * Fintype.card Ω ≤ ∑ π, (charge s π : ℚ) := by
    have hd : 0 < choiceCount s := by unfold choiceCount; omega
    have hpos : (0 : ℚ) < 3 * (choiceCount s : ℚ) := by positivity
    have hr : (4 : ℚ) * ((choiceCount s - 1 : ℕ) : ℚ) * Fintype.card Ω ≤
        3 * (choiceCount s : ℚ) * ∑ π, (charge s π : ℚ) := by exact_mod_cast h s
    rw [rankWeight, div_mul_eq_mul_div, div_le_iff₀ hpos]
    simpa only [mul_comm (∑ π, (charge s π : ℚ))] using hr
  calc
    halfBound r * Fintype.card Ω ≤ (∑ s, rankWeight s) * Fintype.card Ω :=
      by rw [weights_total]
    _ = ∑ s, rankWeight s * Fintype.card Ω := Finset.sum_mul ..
    _ ≤ ∑ s, ∑ π, (charge s π : ℚ) := Finset.sum_le_sum fun s _ => point s
    _ = _ := Finset.sum_comm

theorem some_size_ge_seventy {Ω : Type*} [Fintype Ω] [Nonempty Ω] (size : Ω → ℕ)
    (ors ands : Fin r → Ω → ℕ)
    (hor : ∀ s, 4 * (choiceCount s - 1) * Fintype.card Ω ≤
      3 * choiceCount s * ∑ π, ors s π)
    (hand : ∀ s, 4 * (choiceCount s - 1) * Fintype.card Ω ≤
      3 * choiceCount s * ∑ π, ands s π)
    (disjoint : ∀ π, (∑ s, ors s π) + (∑ s, ands s π) ≤ size π) :
    ∃ π, halfBound r + halfBound r ≤ (size π : ℚ) := by
  classical
  by_contra! small
  have cap (π : Ω) : (∑ s, (ors s π : ℚ)) + (∑ s, (ands s π : ℚ)) <
      halfBound r + halfBound r := by
    have inc : (∑ s, (ors s π : ℚ)) + (∑ s, (ands s π : ℚ)) ≤ (size π : ℚ) := by
      exact_mod_cast disjoint π
    exact lt_of_le_of_lt inc (small π)
  have total := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    (fun π _ => cap π)
  rw [Finset.sum_add_distrib] at total
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  nlinarith only [total, sum_charges ors hor, sum_charges ands hand]

end Local.Sorting32Average
end PEqualNP.Outside.L_meta_95798
