import Mathlib

namespace AdaptivePairPostman

theorem privatePathConstant (selected : Nat → Bool) (edges : Nat)
    (internal : ∀ j, j + 1 < edges → selected j = selected (j+1)) :
    ∀ j, j < edges → selected j = selected 0 := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    exact (internal j h).symm.trans (ih (by omega))

variable {E : Type*} [DecidableEq E]

def penalty (allowed : Finset E) (B : ℤ) (e : E) : ℤ :=
  if e ∈ allowed then 0 else B

def reward (allowed : Finset E) (w : E → ℤ) (e : E) : ℤ :=
  if e ∈ allowed then w e else 0

def cost (allowed : Finset E) (w : E → ℤ) (B D : ℤ) (e : E) : ℤ :=
  D + penalty allowed B e - reward allowed w e

theorem matchingCost (allowed M : Finset E) (w : E → ℤ) (B D : ℤ) :
    ∑ e ∈ M, cost allowed w B D e =
      (M.card : ℤ) * D + (∑ e ∈ M, penalty allowed B e) - ∑ e ∈ M, reward allowed w e := by
  simp [cost, Finset.sum_sub_distrib, Finset.sum_add_distrib, nsmul_eq_mul]

theorem allowedMatching (allowed M : Finset E) (w : E → ℤ) (B D : ℤ)
    (sub : M ⊆ allowed) :
    ∑ e ∈ M, cost allowed w B D e = (M.card : ℤ) * D - ∑ e ∈ M, w e := by
  have bridge : ∀ e ∈ M, cost allowed w B D e = D - w e := by
    intro e he
    simp [cost, penalty, reward, sub he]
  rw [Finset.sum_congr rfl bridge, Finset.sum_sub_distrib]
  simp [nsmul_eq_mul]

theorem forbiddenMatching (allowed M : Finset E) (w : E → ℤ) (B D R : ℤ)
    (rnon : 0 ≤ R) (bnon : 0 ≤ B) (bounded : ∀ e ∈ allowed, w e ≤ R)
    (large : (M.card : ℤ) * R < B) (bad : ¬ M ⊆ allowed) :
    (M.card : ℤ) * D < ∑ e ∈ M, cost allowed w B D e := by
  obtain ⟨e, he, missing⟩ := Finset.not_subset.mp bad
  have one : B ≤ ∑ f ∈ M, penalty allowed B f := by
    calc
      B = penalty allowed B e := by simp [penalty, missing]
      _ ≤ _ := Finset.single_le_sum (f := penalty allowed B) (fun f _ => by
        by_cases hf : f ∈ allowed <;> simp [penalty, hf, bnon]) he
  have upper : (∑ f ∈ M, reward allowed w f) ≤ (M.card : ℤ) * R := by
    calc
      _ ≤ ∑ _f ∈ M, R := by
        apply Finset.sum_le_sum
        intro f _
        by_cases hf : f ∈ allowed
        · simpa [reward, hf] using bounded f hf
        · simpa [reward, hf] using rnon
      _ = _ := by simp [nsmul_eq_mul]
  rw [matchingCost]
  omega

theorem costRange (allowed : Finset E) (w : E → ℤ) (B D R : ℤ)
    (rnon : 0 ≤ R) (bnon : 0 ≤ B) (bounds : ∀ e ∈ allowed, 0 ≤ w e ∧ w e ≤ R)
    (e : E) : D-R ≤ cost allowed w B D e ∧ cost allowed w B D e ≤ D+B := by
  by_cases h : e ∈ allowed
  · have := bounds e h
    simp only [cost, penalty, reward, if_pos h, add_zero]
    omega
  · simp only [cost, penalty, reward, if_neg h, sub_zero]
    omega

theorem metricShortcut (allowed : Finset E) (w : E → ℤ) (B D R : ℤ)
    (rnon : 0 ≤ R) (bnon : 0 ≤ B) (bounds : ∀ e ∈ allowed, 0 ≤ w e ∧ w e ≤ R)
    (spacing : B + 2*R < D) (a b c : E) :
    2 * cost allowed w B D a < 2 * cost allowed w B D b + 2 * cost allowed w B D c := by
  have p := costRange allowed w B D R rnon bnon bounds a
  have q := costRange allowed w B D R rnon bnon bounds b
  have t := costRange allowed w B D R rnon bnon bounds c
  omega

end AdaptivePairPostman
