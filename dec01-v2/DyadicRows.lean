import Mathlib

namespace MatchingRectangleFloor.DyadicRows

def firstMass : List ℚ → ℚ
  | [] => 0
  | b::bs => b+firstMass bs/2

def secondMass : List ℚ → ℚ
  | [] => 0
  | b::bs => b+secondMass bs/4

/-- When every selected squared-score bin has mass at most M, an indicator
row set can attain at most 3M of the squared norm for dyadically spaced scores. -/
theorem energy (bs : List ℚ) (M : ℚ) (mp : 0≤M)
    (bounded : ∀ b∈bs,0≤b ∧ b≤M) :
    firstMass bs≤2*M ∧ (firstMass bs)^2≤3*M*secondMass bs := by
  induction bs with
  | nil => simp [firstMass,secondMass,mp]
  | cons b bs ih =>
    obtain ⟨bn,bm⟩ := bounded b (by simp)
    obtain ⟨cap,ind⟩ := ih (fun z hz => bounded z (by simp [hz]))
    dsimp only [firstMass,secondMass]
    constructor
    · linarith only [cap,bm]
    · nlinarith only [ind,mul_le_mul_of_nonneg_right cap bn,mul_le_mul_of_nonneg_right bm bn]

theorem row_fraction (bs : List ℚ) (M : ℚ) (mp : 0≤M)
    (balanced_sign : ∀ b∈bs,0≤b ∧ b≤M/2) :
    2*(firstMass bs)^2 ≤ 3*M*secondMass bs := by
  have bound := (energy bs (M/2) (by linarith) balanced_sign).2
  linarith only [bound]
end MatchingRectangleFloor.DyadicRows
