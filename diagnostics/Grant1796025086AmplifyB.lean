import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33669.Amplify
open Finset
variable {α : Type*}

def mass (A : Finset α) (score : α → Nat) (width : Nat) : Nat :=
  A.sum (fun x => 2^(width * score x))

theorem sandwich (A : Finset α) (score : α → Nat) {x : α} (hx : x∈A)
    (best : ∀ y∈A, score y ≤ score x) (d : Nat) (many : A.card ≤ 2^d) (width : Nat) :
    2^(width*score x) ≤ mass A score width ∧ mass A score width ≤ 2^(width*score x+d) := by
  constructor
  · exact Finset.single_le_sum (f:=fun t => 2^(width*score t)) (fun _ _ => Nat.zero_le _) hx
  · calc
      mass A score width ≤ ∑ _y ∈ A, 2^(width*score x) := by
        apply Finset.sum_le_sum
        intro y hy
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (best y hy))
      _ = A.card * 2^(width*score x) := by simp
      _ ≤ 2^d * 2^(width*score x) := Nat.mul_le_mul_right _ many
      _ = 2^(width*score x+d) := by rw [pow_add,Nat.mul_comm]

theorem decode (A : Finset α) (score : α → Nat) {x : α} (hx : x∈A)
    (best : ∀ y∈A, score y ≤ score x) (d ε width approx : Nat)
    (many : A.card ≤ 2^d) (gap : d+2*ε < width)
    (below : mass A score width ≤ 2^ε * approx) (above : approx ≤ 2^ε * mass A score width) :
    (2^ε * approx).log2 / width = score x := by
  obtain ⟨lo,hi⟩ := sandwich A score hx best d many width
  have low := lo.trans below
  have high : 2^ε * approx < 2^(width*(score x+1)) := by
    calc
      2^ε * approx ≤ 2^ε * (2^ε * 2^(width * score x + d)) :=
        Nat.mul_le_mul_left _ (above.trans (Nat.mul_le_mul_left _ hi))
      _ = 2^(ε+(ε+(width * score x+d))) := by simp only [pow_add]
      _ < 2^(width*(score x+1)) := by
        apply Nat.pow_lt_pow_right (by decide)
        rw [Nat.mul_add,Nat.mul_one]
        omega
  have nz : 2^ε * approx ≠ 0 := by
    have pos : 0 < 2^(width*score x) := by positivity
    omega
  have l := (Nat.le_log2 nz).mpr low
  have h := (Nat.log2_lt nz).mpr high
  have w : 0<width := by omega
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul w).mpr
    simpa only [Nat.mul_comm width (score x + 1)] using h
  · apply (Nat.le_div_iff_mul_le w).mpr
    rwa [Nat.mul_comm]

theorem noMass (A : Finset α) (score : α→Nat) (width ε approx : Nat)
    (below : mass A score width ≤ 2^ε * approx) (above : approx ≤ 2^ε * mass A score width) :
    approx=0 ↔ A=∅ := by
  constructor
  · intro ha
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have pos : 0 < 2^(width*score y) := by positivity
    have le : 2^(width*score y) ≤ mass A score width :=
      Finset.single_le_sum (f:=fun t => 2^(width*score t)) (fun _ _ => Nat.zero_le _) hy
    simp [ha] at below
    omega
  · rintro rfl
    simpa [mass] using above
end PEqualNP.Outside.L_meta_33669.Amplify
