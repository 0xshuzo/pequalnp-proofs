import Mathlib

namespace MatchingRectangleFloor.MajorityPool
open Finset

variable {X I : Type} [Fintype I] [DecidableEq I]

def ones (s : Finset X) (read : X → I → Bool) (i : I) :=
  ∑ x ∈ s, if read x i then 1 else 0

def zeros (s : Finset X) (read : X → I → Bool) (i : I) :=
  ∑ x ∈ s, if read x i then 0 else 1

def center (s : Finset X) (read : X → I → Bool) (i : I) :=
  decide (zeros s read i ≤ ones s read i)

def distance (a b : I → Bool) : Nat := ∑ i, if a i = b i then 0 else 1

/-- The majority-word average distance is the exact sum of minority counts. -/
theorem total_distance (s : Finset X) (read : X → I → Bool) :
    ∑ x ∈ s, distance (read x) (center s read) = ∑ i, min (ones s read i) (zeros s read i) := by
  unfold distance
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : zeros s read i ≤ ones s read i
  · rw [min_eq_right h]
    unfold zeros
    apply sum_congr rfl
    intro x _
    cases e : read x i <;> simp [center,h,e]
  · rw [min_eq_left (le_of_not_ge h)]
    unfold ones
    apply sum_congr rfl
    intro x _
    cases e : read x i <;> simp [center,h,e]

theorem weight_sum {l : Nat} (s : Finset X) (read : X → I → Bool)
    (wt : ∀ x∈s, (∑ i, if read x i then 1 else 0) = l) :
    ∑ i, ones s read i = l*s.card := by
  unfold ones
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ s, l := sum_congr rfl wt
    _ = _ := by simp [Nat.mul_comm]

/-- In a uniform family of fixed-weight words, large average positive
coordinate bias forces concentration in a ball around the majority word. -/
theorem bias_or_ball {l : Nat} (hl : 0<l) (s : Finset X) (read : X → I → Bool)
    (wt : ∀ x∈s, (∑ i, if read x i then 1 else 0) = l) :
    5*(∑ i, (ones s read i - zeros s read i)) ≤ l*s.card ∨
    s.card ≤ 9*(s.filter (fun x => 10*distance (read x) (center s read) ≤ 9*l)).card := by
  classical
  let D := fun x => distance (read x) (center s read)
  let L := s.filter (fun x => 10*D x ≤ 9*l)
  let H := s.filter (fun x => ¬10*D x ≤ 9*l)
  have split : L.card+H.card=s.card := by
    exact card_filter_add_card_filter_not _
  have balance : (∑ i, (ones s read i - zeros s read i)) + (∑ x ∈ s, D x) = l*s.card := by
    rw [show (∑ x ∈ s, D x) = ∑ i, min (ones s read i) (zeros s read i) from total_distance s read,
        ← sum_add_distrib, ← weight_sum s read wt]
    apply sum_congr rfl
    intro i _
    omega
  by_cases good : 5*(∑ i, (ones s read i - zeros s read i)) ≤ l*s.card
  · exact Or.inl good
  right
  have low : 5*(∑ x ∈ s, D x) < 4*(l*s.card) := by omega
  have cost : 9*l*H.card ≤ 10*(∑ x ∈ s, D x) := by
    calc
      _ = ∑ _x ∈ H, 9*l := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ H, 10*D x := by
        apply sum_le_sum
        intro x hx
        exact Nat.le_of_lt (lt_of_not_ge (mem_filter.mp hx).2)
      _ ≤ ∑ x ∈ s, 10*D x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
      _ = _ := by rw [mul_sum]
  have hh : 9*H.card < 8*s.card := by
    by_contra reverse
    have big := Nat.mul_le_mul_left l (by omega : 8*s.card ≤ 9*H.card)
    nlinarith
  change s.card ≤ 9*L.card
  omega

end MatchingRectangleFloor.MajorityPool
