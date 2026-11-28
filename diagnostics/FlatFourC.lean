import PEqualNP.Defs

namespace PEqualNP.Outside.Broadcast9829

open Finset

/-- Five distinct observed line profiles cannot all be recovered from the same
pair of Boolean messages when their direct point observations are fixed. -/
theorem pairCapacity {Y : Type} (send : Fin 5 → Bool × Bool) (out : Fin 5 → Y)
    (different : Function.Injective out)
    (same : ∀ i j, send i = send j → out i = out j) : False := by
  have inject : Function.Injective send := fun i j h => different (same i j h)
  have count := Fintype.card_le_of_injective send inject
  simp at count

/-- Three pairwise incomparable nonempty incidence columns supply five
profiles: the empty one, each singleton column, and the union of two. -/
theorem fiveProfiles {I : Type} [DecidableEq I] (A B C : Finset I)
    (ab : ¬ A ⊆ B) (ba : ¬ B ⊆ A) (ac : ¬ A ⊆ C) (ca : ¬ C ⊆ A)
    (bc : ¬ B ⊆ C) (cb : ¬ C ⊆ B) :
    Function.Injective (![(∅ : Finset I),A,B,C,A ∪ B] : Fin 5 → Finset I) := by
  have na : A ≠ ∅ := by intro e; apply ab; rw [e]; exact empty_subset _
  have nb : B ≠ ∅ := by intro e; apply ba; rw [e]; exact empty_subset _
  have nc : C ≠ ∅ := by intro e; apply ca; rw [e]; exact empty_subset _
  have nab : A ≠ B := by intro e; exact ab (by rw [e])
  have nac : A ≠ C := by intro e; exact ac (by rw [e])
  have nbc : B ≠ C := by intro e; exact bc (by rw [e])
  have left : A ⊆ A ∪ B := subset_union_left
  have right : B ⊆ A ∪ B := subset_union_right
  have n0 : A ∪ B ≠ ∅ := by
    intro e
    rw [e] at left
    exact na (le_antisymm left (empty_subset _))
  have nA : A ∪ B ≠ A := by intro e; rw [e] at right; exact ba right
  have nB : A ∪ B ≠ B := by intro e; rw [e] at left; exact ab left
  have nC : A ∪ B ≠ C := by intro e; rw [e] at left; exact ac left
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all
  have h : A ⊆ A ∪ B := Finset.subset_union_left
  rw [← e] at h
  exact ab (h.trans (Finset.empty_subset _))

/-- Pairwise intersections of size at most one make any two columns of
degree at least two incomparable on the active lines. -/
theorem incomparable {I : Type} [DecidableEq I] {A B : Finset I}
    (hd : 2 ≤ A.card) (thin : (A ∩ B).card ≤ 1) : ¬ A ⊆ B := by
  intro sub
  have e : A ∩ B = A := Finset.inter_eq_left.mpr sub
  rw [e] at thin
  omega

end PEqualNP.Outside.Broadcast9829
