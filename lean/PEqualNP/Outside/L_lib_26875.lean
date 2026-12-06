import Mathlib.Data.List.Basic

namespace PEqualNP.Outside.L_lib_26875

def graph : List (List Nat) :=
  [[1, 2, 4, 6], [2, 5], [1, 5], [1, 2, 4], [1, 2], [0, 1, 2, 3, 4, 6], [1, 3, 4]]

theorem nextBound {u v : Nat} (h : v ∈ graph.getD u []) : v < 7 := by
  by_cases inside : u < 7
  · have check : ∀ i : Fin 7, (graph.getD i.val []).all (fun w => decide (w < 7)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp (check ⟨u,inside⟩) v h)
  · have out : graph.length ≤ u := by simpa [graph] using Nat.le_of_not_gt inside
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none out] at h
    exact False.elim (List.not_mem_nil h)

abbrev Step (seenP seenQ : List Nat) (p q : Nat) : Prop :=
  p ∈ graph.getD (seenP.headD 0) [] ∧ q ∈ graph.getD (seenQ.headD 0) [] ∧
    p ≠ q ∧ p ∉ seenQ ∧ q ∉ seenP

def possible (seenP seenQ : List Nat) : Nat → Bool
  | 0 => true
  | k+1 => (List.range 7).any fun p => (List.range 7).any fun q =>
      decide (Step seenP seenQ p q) && possible (p :: seenP) (q :: seenQ) k

def history (f : Nat → Nat) (i : Nat) : List Nat :=
  (List.range (i+1)).reverse.map f

theorem historyZero (f : Nat → Nat) : history f 0 = [f 0] := rfl

theorem historySucc (f : Nat → Nat) (i : Nat) :
    history f (i+1) = f (i+1) :: history f i := by
  simp [history,List.range_succ (n := i+1)]

theorem headHistory (f : Nat → Nat) (i : Nat) : (history f i).headD 0 = f i := by
  cases i
  · rfl
  · rw [historySucc]
    rfl

theorem historyMember {f : Nat → Nat} {i a : Nat} (h : a ∈ history f i) : ∃ j, f j = a := by
  obtain ⟨j,_,hj⟩ := List.mem_map.mp h
  exact ⟨j,hj⟩

theorem prefixes (p q : Nat → Nat)
    (moves : ∀ i, p (i+1) ∈ graph.getD (p i) [] ∧ q (i+1) ∈ graph.getD (q i) [])
    (avoid : ∀ i j, p i ≠ q j) (i k : Nat) :
    possible (history p i) (history q i) k = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    unfold possible
    apply List.any_eq_true.mpr
    refine ⟨p (i+1),List.mem_range.mpr (nextBound (moves i).1),?_⟩
    apply List.any_eq_true.mpr
    refine ⟨q (i+1),List.mem_range.mpr (nextBound (moves i).2),?_⟩
    have noP : p (i+1) ∉ history q i := by
      intro hm
      obtain ⟨j,e⟩ := historyMember hm
      exact avoid (i+1) j e.symm
    have noQ : q (i+1) ∉ history p i := by
      intro hm
      obtain ⟨j,e⟩ := historyMember hm
      exact avoid j (i+1) e
    have step : Step (history p i) (history q i) (p (i+1)) (q (i+1)) := by
      change p (i+1) ∈ graph.getD ((history p i).headD 0) [] ∧
        q (i+1) ∈ graph.getD ((history q i).headD 0) [] ∧ _
      rw [headHistory,headHistory]
      exact ⟨(moves i).1,(moves i).2,avoid (i+1) (i+1),noP,noQ⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true step,
      (by simpa only [historySucc] using ih (i+1))⟩

theorem noFourthStep : possible [0] [3] 4 = false := by decide +kernel

end PEqualNP.Outside.L_lib_26875

open PEqualNP.Outside.L_lib_26875

theorem PEqualNP.Outside.L_lib_26875 : (
  let N : List (List ℕ) := [[1, 2, 4, 6], [2, 5], [1, 5], [1, 2, 4], [1, 2], [0, 1, 2, 3, 4, 6], [1, 3, 4]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  rintro ⟨p,q,hp,hq,moves,avoid⟩
  have checked := prefixes p q moves avoid 0 4
  rw [historyZero,historyZero,hp,hq,noFourthStep] at checked
  exact Bool.noConfusion checked
