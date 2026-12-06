import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_26603

private def graph : List (List ℕ) := [[2, 4], [2, 3], [3, 4, 5], [0, 5], [1, 5], [0, 1, 2]]

private def closed (S : Fin 6 → Bool) : Prop :=
  ∀ v : Fin 6, S v = true → ∃ w : Fin 6, S w = true ∧ w.val ∈ graph.getD v.val []

private def eligible (S : Fin 6 → Bool) : Bool :=
  (List.finRange 6).all fun v => !S v ||
    (List.finRange 6).any fun w => S w && decide (w.val ∈ graph.getD v.val [])

private theorem eligible_of_closed {S : Fin 6 → Bool} (h : closed S) : eligible S = true := by
  apply List.all_eq_true.mpr
  intro v _
  cases hv : S v with
  | false => rfl
  | true =>
    obtain ⟨w, hw, hadj⟩ := h v hv
    simp only [Bool.not_true, Bool.false_or]
    refine List.any_eq_true.mpr ⟨w, by simp, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨hw, decide_eq_true hadj⟩

private def overlap (P Q : Fin 6 → Bool) : Bool :=
  (List.finRange 6).any fun v => P v && Q v

private def confirms (P Q : Fin 6 → Bool) : Bool :=
  !(P 0 && Q 1 && eligible P && eligible Q) || overlap P Q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem all_confirm : ∀ P Q : Fin 6 → Bool, confirms P Q = true := by
  decide +kernel

private theorem no_disjoint_sets : ∀ P Q : Fin 6 → Bool,
    P 0 = true → Q 1 = true → eligible P = true → eligible Q = true →
    ∃ v : Fin 6, P v = true ∧ Q v = true := by
  intro P Q hP hQ hp hq
  have ho : overlap P Q = true := by simpa [confirms, hP, hQ, hp, hq] using all_confirm P Q
  obtain ⟨v, _, h⟩ := List.any_eq_true.mp ho
  rw [Bool.and_eq_true] at h
  exact ⟨v, h⟩

private theorem walk_bound {p : ℕ → ℕ} (h : ∀ i, p (i + 1) ∈ graph.getD (p i) []) (i : ℕ) :
    p i < 6 := by
  by_contra hlarge
  have hlen : graph.length ≤ p i := Nat.le_of_not_gt hlarge
  have hi := h i
  rw [List.getD_eq_default graph [] hlen] at hi
  simp at hi

private noncomputable def visited (p : ℕ → ℕ) (v : Fin 6) : Bool := by
  classical
  exact decide (∃ i : ℕ, p i = v.val)

private theorem visited_iff (p : ℕ → ℕ) (v : Fin 6) :
    visited p v = true ↔ ∃ i : ℕ, p i = v.val := by
  simp [visited]

private theorem visited_closed {p : ℕ → ℕ} (h : ∀ i, p (i + 1) ∈ graph.getD (p i) []) :
    closed (visited p) := by
  intro v hv
  obtain ⟨i, hi⟩ := (visited_iff p v).mp hv
  let w : Fin 6 := ⟨p (i + 1), walk_bound h (i + 1)⟩
  refine ⟨w, (visited_iff p w).mpr ⟨i + 1, rfl⟩, ?_⟩
  change p (i + 1) ∈ graph.getD v.val []
  rw [← hi]
  exact h i

end PEqualNP.Outside.L_lib_26603

open PEqualNP.Outside.L_lib_26603 in

theorem PEqualNP.Outside.L_lib_26603 : (let N : List (List ℕ) := [[2, 4], [2, 3], [3, 4, 5], [0, 5], [1, 5], [0, 1, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp, hq, steps, disjoint⟩
  obtain ⟨v, hvp, hvq⟩ := no_disjoint_sets (visited p) (visited q)
    ((visited_iff p 0).mpr ⟨0, hp⟩) ((visited_iff q 1).mpr ⟨0, hq⟩)
    (eligible_of_closed (visited_closed fun i => (steps i).1))
    (eligible_of_closed (visited_closed fun i => (steps i).2))
  obtain ⟨i, hi⟩ := (visited_iff p v).mp hvp
  obtain ⟨j, hj⟩ := (visited_iff q v).mp hvq
  exact disjoint i j (hi.trans hj.symm)
