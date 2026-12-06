import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27092

private def graph : List (List ℕ) :=
  [[2, 4], [0, 2], [3, 4], [5, 6], [3, 5], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [1, 11], [0, 1]]

private def forced (a b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, v => v == a || v == b || (graph.getD v []).all (forced a b n)

private theorem hits {w : ℕ → ℕ} (step : ∀ i, w (i+1) ∈ graph.getD (w i) [])
    (a b n i : ℕ) (h : forced a b n (w i) = true) :
    ∃ j, w j = a ∨ w j = b := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    simp only [forced, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
    rcases h with h | h
    · exact ⟨i, h⟩
    · exact ih (i+1) (h _ (step i))

end PEqualNP.Outside.L_lib_27092

open PEqualNP.Outside.L_lib_27092 in
theorem PEqualNP.Outside.L_lib_27092 : (let N : List (List ℕ) := [[2, 4], [0, 2], [3, 4], [5, 6], [3, 5], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [1, 11], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  intro ⟨p, q, hp, hq, step, disj⟩
  have ph := hits (w := p) (fun i => (step i).1)
  have qh := hits (w := q) (fun i => (step i).2)
  obtain ⟨i, hi | hi⟩ := qh 1 0 12 0 (by rw [hq]; decide +kernel)
  · exact disj 0 i (hp.trans hi.symm)
  obtain ⟨j, hj | hj⟩ := ph 0 2 12 0 (by rw [hp]; decide +kernel)
  · exact disj j i (hj.trans hi.symm)
  obtain ⟨k, hk | hk⟩ := qh 2 4 12 0 (by rw [hq]; decide +kernel)
  · exact disj j k (hj.trans hk.symm)
  obtain ⟨l, hl | hl⟩ := ph 4 3 12 0 (by rw [hp]; decide +kernel)
  · exact disj l k (hl.trans hk.symm)
  · exact disj l 0 (hl.trans hq.symm)
