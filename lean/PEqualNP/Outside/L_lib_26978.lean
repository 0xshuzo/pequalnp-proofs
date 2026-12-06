import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26978

private def prefixes (N : List (List ℕ)) : ℕ → ℕ → List (List ℕ)
  | 0, v => [[v]]
  | k + 1, v => (N.getD v []).flatMap fun w => (prefixes N k w).map (v :: ·)

private theorem walkPrefix {N : List (List ℕ)} (p : ℕ → ℕ)
    (step : ∀ i, p (i + 1) ∈ N.getD (p i) []) (k t : ℕ) :
    ∃ xs ∈ prefixes N k (p t), ∀ x ∈ xs, ∃ i, p i = x := by
  induction k generalizing t with
  | zero =>
    refine ⟨[p t], by simp [prefixes], ?_⟩
    intro x hx
    exact ⟨t, (List.mem_singleton.mp hx).symm⟩
  | succ k ih =>
    obtain ⟨xs, hxs, seen⟩ := ih (t + 1)
    refine ⟨p t :: xs, List.mem_flatMap.mpr ⟨p (t + 1), step t,
      List.mem_map.mpr ⟨xs, hxs, rfl⟩⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · exact ⟨t, h.symm⟩
    · exact seen x h

end PEqualNP.Outside.L_lib_26978

open PEqualNP.Outside.L_lib_26978 in
theorem PEqualNP.Outside.L_lib_26978 : (let N : List (List ℕ) := [[1, 7], [2, 7], [4, 8], [2, 4], [5, 9], [6, 10], [0, 11], [3, 8], [3, 9], [3, 10], [3, 11], [0, 3]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp, hq, step, avoid⟩
  obtain ⟨xs, hxs, seenP⟩ := walkPrefix p (fun i => (step i).1) 6 0
  obtain ⟨ys, hys, seenQ⟩ := walkPrefix q (fun i => (step i).2) 5 0
  rw [hp] at hxs
  rw [hq] at hys
  have meet : ∀ a ∈ prefixes N 6 0, ∀ b ∈ prefixes N 5 3, ∃ v ∈ a, v ∈ b := by
    decide +kernel
  obtain ⟨v, hva, hvb⟩ := meet xs hxs ys hys
  obtain ⟨i, hi⟩ := seenP v hva
  obtain ⟨j, hj⟩ := seenQ v hvb
  exact avoid i j (hi.trans hj.symm)
