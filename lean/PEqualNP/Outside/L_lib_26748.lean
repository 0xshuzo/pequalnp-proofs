import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26748

def prefixes (N : List (List ℕ)) : ℕ → ℕ → List (List ℕ)
  | 0, v => [[v]]
  | k + 1, v => (N.getD v []).flatMap fun w => (prefixes N k w).map (v :: ·)

theorem walkPrefix (N : List (List ℕ)) (w : ℕ → ℕ)
    (step : ∀ i, w (i + 1) ∈ N.getD (w i) []) (k i : ℕ) :
    ∃ l ∈ prefixes N k (w i), ∀ x ∈ l, ∃ j, w j = x := by
  induction k generalizing i with
  | zero =>
    refine ⟨[w i], by simp [prefixes], ?_⟩
    intro x hx
    exact ⟨i, (List.mem_singleton.mp hx).symm⟩
  | succ k ih =>
    obtain ⟨l, hl, hw⟩ := ih (i + 1)
    refine ⟨w i :: l, List.mem_flatMap.mpr ⟨_, step i, List.mem_map.mpr ⟨l, hl, rfl⟩⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · exact ⟨i, h.symm⟩
    · exact hw x h

end PEqualNP.Outside.L_lib_26748

open PEqualNP.Outside.L_lib_26748 in
theorem PEqualNP.Outside.L_lib_26748 : (let N : List (List ℕ) := [[1, 5], [2, 6], [3, 4], [4, 7], [0, 1], [1, 2], [2, 3], [0, 4]]
¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp, hq, step, disj⟩
  have meet : ∀ a ∈ prefixes N 5 3, ∀ b ∈ prefixes N 5 5, ∃ x ∈ a, x ∈ b := by
    unfold N
    decide +kernel
  obtain ⟨a, ha, hpa⟩ := walkPrefix N p (fun i => (step i).1) 5 0
  obtain ⟨b, hb, hqb⟩ := walkPrefix N q (fun i => (step i).2) 5 0
  rw [hp] at ha
  rw [hq] at hb
  obtain ⟨x, hxa, hxb⟩ := meet a ha b hb
  obtain ⟨i, hi⟩ := hpa x hxa
  obtain ⟨j, hj⟩ := hqb x hxb
  exact disj i j (hi.trans hj.symm)
