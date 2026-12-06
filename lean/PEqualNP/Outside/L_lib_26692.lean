import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26692

private def prefixes (N : List (List ℕ)) : ℕ → ℕ → List (List ℕ)
  | 0, v => [[v]]
  | n + 1, v =>
    (N.getD v []).flatMap fun u => (prefixes N n u).map (v :: ·)

private theorem walkPrefix (N : List (List ℕ)) (w : ℕ → ℕ)
    (step : ∀ i, w (i + 1) ∈ N.getD (w i) []) (n : ℕ) :
    ∀ i, ∃ xs ∈ prefixes N n (w i), ∀ v ∈ xs, ∃ j, w j = v := by
  induction n with
  | zero =>
    intro i
    refine ⟨[w i], by simp [prefixes], ?_⟩
    intro v hv
    exact ⟨i, (List.mem_singleton.mp hv).symm⟩
  | succ n ih =>
    intro i
    obtain ⟨xs, hxs, visits⟩ := ih (i + 1)
    refine ⟨w i :: xs, List.mem_flatMap.mpr ⟨w (i + 1), step i,
      List.mem_map.mpr ⟨xs, hxs, rfl⟩⟩, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨i, rfl⟩
    · exact visits v hv

end PEqualNP.Outside.L_lib_26692

open PEqualNP.Outside.L_lib_26692

theorem PEqualNP.Outside.L_lib_26692 : (let N : List (List ℕ) := [[1, 5], [2, 5, 6], [3, 6, 7], [0, 5], [0, 2], [4, 6], [4, 7], [0, 3, 4, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp, hq, step, avoid⟩
  obtain ⟨xs, hxs, px⟩ := walkPrefix N p (fun i => (step i).1) 5 0
  obtain ⟨ys, hys, qy⟩ := walkPrefix N q (fun i => (step i).2) 4 0
  rw [hp] at hxs
  rw [hq] at hys

  have meet : ∀ a ∈ prefixes N 5 3, ∀ b ∈ prefixes N 4 4, ∃ v ∈ a, v ∈ b := by
    dsimp only [N]
    decide +kernel
  obtain ⟨v, hx, hy⟩ := meet xs hxs ys hys
  obtain ⟨i, hi⟩ := px v hx
  obtain ⟨j, hj⟩ := qy v hy
  exact avoid i j (hi.trans hj.symm)
