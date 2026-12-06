import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26740 : (let N : List (List ℕ) := [[1, 5], [2, 3], [3, 6], [0, 4], [0, 1], [1, 2], [3, 4]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp, hq, step, disjoint⟩
  have branches {x y v a b : ℕ} (edge : y ∈ N.getD x []) (atVertex : x = v)
      (row : N.getD v [] = [a, b]) : y = a ∨ y = b := by
    simpa only [atVertex, row, List.mem_cons, List.not_mem_nil, or_false] using edge
  have meet {i j v : ℕ} (hpv : p i = v) (hqv : q j = v) : False :=
    disjoint i j (hpv.trans hqv.symm)

  obtain ⟨i, hi⟩ : ∃ i, p i = 3 := by
    rcases branches (step 0).1 hp rfl with h2 | h3
    · exact ⟨2, (branches (step 1).1 h2 rfl).resolve_right (fun h6 => meet h6 hq)⟩
    · exact ⟨1, h3⟩
  have h4 : q 1 = 4 :=
    (branches (step 0).2 hq rfl).resolve_left (fun h3 => meet hi h3)
  have h0 : q 2 = 0 :=
    (branches (step 1).2 h4 rfl).resolve_right (fun h1 => meet hp h1)
  exact (branches (step i).1 hi rfl).elim (fun h => meet h h0) (fun h => meet h h4)
