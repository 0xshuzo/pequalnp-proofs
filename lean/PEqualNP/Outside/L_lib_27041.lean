import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27041 : (let N : List (List ℕ) := [[5, 6], [2, 7], [3, 8], [9, 10], [0, 1], [1, 2, 6], [1, 2], [2, 3], [3, 4], [0, 4, 10], [0, 4]]
¬ (∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp, hq, step, disjoint⟩
  let visits (w : ℕ → ℕ) (v : ℕ) := ∃ i, w i = v
  have follows (w : ℕ → ℕ) (hw : ∀ i, w (i + 1) ∈ N.getD (w i) [])
      (v : ℕ) : visits w v → ∃ u ∈ N.getD v [], visits w u := by
    rintro ⟨i, rfl⟩
    exact ⟨_, hw i, i + 1, rfl⟩
  have clauses (v : ℕ) :=
    And.intro (follows p (fun i => (step i).1) v)
      (And.intro (follows q (fun i => (step i).2) v)
        (show visits p v → visits q v → False from by
          rintro ⟨i, hi⟩ ⟨j, hj⟩
          exact disjoint i j (hi.trans hj.symm)))
  have c0 := clauses 0
  have c1 := clauses 1
  have c2 := clauses 2
  have c3 := clauses 3
  have c4 := clauses 4
  have c5 := clauses 5
  have c6 := clauses 6
  have c7 := clauses 7
  have c8 := clauses 8
  have c9 := clauses 9
  have c10 := clauses 10
  simp [N, List.getD, exists_or, or_and_right]
    at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  have p5 : visits p 5 := ⟨0, hp⟩
  have q9 : visits q 9 := ⟨0, hq⟩
  clear_value visits
  grind only
