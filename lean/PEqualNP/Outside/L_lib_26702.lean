import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26702 :
    let N : List (List ℕ) := [[1, 5], [2, 6], [3, 7], [0, 5], [0, 2], [1, 4, 6], [2, 4, 7], [3, 4]]
    ¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  let P : ℕ → Prop := fun w => ∃ i, p i = w
  let Q : ℕ → Prop := fun w => ∃ j, q j = w
  have disj : ∀ {w}, P w → Q w → False := fun ⟨i, hi⟩ ⟨j, hj⟩ => hdisj i j (hi.trans hj.symm)
  have hp3 : P 3 := ⟨0, hp0⟩
  have hq4 : Q 4 := ⟨0, hq0⟩
  have stepP0 : P 0 → P 1 ∨ P 5 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [1, 5] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepP1 : P 1 → P 2 ∨ P 6 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [2, 6] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepP3 : P 3 → P 0 ∨ P 5 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [0, 5] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepP5 : P 5 → P 1 ∨ P 4 ∨ P 6 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [1, 4, 6] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (⟨i + 1, h⟩))
  have stepP6 : P 6 → P 2 ∨ P 4 ∨ P 7 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [2, 4, 7] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (⟨i + 1, h⟩))
  have stepQ0 : Q 0 → Q 1 ∨ Q 5 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [1, 5] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepQ1 : Q 1 → Q 2 ∨ Q 6 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [2, 6] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepQ2 : Q 2 → Q 3 ∨ Q 7 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [3, 7] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepQ4 : Q 4 → Q 0 ∨ Q 2 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [0, 2] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  exact
    Or.elim (stepP3 hp3)
      (fun hp0 => Or.elim (stepQ4 hq4)
        (fun hq0 => disj hp0 hq0)
        (fun hq2 => Or.elim (stepQ2 hq2)
          (fun hq3 => disj hp3 hq3)
          (fun hq7 => Or.elim (stepP0 hp0)
            (fun hp1 => Or.elim (stepP1 hp1)
              (fun hp2 => disj hp2 hq2)
              (fun hp6 => Or.elim (stepP6 hp6)
                (fun hp2 => disj hp2 hq2)
                (fun r => Or.elim r (fun hp4 => disj hp4 hq4) (fun hp7 => disj hp7 hq7))))
            (fun hp5 => Or.elim (stepP5 hp5)
              (fun hp1 => Or.elim (stepP1 hp1)
                (fun hp2 => disj hp2 hq2)
                (fun hp6 => Or.elim (stepP6 hp6)
                  (fun hp2 => disj hp2 hq2)
                  (fun r => Or.elim r (fun hp4 => disj hp4 hq4) (fun hp7 => disj hp7 hq7))))
              (fun r => Or.elim r
                (fun hp4 => disj hp4 hq4)
                (fun hp6 => Or.elim (stepP6 hp6)
                  (fun hp2 => disj hp2 hq2)
                  (fun r => Or.elim r (fun hp4 => disj hp4 hq4) (fun hp7 => disj hp7 hq7))))))))
      (fun hp5 => Or.elim (stepQ4 hq4)
        (fun hq0 => Or.elim (stepQ0 hq0)
          (fun hq1 => Or.elim (stepP5 hp5)
            (fun hp1 => disj hp1 hq1)
            (fun r => Or.elim r
              (fun hp4 => disj hp4 hq4)
              (fun hp6 => Or.elim (stepQ1 hq1)
                (fun hq2 => Or.elim (stepQ2 hq2)
                  (fun hq3 => disj hp3 hq3)
                  (fun hq7 => Or.elim (stepP6 hp6)
                    (fun hp2 => disj hp2 hq2)
                    (fun r => Or.elim r (fun hp4 => disj hp4 hq4) (fun hp7 => disj hp7 hq7))))
                (fun hq6 => disj hp6 hq6))))
          (fun hq5 => disj hp5 hq5))
        (fun hq2 => Or.elim (stepQ2 hq2)
          (fun hq3 => disj hp3 hq3)
          (fun hq7 => Or.elim (stepP5 hp5)
            (fun hp1 => Or.elim (stepP1 hp1)
              (fun hp2 => disj hp2 hq2)
              (fun hp6 => Or.elim (stepP6 hp6)
                (fun hp2 => disj hp2 hq2)
                (fun r => Or.elim r (fun hp4 => disj hp4 hq4) (fun hp7 => disj hp7 hq7))))
            (fun r => Or.elim r
              (fun hp4 => disj hp4 hq4)
              (fun hp6 => Or.elim (stepP6 hp6)
                (fun hp2 => disj hp2 hq2)
                (fun r => Or.elim r (fun hp4 => disj hp4 hq4) (fun hp7 => disj hp7 hq7)))))))
