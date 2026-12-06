import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26703 :
    let N : List (List ℕ) := [[1, 2, 3], [0, 2, 5], [0, 1, 7], [1, 4], [1, 2], [2, 6], [0, 2], [0, 1]]
    ¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  let P : ℕ → Prop := fun w => ∃ i, p i = w
  let Q : ℕ → Prop := fun w => ∃ j, q j = w
  have disj : ∀ {w}, P w → Q w → False := fun ⟨i, hi⟩ ⟨j, hj⟩ => hdisj i j (hi.trans hj.symm)
  have hp3 : P 3 := ⟨0, hp0⟩
  have hq5 : Q 5 := ⟨0, hq0⟩
  have stepP1 : P 1 → P 0 ∨ P 2 ∨ P 5 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [0, 2, 5] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (⟨i + 1, h⟩))
  have stepP2 : P 2 → P 0 ∨ P 1 ∨ P 7 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [0, 1, 7] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (⟨i + 1, h⟩))
  have stepP3 : P 3 → P 1 ∨ P 4 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [1, 4] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepP4 : P 4 → P 1 ∨ P 2 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [1, 2] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepP7 : P 7 → P 0 ∨ P 1 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [0, 1] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepQ0 : Q 0 → Q 1 ∨ Q 2 ∨ Q 3 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [1, 2, 3] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (⟨i + 1, h⟩))
  have stepQ2 : Q 2 → Q 0 ∨ Q 1 ∨ Q 7 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [0, 1, 7] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (⟨i + 1, h⟩))
  have stepQ5 : Q 5 → Q 2 ∨ Q 6 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [2, 6] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepQ6 : Q 6 → Q 0 ∨ Q 2 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [0, 2] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepQ7 : Q 7 → Q 0 ∨ Q 1 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [0, 1] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  exact
    Or.elim (stepP3 hp3)
      (fun hp1 => Or.elim (stepQ5 hq5)
        (fun hq2 => Or.elim (stepP1 hp1)
          (fun hp0 => Or.elim (stepQ2 hq2)
            (fun hq0 => disj hp0 hq0)
            (fun r => Or.elim r
              (fun hq1 => disj hp1 hq1)
              (fun hq7 => Or.elim (stepQ7 hq7) (fun hq0 => disj hp0 hq0) (fun hq1 => disj hp1 hq1))))
          (fun r => Or.elim r (fun hp2 => disj hp2 hq2) (fun hp5 => disj hp5 hq5)))
        (fun hq6 => Or.elim (stepQ6 hq6)
          (fun hq0 => Or.elim (stepQ0 hq0)
            (fun hq1 => disj hp1 hq1)
            (fun r => Or.elim r
              (fun hq2 => Or.elim (stepP1 hp1)
                (fun hp0 => disj hp0 hq0)
                (fun r => Or.elim r (fun hp2 => disj hp2 hq2) (fun hp5 => disj hp5 hq5)))
              (fun hq3 => disj hp3 hq3)))
          (fun hq2 => Or.elim (stepP1 hp1)
            (fun hp0 => Or.elim (stepQ2 hq2)
              (fun hq0 => disj hp0 hq0)
              (fun r => Or.elim r
                (fun hq1 => disj hp1 hq1)
                (fun hq7 => Or.elim (stepQ7 hq7) (fun hq0 => disj hp0 hq0) (fun hq1 => disj hp1 hq1))))
            (fun r => Or.elim r (fun hp2 => disj hp2 hq2) (fun hp5 => disj hp5 hq5)))))
      (fun hp4 => Or.elim (stepP4 hp4)
        (fun hp1 => Or.elim (stepQ5 hq5)
          (fun hq2 => Or.elim (stepP1 hp1)
            (fun hp0 => Or.elim (stepQ2 hq2)
              (fun hq0 => disj hp0 hq0)
              (fun r => Or.elim r
                (fun hq1 => disj hp1 hq1)
                (fun hq7 => Or.elim (stepQ7 hq7) (fun hq0 => disj hp0 hq0) (fun hq1 => disj hp1 hq1))))
            (fun r => Or.elim r (fun hp2 => disj hp2 hq2) (fun hp5 => disj hp5 hq5)))
          (fun hq6 => Or.elim (stepQ6 hq6)
            (fun hq0 => Or.elim (stepQ0 hq0)
              (fun hq1 => disj hp1 hq1)
              (fun r => Or.elim r
                (fun hq2 => Or.elim (stepP1 hp1)
                  (fun hp0 => disj hp0 hq0)
                  (fun r => Or.elim r (fun hp2 => disj hp2 hq2) (fun hp5 => disj hp5 hq5)))
                (fun hq3 => disj hp3 hq3)))
            (fun hq2 => Or.elim (stepP1 hp1)
              (fun hp0 => Or.elim (stepQ2 hq2)
                (fun hq0 => disj hp0 hq0)
                (fun r => Or.elim r
                  (fun hq1 => disj hp1 hq1)
                  (fun hq7 => Or.elim (stepQ7 hq7) (fun hq0 => disj hp0 hq0) (fun hq1 => disj hp1 hq1))))
              (fun r => Or.elim r (fun hp2 => disj hp2 hq2) (fun hp5 => disj hp5 hq5)))))
        (fun hp2 => Or.elim (stepQ5 hq5)
          (fun hq2 => disj hp2 hq2)
          (fun hq6 => Or.elim (stepQ6 hq6)
            (fun hq0 => Or.elim (stepQ0 hq0)
              (fun hq1 => Or.elim (stepP2 hp2)
                (fun hp0 => disj hp0 hq0)
                (fun r => Or.elim r
                  (fun hp1 => disj hp1 hq1)
                  (fun hp7 => Or.elim (stepP7 hp7) (fun hp0 => disj hp0 hq0) (fun hp1 => disj hp1 hq1))))
              (fun r => Or.elim r (fun hq2 => disj hp2 hq2) (fun hq3 => disj hp3 hq3)))
            (fun hq2 => disj hp2 hq2))))
