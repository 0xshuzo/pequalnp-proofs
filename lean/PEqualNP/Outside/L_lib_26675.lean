import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26675 :
    let N : List (List ℕ) := [[1, 5], [3, 5, 6], [1, 3], [4, 6, 7], [0, 7], [2, 6], [2, 3, 7], [0, 1, 2, 3, 4, 5, 6]]
    ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  let P : ℕ → Prop := fun w => ∃ i, p i = w
  let Q : ℕ → Prop := fun w => ∃ j, q j = w
  have disj : ∀ {w}, P w → Q w → False := fun ⟨i, hi⟩ ⟨j, hj⟩ => hdisj i j (hi.trans hj.symm)
  have hp0 : P 0 := ⟨0, hp0⟩
  have hq2 : Q 2 := ⟨0, hq0⟩
  have stepP0 : P 0 → P 1 ∨ P 5 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [1, 5] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepP1 : P 1 → P 3 ∨ P 5 ∨ P 6 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [3, 5, 6] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (⟨i + 1, h⟩))
  have stepP5 : P 5 → P 2 ∨ P 6 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [2, 6] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepP6 : P 6 → P 2 ∨ P 3 ∨ P 7 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [2, 3, 7] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (⟨i + 1, h⟩))
  have stepQ1 : Q 1 → Q 3 ∨ Q 5 ∨ Q 6 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [3, 5, 6] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (⟨i + 1, h⟩))
  have stepQ2 : Q 2 → Q 1 ∨ Q 3 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [1, 3] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepQ3 : Q 3 → Q 4 ∨ Q 6 ∨ Q 7 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [4, 6, 7] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (⟨i + 1, h⟩))
  have stepQ4 : Q 4 → Q 0 ∨ Q 7 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [0, 7] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  exact
    Or.elim (stepP0 hp0)
      (fun hp1 => Or.elim (stepQ2 hq2)
        (fun hq1 => disj hp1 hq1)
        (fun hq3 => Or.elim (stepP1 hp1)
          (fun hp3 => disj hp3 hq3)
          (fun r => Or.elim r
            (fun hp5 => Or.elim (stepP5 hp5)
              (fun hp2 => disj hp2 hq2)
              (fun hp6 => Or.elim (stepP6 hp6)
                (fun hp2 => disj hp2 hq2)
                (fun r => Or.elim r
                  (fun hp3 => disj hp3 hq3)
                  (fun hp7 => Or.elim (stepQ3 hq3)
                    (fun hq4 => Or.elim (stepQ4 hq4) (fun hq0 => disj hp0 hq0) (fun hq7 => disj hp7 hq7))
                    (fun r => Or.elim r (fun hq6 => disj hp6 hq6) (fun hq7 => disj hp7 hq7))))))
            (fun hp6 => Or.elim (stepP6 hp6)
              (fun hp2 => disj hp2 hq2)
              (fun r => Or.elim r
                (fun hp3 => disj hp3 hq3)
                (fun hp7 => Or.elim (stepQ3 hq3)
                  (fun hq4 => Or.elim (stepQ4 hq4) (fun hq0 => disj hp0 hq0) (fun hq7 => disj hp7 hq7))
                  (fun r => Or.elim r (fun hq6 => disj hp6 hq6) (fun hq7 => disj hp7 hq7))))))))
      (fun hp5 => Or.elim (stepP5 hp5)
        (fun hp2 => disj hp2 hq2)
        (fun hp6 => Or.elim (stepQ2 hq2)
          (fun hq1 => Or.elim (stepQ1 hq1)
            (fun hq3 => Or.elim (stepP6 hp6)
              (fun hp2 => disj hp2 hq2)
              (fun r => Or.elim r
                (fun hp3 => disj hp3 hq3)
                (fun hp7 => Or.elim (stepQ3 hq3)
                  (fun hq4 => Or.elim (stepQ4 hq4) (fun hq0 => disj hp0 hq0) (fun hq7 => disj hp7 hq7))
                  (fun r => Or.elim r (fun hq6 => disj hp6 hq6) (fun hq7 => disj hp7 hq7)))))
            (fun r => Or.elim r (fun hq5 => disj hp5 hq5) (fun hq6 => disj hp6 hq6)))
          (fun hq3 => Or.elim (stepP6 hp6)
            (fun hp2 => disj hp2 hq2)
            (fun r => Or.elim r
              (fun hp3 => disj hp3 hq3)
              (fun hp7 => Or.elim (stepQ3 hq3)
                (fun hq4 => Or.elim (stepQ4 hq4) (fun hq0 => disj hp0 hq0) (fun hq7 => disj hp7 hq7))
                (fun r => Or.elim r (fun hq6 => disj hp6 hq6) (fun hq7 => disj hp7 hq7)))))))
