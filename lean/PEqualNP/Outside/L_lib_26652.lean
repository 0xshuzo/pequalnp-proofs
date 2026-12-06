import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26652 :
    let N : List (List ℕ) := [[2, 5], [2, 3], [3, 5], [0, 4, 5, 6], [0, 5, 6, 7], [1, 3, 6], [1, 3, 4, 7], [0, 1, 2, 3, 4, 5, 6]]
    ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  let P : ℕ → Prop := fun w => ∃ i, p i = w
  let Q : ℕ → Prop := fun w => ∃ j, q j = w
  have disj : ∀ {w}, P w → Q w → False := fun ⟨i, hi⟩ ⟨j, hj⟩ => hdisj i j (hi.trans hj.symm)
  have hp0 : P 0 := ⟨0, hp0⟩
  have hq1 : Q 1 := ⟨0, hq0⟩
  have stepP0 : P 0 → P 2 ∨ P 5 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [2, 5] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepP2 : P 2 → P 3 ∨ P 5 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [3, 5] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepP5 : P 5 → P 1 ∨ P 3 ∨ P 6 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [1, 3, 6] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (⟨i + 1, h⟩))
  have stepP6 : P 6 → P 1 ∨ P 3 ∨ P 4 ∨ P 7 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [1, 3, 4, 7] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i + 1, h⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩)))
  have stepQ1 : Q 1 → Q 2 ∨ Q 3 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [2, 3] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepQ2 : Q 2 → Q 3 ∨ Q 5 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [3, 5] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepQ3 : Q 3 → Q 0 ∨ Q 4 ∨ Q 5 ∨ Q 6 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [0, 4, 5, 6] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i + 1, h⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩)))
  have stepQ4 : Q 4 → Q 0 ∨ Q 5 ∨ Q 6 ∨ Q 7 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [0, 5, 6, 7] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (Or.inl ⟨i + 1, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i + 1, h⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩)))
  exact
    Or.elim (stepP0 hp0)
      (fun hp2 => Or.elim (stepQ1 hq1)
        (fun hq2 => disj hp2 hq2)
        (fun hq3 => Or.elim (stepP2 hp2)
          (fun hp3 => disj hp3 hq3)
          (fun hp5 => Or.elim (stepP5 hp5)
            (fun hp1 => disj hp1 hq1)
            (fun r => Or.elim r
              (fun hp3 => disj hp3 hq3)
              (fun hp6 => Or.elim (stepQ3 hq3)
                (fun hq0 => disj hp0 hq0)
                (fun r => Or.elim r
                  (fun hq4 => Or.elim (stepQ4 hq4)
                    (fun hq0 => disj hp0 hq0)
                    (fun r => Or.elim r
                      (fun hq5 => disj hp5 hq5)
                      (fun r => Or.elim r
                        (fun hq6 => disj hp6 hq6)
                        (fun hq7 => Or.elim (stepP6 hp6)
                          (fun hp1 => disj hp1 hq1)
                          (fun r => Or.elim r
                            (fun hp3 => disj hp3 hq3)
                            (fun r => Or.elim r (fun hp4 => disj hp4 hq4) (fun hp7 => disj hp7 hq7)))))))
                  (fun r => Or.elim r (fun hq5 => disj hp5 hq5) (fun hq6 => disj hp6 hq6))))))))
      (fun hp5 => Or.elim (stepQ1 hq1)
        (fun hq2 => Or.elim (stepQ2 hq2)
          (fun hq3 => Or.elim (stepP5 hp5)
            (fun hp1 => disj hp1 hq1)
            (fun r => Or.elim r
              (fun hp3 => disj hp3 hq3)
              (fun hp6 => Or.elim (stepQ3 hq3)
                (fun hq0 => disj hp0 hq0)
                (fun r => Or.elim r
                  (fun hq4 => Or.elim (stepQ4 hq4)
                    (fun hq0 => disj hp0 hq0)
                    (fun r => Or.elim r
                      (fun hq5 => disj hp5 hq5)
                      (fun r => Or.elim r
                        (fun hq6 => disj hp6 hq6)
                        (fun hq7 => Or.elim (stepP6 hp6)
                          (fun hp1 => disj hp1 hq1)
                          (fun r => Or.elim r
                            (fun hp3 => disj hp3 hq3)
                            (fun r => Or.elim r (fun hp4 => disj hp4 hq4) (fun hp7 => disj hp7 hq7)))))))
                  (fun r => Or.elim r (fun hq5 => disj hp5 hq5) (fun hq6 => disj hp6 hq6))))))
          (fun hq5 => disj hp5 hq5))
        (fun hq3 => Or.elim (stepP5 hp5)
          (fun hp1 => disj hp1 hq1)
          (fun r => Or.elim r
            (fun hp3 => disj hp3 hq3)
            (fun hp6 => Or.elim (stepQ3 hq3)
              (fun hq0 => disj hp0 hq0)
              (fun r => Or.elim r
                (fun hq4 => Or.elim (stepQ4 hq4)
                  (fun hq0 => disj hp0 hq0)
                  (fun r => Or.elim r
                    (fun hq5 => disj hp5 hq5)
                    (fun r => Or.elim r
                      (fun hq6 => disj hp6 hq6)
                      (fun hq7 => Or.elim (stepP6 hp6)
                        (fun hp1 => disj hp1 hq1)
                        (fun r => Or.elim r
                          (fun hp3 => disj hp3 hq3)
                          (fun r => Or.elim r (fun hp4 => disj hp4 hq4) (fun hp7 => disj hp7 hq7)))))))
                (fun r => Or.elim r (fun hq5 => disj hp5 hq5) (fun hq6 => disj hp6 hq6)))))))
