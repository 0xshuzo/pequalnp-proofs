import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26743 :
    let N : List (List ℕ) := [[1, 5], [2, 3], [3, 6], [0, 4], [0, 1], [1, 2], [3, 4]]
    ¬ (∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  let P : ℕ → Prop := fun w => ∃ i, p i = w
  let Q : ℕ → Prop := fun w => ∃ j, q j = w
  have disj : ∀ {w}, P w → Q w → False := fun ⟨i, hi⟩ ⟨j, hj⟩ => hdisj i j (hi.trans hj.symm)
  have hp2 : P 2 := ⟨0, hp0⟩
  have hq4 : Q 4 := ⟨0, hq0⟩
  have stepP2 : P 2 → P 3 ∨ P 6 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [3, 6] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepP3 : P 3 → P 0 ∨ P 4 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [0, 4] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepP6 : P 6 → P 3 ∨ P 4 := by
    rintro ⟨i, hi⟩
    have hm : p (i + 1) ∈ [3, 4] := by have h1 := (hstep i).1; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepQ1 : Q 1 → Q 2 ∨ Q 3 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [2, 3] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  have stepQ4 : Q 4 → Q 0 ∨ Q 1 := by
    rintro ⟨i, hi⟩
    have hm : q (i + 1) ∈ [0, 1] := by have h1 := (hstep i).2; rw [hi] at h1; exact h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr (⟨i + 1, h⟩)
  exact
    Or.elim (stepP2 hp2)
      (fun hp3 => Or.elim (stepP3 hp3)
        (fun hp0 => Or.elim (stepQ4 hq4)
          (fun hq0 => disj hp0 hq0)
          (fun hq1 => Or.elim (stepQ1 hq1) (fun hq2 => disj hp2 hq2) (fun hq3 => disj hp3 hq3)))
        (fun hp4 => disj hp4 hq4))
      (fun hp6 => Or.elim (stepP6 hp6)
        (fun hp3 => Or.elim (stepP3 hp3)
          (fun hp0 => Or.elim (stepQ4 hq4)
            (fun hq0 => disj hp0 hq0)
            (fun hq1 => Or.elim (stepQ1 hq1) (fun hq2 => disj hp2 hq2) (fun hq3 => disj hp3 hq3)))
          (fun hp4 => disj hp4 hq4))
        (fun hp4 => disj hp4 hq4))
