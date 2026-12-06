import Mathlib.Tactic.IntervalCases

theorem PEqualNP.Outside.L_lib_25975 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[1, 3, 5], [7, 3, 8], [11, 12, 15], [16, 5, 18], [15, 20, 22], [25, 12, 1], [14, 4, 16], [21, 1, 27], [25, 12, 27], [21, 7, 19], [0, 14, 3], [15, 3, 6], [8, 29, 30], [13, 23, 4], [30, 33, 18], [35, 22, 37], [37, 34, 10], [34, 18, 17], [10, 24, 32], [31, 15, 36], [29, 3, 9], [24, 39, 6], [39, 30, 9]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    minl Cl
  ) := by
  intro Cl hCl
  subst Cl
  dsimp only
  intro c hc
  have hc23 : c < 23 := by simpa using hc
  clear hc
  interval_cases c
  · refine ⟨fun x => decide (x ∈ [0, 1, 2, 5, 6, 9, 12]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 2, 4, 5, 6, 9, 12]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [1, 3, 4, 5, 7, 10]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 1, 5, 8, 9]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 1, 3, 4, 5, 6, 7, 13]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [1, 3, 4, 5, 6, 7, 10, 13]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 1, 3, 4, 5]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 1, 3, 4, 5, 6, 7, 10, 13]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 1, 3, 4, 5, 6, 7, 10]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [1, 3, 4, 7, 9, 10, 16]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [1, 2, 5, 6, 9, 10, 12]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [1, 7, 10, 12]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 2, 5, 6, 9, 12, 14]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 1, 3, 4, 5, 6, 7, 11, 13, 18]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [1, 3, 4, 7, 10, 16]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 1, 3, 4, 7, 9, 11, 16]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 1, 3, 4, 5, 8, 17]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 1, 3, 4, 5, 8]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [1, 3, 4, 7, 10]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 1, 3, 4, 5, 8, 11, 17, 18]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 2, 5, 6, 9, 12]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [1, 3, 4, 7, 10, 12]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨fun x => decide (x ∈ [0, 2, 5, 6, 9, 13, 14, 15, 16]), ?_⟩
    intro d hd hdc
    have hd23 : d < 23 := by simpa using hd
    clear hd
    interval_cases d
    all_goals
      first
      | (contradiction)
      | exact ⟨0, by decide, 1, by decide, by decide⟩
      | exact ⟨0, by decide, 2, by decide, by decide⟩
