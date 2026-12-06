import Mathlib.Data.Nat.Notation

theorem PEqualNP.Outside.L_lib_27004 : (
  let N : List (List ℕ) := [[2, 5, 8], [2, 3, 4], [3, 5, 6], [4, 6, 7], [0, 7], [6, 8, 9], [7, 9, 10], [0, 10], [1, 9], [1, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  intro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  let P : ℕ → Prop := fun v => ∃ i, p i = v
  let Q : ℕ → Prop := fun v => ∃ j, q j = v
  have hPQ : ∀ v, P v → Q v → False := fun v ⟨i, hi⟩ ⟨j, hj⟩ => hdisj i j (hi.trans hj.symm)
  have hP : ∀ v, P v → ∃ u, u ∈ ([[2, 5, 8], [2, 3, 4], [3, 5, 6], [4, 6, 7], [0, 7], [6, 8, 9], [7, 9, 10], [0, 10], [1, 9], [1, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]] : List (List ℕ)).getD v [] ∧ P u := fun v ⟨i, hi⟩ => ⟨p (i + 1), hi ▸ (hstep i).1, i + 1, rfl⟩
  have hQ : ∀ v, Q v → ∃ u, u ∈ ([[2, 5, 8], [2, 3, 4], [3, 5, 6], [4, 6, 7], [0, 7], [6, 8, 9], [7, 9, 10], [0, 10], [1, 9], [1, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]] : List (List ℕ)).getD v [] ∧ Q u := fun v ⟨j, hj⟩ => ⟨q (j + 1), hj ▸ (hstep j).2, j + 1, rfl⟩
  have hP_0 : P 0 → P 2 ∨ P 5 ∨ P 8 := fun hv => by
    have ⟨u, hu, hcu⟩ := hP 0 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hP_2 : P 2 → P 3 ∨ P 5 ∨ P 6 := fun hv => by
    have ⟨u, hu, hcu⟩ := hP 2 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hP_3 : P 3 → P 4 ∨ P 6 ∨ P 7 := fun hv => by
    have ⟨u, hu, hcu⟩ := hP 3 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hP_5 : P 5 → P 6 ∨ P 8 ∨ P 9 := fun hv => by
    have ⟨u, hu, hcu⟩ := hP 5 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hP_6 : P 6 → P 7 ∨ P 9 ∨ P 10 := fun hv => by
    have ⟨u, hu, hcu⟩ := hP 6 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hP_8 : P 8 → P 1 ∨ P 9 := fun hv => by
    have ⟨u, hu, hcu⟩ := hP 8 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (hcu)
      | tail _ hu => cases hu
  have hP_9 : P 9 → P 1 ∨ P 10 := fun hv => by
    have ⟨u, hu, hcu⟩ := hP 9 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (hcu)
      | tail _ hu => cases hu
  have hQ_1 : Q 1 → Q 2 ∨ Q 3 ∨ Q 4 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 1 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hQ_2 : Q 2 → Q 3 ∨ Q 5 ∨ Q 6 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 2 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hQ_3 : Q 3 → Q 4 ∨ Q 6 ∨ Q 7 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 3 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hQ_4 : Q 4 → Q 0 ∨ Q 7 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 4 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (hcu)
      | tail _ hu => cases hu
  have hQ_5 : Q 5 → Q 6 ∨ Q 8 ∨ Q 9 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 5 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hQ_6 : Q 6 → Q 7 ∨ Q 9 ∨ Q 10 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 6 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hQ_7 : Q 7 → Q 0 ∨ Q 10 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 7 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (hcu)
      | tail _ hu => cases hu
  have p0 : P 0 := ⟨0, hp0⟩
  have q1 : Q 1 := ⟨0, hq0⟩
  have hbr := hP_0 p0
  cases hbr with
  | inl p2 =>
    have hbr := hQ_1 q1
    cases hbr with
    | inl q2 =>
      exact hPQ 2 p2 q2
    | inr hbr =>
      cases hbr with
      | inl q3 =>
        have hbr := hP_2 p2
        cases hbr with
        | inl p3 =>
          exact hPQ 3 p3 q3
        | inr hbr =>
          cases hbr with
          | inl p5 =>
            have hbr := hP_5 p5
            cases hbr with
            | inl p6 =>
              have hbr := hQ_3 q3
              cases hbr with
              | inl q4 =>
                have hbr := hQ_4 q4
                cases hbr with
                | inl q0 =>
                  exact hPQ 0 p0 q0
                | inr q7 =>
                  have hbr := hQ_7 q7
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q10 =>
                    have hbr := hP_6 p6
                    cases hbr with
                    | inl p7 =>
                      exact hPQ 7 p7 q7
                    | inr hbr =>
                      cases hbr with
                      | inl p9 =>
                        have hbr := hP_9 p9
                        cases hbr with
                        | inl p1 =>
                          exact hPQ 1 p1 q1
                        | inr p10 =>
                          exact hPQ 10 p10 q10
                      | inr p10 =>
                        exact hPQ 10 p10 q10
              | inr hbr =>
                cases hbr with
                | inl q6 =>
                  exact hPQ 6 p6 q6
                | inr q7 =>
                  have hbr := hQ_7 q7
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q10 =>
                    have hbr := hP_6 p6
                    cases hbr with
                    | inl p7 =>
                      exact hPQ 7 p7 q7
                    | inr hbr =>
                      cases hbr with
                      | inl p9 =>
                        have hbr := hP_9 p9
                        cases hbr with
                        | inl p1 =>
                          exact hPQ 1 p1 q1
                        | inr p10 =>
                          exact hPQ 10 p10 q10
                      | inr p10 =>
                        exact hPQ 10 p10 q10
            | inr hbr =>
              cases hbr with
              | inl p8 =>
                have hbr := hP_8 p8
                cases hbr with
                | inl p1 =>
                  exact hPQ 1 p1 q1
                | inr p9 =>
                  have hbr := hP_9 p9
                  cases hbr with
                  | inl p1 =>
                    exact hPQ 1 p1 q1
                  | inr p10 =>
                    have hbr := hQ_3 q3
                    cases hbr with
                    | inl q4 =>
                      have hbr := hQ_4 q4
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q7 =>
                        have hbr := hQ_7 q7
                        cases hbr with
                        | inl q0 =>
                          exact hPQ 0 p0 q0
                        | inr q10 =>
                          exact hPQ 10 p10 q10
                    | inr hbr =>
                      cases hbr with
                      | inl q6 =>
                        have hbr := hQ_6 q6
                        cases hbr with
                        | inl q7 =>
                          have hbr := hQ_7 q7
                          cases hbr with
                          | inl q0 =>
                            exact hPQ 0 p0 q0
                          | inr q10 =>
                            exact hPQ 10 p10 q10
                        | inr hbr =>
                          cases hbr with
                          | inl q9 =>
                            exact hPQ 9 p9 q9
                          | inr q10 =>
                            exact hPQ 10 p10 q10
                      | inr q7 =>
                        have hbr := hQ_7 q7
                        cases hbr with
                        | inl q0 =>
                          exact hPQ 0 p0 q0
                        | inr q10 =>
                          exact hPQ 10 p10 q10
              | inr p9 =>
                have hbr := hP_9 p9
                cases hbr with
                | inl p1 =>
                  exact hPQ 1 p1 q1
                | inr p10 =>
                  have hbr := hQ_3 q3
                  cases hbr with
                  | inl q4 =>
                    have hbr := hQ_4 q4
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                  | inr hbr =>
                    cases hbr with
                    | inl q6 =>
                      have hbr := hQ_6 q6
                      cases hbr with
                      | inl q7 =>
                        have hbr := hQ_7 q7
                        cases hbr with
                        | inl q0 =>
                          exact hPQ 0 p0 q0
                        | inr q10 =>
                          exact hPQ 10 p10 q10
                      | inr hbr =>
                        cases hbr with
                        | inl q9 =>
                          exact hPQ 9 p9 q9
                        | inr q10 =>
                          exact hPQ 10 p10 q10
                    | inr q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
          | inr p6 =>
            have hbr := hQ_3 q3
            cases hbr with
            | inl q4 =>
              have hbr := hQ_4 q4
              cases hbr with
              | inl q0 =>
                exact hPQ 0 p0 q0
              | inr q7 =>
                have hbr := hQ_7 q7
                cases hbr with
                | inl q0 =>
                  exact hPQ 0 p0 q0
                | inr q10 =>
                  have hbr := hP_6 p6
                  cases hbr with
                  | inl p7 =>
                    exact hPQ 7 p7 q7
                  | inr hbr =>
                    cases hbr with
                    | inl p9 =>
                      have hbr := hP_9 p9
                      cases hbr with
                      | inl p1 =>
                        exact hPQ 1 p1 q1
                      | inr p10 =>
                        exact hPQ 10 p10 q10
                    | inr p10 =>
                      exact hPQ 10 p10 q10
            | inr hbr =>
              cases hbr with
              | inl q6 =>
                exact hPQ 6 p6 q6
              | inr q7 =>
                have hbr := hQ_7 q7
                cases hbr with
                | inl q0 =>
                  exact hPQ 0 p0 q0
                | inr q10 =>
                  have hbr := hP_6 p6
                  cases hbr with
                  | inl p7 =>
                    exact hPQ 7 p7 q7
                  | inr hbr =>
                    cases hbr with
                    | inl p9 =>
                      have hbr := hP_9 p9
                      cases hbr with
                      | inl p1 =>
                        exact hPQ 1 p1 q1
                      | inr p10 =>
                        exact hPQ 10 p10 q10
                    | inr p10 =>
                      exact hPQ 10 p10 q10
      | inr q4 =>
        have hbr := hQ_4 q4
        cases hbr with
        | inl q0 =>
          exact hPQ 0 p0 q0
        | inr q7 =>
          have hbr := hQ_7 q7
          cases hbr with
          | inl q0 =>
            exact hPQ 0 p0 q0
          | inr q10 =>
            have hbr := hP_2 p2
            cases hbr with
            | inl p3 =>
              have hbr := hP_3 p3
              cases hbr with
              | inl p4 =>
                exact hPQ 4 p4 q4
              | inr hbr =>
                cases hbr with
                | inl p6 =>
                  have hbr := hP_6 p6
                  cases hbr with
                  | inl p7 =>
                    exact hPQ 7 p7 q7
                  | inr hbr =>
                    cases hbr with
                    | inl p9 =>
                      have hbr := hP_9 p9
                      cases hbr with
                      | inl p1 =>
                        exact hPQ 1 p1 q1
                      | inr p10 =>
                        exact hPQ 10 p10 q10
                    | inr p10 =>
                      exact hPQ 10 p10 q10
                | inr p7 =>
                  exact hPQ 7 p7 q7
            | inr hbr =>
              cases hbr with
              | inl p5 =>
                have hbr := hP_5 p5
                cases hbr with
                | inl p6 =>
                  have hbr := hP_6 p6
                  cases hbr with
                  | inl p7 =>
                    exact hPQ 7 p7 q7
                  | inr hbr =>
                    cases hbr with
                    | inl p9 =>
                      have hbr := hP_9 p9
                      cases hbr with
                      | inl p1 =>
                        exact hPQ 1 p1 q1
                      | inr p10 =>
                        exact hPQ 10 p10 q10
                    | inr p10 =>
                      exact hPQ 10 p10 q10
                | inr hbr =>
                  cases hbr with
                  | inl p8 =>
                    have hbr := hP_8 p8
                    cases hbr with
                    | inl p1 =>
                      exact hPQ 1 p1 q1
                    | inr p9 =>
                      have hbr := hP_9 p9
                      cases hbr with
                      | inl p1 =>
                        exact hPQ 1 p1 q1
                      | inr p10 =>
                        exact hPQ 10 p10 q10
                  | inr p9 =>
                    have hbr := hP_9 p9
                    cases hbr with
                    | inl p1 =>
                      exact hPQ 1 p1 q1
                    | inr p10 =>
                      exact hPQ 10 p10 q10
              | inr p6 =>
                have hbr := hP_6 p6
                cases hbr with
                | inl p7 =>
                  exact hPQ 7 p7 q7
                | inr hbr =>
                  cases hbr with
                  | inl p9 =>
                    have hbr := hP_9 p9
                    cases hbr with
                    | inl p1 =>
                      exact hPQ 1 p1 q1
                    | inr p10 =>
                      exact hPQ 10 p10 q10
                  | inr p10 =>
                    exact hPQ 10 p10 q10
  | inr hbr =>
    cases hbr with
    | inl p5 =>
      have hbr := hP_5 p5
      cases hbr with
      | inl p6 =>
        have hbr := hP_6 p6
        cases hbr with
        | inl p7 =>
          have hbr := hQ_1 q1
          cases hbr with
          | inl q2 =>
            have hbr := hQ_2 q2
            cases hbr with
            | inl q3 =>
              have hbr := hQ_3 q3
              cases hbr with
              | inl q4 =>
                have hbr := hQ_4 q4
                cases hbr with
                | inl q0 =>
                  exact hPQ 0 p0 q0
                | inr q7 =>
                  exact hPQ 7 p7 q7
              | inr hbr =>
                cases hbr with
                | inl q6 =>
                  exact hPQ 6 p6 q6
                | inr q7 =>
                  exact hPQ 7 p7 q7
            | inr hbr =>
              cases hbr with
              | inl q5 =>
                exact hPQ 5 p5 q5
              | inr q6 =>
                exact hPQ 6 p6 q6
          | inr hbr =>
            cases hbr with
            | inl q3 =>
              have hbr := hQ_3 q3
              cases hbr with
              | inl q4 =>
                have hbr := hQ_4 q4
                cases hbr with
                | inl q0 =>
                  exact hPQ 0 p0 q0
                | inr q7 =>
                  exact hPQ 7 p7 q7
              | inr hbr =>
                cases hbr with
                | inl q6 =>
                  exact hPQ 6 p6 q6
                | inr q7 =>
                  exact hPQ 7 p7 q7
            | inr q4 =>
              have hbr := hQ_4 q4
              cases hbr with
              | inl q0 =>
                exact hPQ 0 p0 q0
              | inr q7 =>
                exact hPQ 7 p7 q7
        | inr hbr =>
          cases hbr with
          | inl p9 =>
            have hbr := hP_9 p9
            cases hbr with
            | inl p1 =>
              exact hPQ 1 p1 q1
            | inr p10 =>
              have hbr := hQ_1 q1
              cases hbr with
              | inl q2 =>
                have hbr := hQ_2 q2
                cases hbr with
                | inl q3 =>
                  have hbr := hQ_3 q3
                  cases hbr with
                  | inl q4 =>
                    have hbr := hQ_4 q4
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                  | inr hbr =>
                    cases hbr with
                    | inl q6 =>
                      exact hPQ 6 p6 q6
                    | inr q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                | inr hbr =>
                  cases hbr with
                  | inl q5 =>
                    exact hPQ 5 p5 q5
                  | inr q6 =>
                    exact hPQ 6 p6 q6
              | inr hbr =>
                cases hbr with
                | inl q3 =>
                  have hbr := hQ_3 q3
                  cases hbr with
                  | inl q4 =>
                    have hbr := hQ_4 q4
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                  | inr hbr =>
                    cases hbr with
                    | inl q6 =>
                      exact hPQ 6 p6 q6
                    | inr q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                | inr q4 =>
                  have hbr := hQ_4 q4
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
          | inr p10 =>
            have hbr := hQ_1 q1
            cases hbr with
            | inl q2 =>
              have hbr := hQ_2 q2
              cases hbr with
              | inl q3 =>
                have hbr := hQ_3 q3
                cases hbr with
                | inl q4 =>
                  have hbr := hQ_4 q4
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
                | inr hbr =>
                  cases hbr with
                  | inl q6 =>
                    exact hPQ 6 p6 q6
                  | inr q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
              | inr hbr =>
                cases hbr with
                | inl q5 =>
                  exact hPQ 5 p5 q5
                | inr q6 =>
                  exact hPQ 6 p6 q6
            | inr hbr =>
              cases hbr with
              | inl q3 =>
                have hbr := hQ_3 q3
                cases hbr with
                | inl q4 =>
                  have hbr := hQ_4 q4
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
                | inr hbr =>
                  cases hbr with
                  | inl q6 =>
                    exact hPQ 6 p6 q6
                  | inr q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
              | inr q4 =>
                have hbr := hQ_4 q4
                cases hbr with
                | inl q0 =>
                  exact hPQ 0 p0 q0
                | inr q7 =>
                  have hbr := hQ_7 q7
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q10 =>
                    exact hPQ 10 p10 q10
      | inr hbr =>
        cases hbr with
        | inl p8 =>
          have hbr := hP_8 p8
          cases hbr with
          | inl p1 =>
            exact hPQ 1 p1 q1
          | inr p9 =>
            have hbr := hP_9 p9
            cases hbr with
            | inl p1 =>
              exact hPQ 1 p1 q1
            | inr p10 =>
              have hbr := hQ_1 q1
              cases hbr with
              | inl q2 =>
                have hbr := hQ_2 q2
                cases hbr with
                | inl q3 =>
                  have hbr := hQ_3 q3
                  cases hbr with
                  | inl q4 =>
                    have hbr := hQ_4 q4
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                  | inr hbr =>
                    cases hbr with
                    | inl q6 =>
                      have hbr := hQ_6 q6
                      cases hbr with
                      | inl q7 =>
                        have hbr := hQ_7 q7
                        cases hbr with
                        | inl q0 =>
                          exact hPQ 0 p0 q0
                        | inr q10 =>
                          exact hPQ 10 p10 q10
                      | inr hbr =>
                        cases hbr with
                        | inl q9 =>
                          exact hPQ 9 p9 q9
                        | inr q10 =>
                          exact hPQ 10 p10 q10
                    | inr q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                | inr hbr =>
                  cases hbr with
                  | inl q5 =>
                    exact hPQ 5 p5 q5
                  | inr q6 =>
                    have hbr := hQ_6 q6
                    cases hbr with
                    | inl q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                    | inr hbr =>
                      cases hbr with
                      | inl q9 =>
                        exact hPQ 9 p9 q9
                      | inr q10 =>
                        exact hPQ 10 p10 q10
              | inr hbr =>
                cases hbr with
                | inl q3 =>
                  have hbr := hQ_3 q3
                  cases hbr with
                  | inl q4 =>
                    have hbr := hQ_4 q4
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                  | inr hbr =>
                    cases hbr with
                    | inl q6 =>
                      have hbr := hQ_6 q6
                      cases hbr with
                      | inl q7 =>
                        have hbr := hQ_7 q7
                        cases hbr with
                        | inl q0 =>
                          exact hPQ 0 p0 q0
                        | inr q10 =>
                          exact hPQ 10 p10 q10
                      | inr hbr =>
                        cases hbr with
                        | inl q9 =>
                          exact hPQ 9 p9 q9
                        | inr q10 =>
                          exact hPQ 10 p10 q10
                    | inr q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                | inr q4 =>
                  have hbr := hQ_4 q4
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
        | inr p9 =>
          have hbr := hP_9 p9
          cases hbr with
          | inl p1 =>
            exact hPQ 1 p1 q1
          | inr p10 =>
            have hbr := hQ_1 q1
            cases hbr with
            | inl q2 =>
              have hbr := hQ_2 q2
              cases hbr with
              | inl q3 =>
                have hbr := hQ_3 q3
                cases hbr with
                | inl q4 =>
                  have hbr := hQ_4 q4
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
                | inr hbr =>
                  cases hbr with
                  | inl q6 =>
                    have hbr := hQ_6 q6
                    cases hbr with
                    | inl q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                    | inr hbr =>
                      cases hbr with
                      | inl q9 =>
                        exact hPQ 9 p9 q9
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                  | inr q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
              | inr hbr =>
                cases hbr with
                | inl q5 =>
                  exact hPQ 5 p5 q5
                | inr q6 =>
                  have hbr := hQ_6 q6
                  cases hbr with
                  | inl q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
                  | inr hbr =>
                    cases hbr with
                    | inl q9 =>
                      exact hPQ 9 p9 q9
                    | inr q10 =>
                      exact hPQ 10 p10 q10
            | inr hbr =>
              cases hbr with
              | inl q3 =>
                have hbr := hQ_3 q3
                cases hbr with
                | inl q4 =>
                  have hbr := hQ_4 q4
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
                | inr hbr =>
                  cases hbr with
                  | inl q6 =>
                    have hbr := hQ_6 q6
                    cases hbr with
                    | inl q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q0 =>
                        exact hPQ 0 p0 q0
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                    | inr hbr =>
                      cases hbr with
                      | inl q9 =>
                        exact hPQ 9 p9 q9
                      | inr q10 =>
                        exact hPQ 10 p10 q10
                  | inr q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
              | inr q4 =>
                have hbr := hQ_4 q4
                cases hbr with
                | inl q0 =>
                  exact hPQ 0 p0 q0
                | inr q7 =>
                  have hbr := hQ_7 q7
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q10 =>
                    exact hPQ 10 p10 q10
    | inr p8 =>
      have hbr := hP_8 p8
      cases hbr with
      | inl p1 =>
        exact hPQ 1 p1 q1
      | inr p9 =>
        have hbr := hP_9 p9
        cases hbr with
        | inl p1 =>
          exact hPQ 1 p1 q1
        | inr p10 =>
          have hbr := hQ_1 q1
          cases hbr with
          | inl q2 =>
            have hbr := hQ_2 q2
            cases hbr with
            | inl q3 =>
              have hbr := hQ_3 q3
              cases hbr with
              | inl q4 =>
                have hbr := hQ_4 q4
                cases hbr with
                | inl q0 =>
                  exact hPQ 0 p0 q0
                | inr q7 =>
                  have hbr := hQ_7 q7
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q10 =>
                    exact hPQ 10 p10 q10
              | inr hbr =>
                cases hbr with
                | inl q6 =>
                  have hbr := hQ_6 q6
                  cases hbr with
                  | inl q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
                  | inr hbr =>
                    cases hbr with
                    | inl q9 =>
                      exact hPQ 9 p9 q9
                    | inr q10 =>
                      exact hPQ 10 p10 q10
                | inr q7 =>
                  have hbr := hQ_7 q7
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q10 =>
                    exact hPQ 10 p10 q10
            | inr hbr =>
              cases hbr with
              | inl q5 =>
                have hbr := hQ_5 q5
                cases hbr with
                | inl q6 =>
                  have hbr := hQ_6 q6
                  cases hbr with
                  | inl q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
                  | inr hbr =>
                    cases hbr with
                    | inl q9 =>
                      exact hPQ 9 p9 q9
                    | inr q10 =>
                      exact hPQ 10 p10 q10
                | inr hbr =>
                  cases hbr with
                  | inl q8 =>
                    exact hPQ 8 p8 q8
                  | inr q9 =>
                    exact hPQ 9 p9 q9
              | inr q6 =>
                have hbr := hQ_6 q6
                cases hbr with
                | inl q7 =>
                  have hbr := hQ_7 q7
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q10 =>
                    exact hPQ 10 p10 q10
                | inr hbr =>
                  cases hbr with
                  | inl q9 =>
                    exact hPQ 9 p9 q9
                  | inr q10 =>
                    exact hPQ 10 p10 q10
          | inr hbr =>
            cases hbr with
            | inl q3 =>
              have hbr := hQ_3 q3
              cases hbr with
              | inl q4 =>
                have hbr := hQ_4 q4
                cases hbr with
                | inl q0 =>
                  exact hPQ 0 p0 q0
                | inr q7 =>
                  have hbr := hQ_7 q7
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q10 =>
                    exact hPQ 10 p10 q10
              | inr hbr =>
                cases hbr with
                | inl q6 =>
                  have hbr := hQ_6 q6
                  cases hbr with
                  | inl q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q10 =>
                      exact hPQ 10 p10 q10
                  | inr hbr =>
                    cases hbr with
                    | inl q9 =>
                      exact hPQ 9 p9 q9
                    | inr q10 =>
                      exact hPQ 10 p10 q10
                | inr q7 =>
                  have hbr := hQ_7 q7
                  cases hbr with
                  | inl q0 =>
                    exact hPQ 0 p0 q0
                  | inr q10 =>
                    exact hPQ 10 p10 q10
            | inr q4 =>
              have hbr := hQ_4 q4
              cases hbr with
              | inl q0 =>
                exact hPQ 0 p0 q0
              | inr q7 =>
                have hbr := hQ_7 q7
                cases hbr with
                | inl q0 =>
                  exact hPQ 0 p0 q0
                | inr q10 =>
                  exact hPQ 10 p10 q10
