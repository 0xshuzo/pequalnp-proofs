import Mathlib.Data.Nat.Notation

theorem PEqualNP.Outside.L_lib_26830 : (
  let N : List (List ℕ) := [[2, 3, 7], [0, 2, 5, 6], [3, 4, 5], [1, 2, 4, 7], [0, 1, 5], [0, 3], [0, 7], [2, 4]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  intro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  let P : ℕ → Prop := fun v => ∃ i, p i = v
  let Q : ℕ → Prop := fun v => ∃ j, q j = v
  have hPQ : ∀ v, P v → Q v → False := fun v ⟨i, hi⟩ ⟨j, hj⟩ => hdisj i j (hi.trans hj.symm)
  have hP : ∀ v, P v → ∃ u, u ∈ ([[2, 3, 7], [0, 2, 5, 6], [3, 4, 5], [1, 2, 4, 7], [0, 1, 5], [0, 3], [0, 7], [2, 4]] : List (List ℕ)).getD v [] ∧ P u := fun v ⟨i, hi⟩ => ⟨p (i + 1), hi ▸ (hstep i).1, i + 1, rfl⟩
  have hQ : ∀ v, Q v → ∃ u, u ∈ ([[2, 3, 7], [0, 2, 5, 6], [3, 4, 5], [1, 2, 4, 7], [0, 1, 5], [0, 3], [0, 7], [2, 4]] : List (List ℕ)).getD v [] ∧ Q u := fun v ⟨j, hj⟩ => ⟨q (j + 1), hj ▸ (hstep j).2, j + 1, rfl⟩
  have hP_0 : P 0 → P 2 ∨ P 3 ∨ P 7 := fun hv => by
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
  have hP_1 : P 1 → P 0 ∨ P 2 ∨ P 5 ∨ P 6 := fun hv => by
    have ⟨u, hu, hcu⟩ := hP 1 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (Or.inl hcu))
        | tail _ hu =>
          cases hu with
          | head => exact Or.inr (Or.inr (Or.inr (hcu)))
          | tail _ hu => cases hu
  have hP_4 : P 4 → P 0 ∨ P 1 ∨ P 5 := fun hv => by
    have ⟨u, hu, hcu⟩ := hP 4 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hP_5 : P 5 → P 0 ∨ P 3 := fun hv => by
    have ⟨u, hu, hcu⟩ := hP 5 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (hcu)
      | tail _ hu => cases hu
  have hQ_0 : Q 0 → Q 2 ∨ Q 3 ∨ Q 7 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 0 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (hcu))
        | tail _ hu => cases hu
  have hQ_2 : Q 2 → Q 3 ∨ Q 4 ∨ Q 5 := fun hv => by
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
  have hQ_3 : Q 3 → Q 1 ∨ Q 2 ∨ Q 4 ∨ Q 7 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 3 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (Or.inl hcu)
      | tail _ hu =>
        cases hu with
        | head => exact Or.inr (Or.inr (Or.inl hcu))
        | tail _ hu =>
          cases hu with
          | head => exact Or.inr (Or.inr (Or.inr (hcu)))
          | tail _ hu => cases hu
  have hQ_5 : Q 5 → Q 0 ∨ Q 3 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 5 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (hcu)
      | tail _ hu => cases hu
  have hQ_6 : Q 6 → Q 0 ∨ Q 7 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 6 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (hcu)
      | tail _ hu => cases hu
  have hQ_7 : Q 7 → Q 2 ∨ Q 4 := fun hv => by
    have ⟨u, hu, hcu⟩ := hQ 7 hv
    cases hu with
    | head => exact Or.inl hcu
    | tail _ hu =>
      cases hu with
      | head => exact Or.inr (hcu)
      | tail _ hu => cases hu
  have p4 : P 4 := ⟨0, hp0⟩
  have q6 : Q 6 := ⟨0, hq0⟩
  have hbr := hQ_6 q6
  cases hbr with
  | inl q0 =>
    have hbr := hP_4 p4
    cases hbr with
    | inl p0 =>
      exact hPQ 0 p0 q0
    | inr hbr =>
      cases hbr with
      | inl p1 =>
        have hbr := hP_1 p1
        cases hbr with
        | inl p0 =>
          exact hPQ 0 p0 q0
        | inr hbr =>
          cases hbr with
          | inl p2 =>
            have hbr := hQ_0 q0
            cases hbr with
            | inl q2 =>
              exact hPQ 2 p2 q2
            | inr hbr =>
              cases hbr with
              | inl q3 =>
                have hbr := hQ_3 q3
                cases hbr with
                | inl q1 =>
                  exact hPQ 1 p1 q1
                | inr hbr =>
                  cases hbr with
                  | inl q2 =>
                    exact hPQ 2 p2 q2
                  | inr hbr =>
                    cases hbr with
                    | inl q4 =>
                      exact hPQ 4 p4 q4
                    | inr q7 =>
                      have hbr := hQ_7 q7
                      cases hbr with
                      | inl q2 =>
                        exact hPQ 2 p2 q2
                      | inr q4 =>
                        exact hPQ 4 p4 q4
              | inr q7 =>
                have hbr := hQ_7 q7
                cases hbr with
                | inl q2 =>
                  exact hPQ 2 p2 q2
                | inr q4 =>
                  exact hPQ 4 p4 q4
          | inr hbr =>
            cases hbr with
            | inl p5 =>
              have hbr := hP_5 p5
              cases hbr with
              | inl p0 =>
                exact hPQ 0 p0 q0
              | inr p3 =>
                have hbr := hQ_0 q0
                cases hbr with
                | inl q2 =>
                  have hbr := hQ_2 q2
                  cases hbr with
                  | inl q3 =>
                    exact hPQ 3 p3 q3
                  | inr hbr =>
                    cases hbr with
                    | inl q4 =>
                      exact hPQ 4 p4 q4
                    | inr q5 =>
                      exact hPQ 5 p5 q5
                | inr hbr =>
                  cases hbr with
                  | inl q3 =>
                    exact hPQ 3 p3 q3
                  | inr q7 =>
                    have hbr := hQ_7 q7
                    cases hbr with
                    | inl q2 =>
                      have hbr := hQ_2 q2
                      cases hbr with
                      | inl q3 =>
                        exact hPQ 3 p3 q3
                      | inr hbr =>
                        cases hbr with
                        | inl q4 =>
                          exact hPQ 4 p4 q4
                        | inr q5 =>
                          exact hPQ 5 p5 q5
                    | inr q4 =>
                      exact hPQ 4 p4 q4
            | inr p6 =>
              exact hPQ 6 p6 q6
      | inr p5 =>
        have hbr := hP_5 p5
        cases hbr with
        | inl p0 =>
          exact hPQ 0 p0 q0
        | inr p3 =>
          have hbr := hQ_0 q0
          cases hbr with
          | inl q2 =>
            have hbr := hQ_2 q2
            cases hbr with
            | inl q3 =>
              exact hPQ 3 p3 q3
            | inr hbr =>
              cases hbr with
              | inl q4 =>
                exact hPQ 4 p4 q4
              | inr q5 =>
                exact hPQ 5 p5 q5
          | inr hbr =>
            cases hbr with
            | inl q3 =>
              exact hPQ 3 p3 q3
            | inr q7 =>
              have hbr := hQ_7 q7
              cases hbr with
              | inl q2 =>
                have hbr := hQ_2 q2
                cases hbr with
                | inl q3 =>
                  exact hPQ 3 p3 q3
                | inr hbr =>
                  cases hbr with
                  | inl q4 =>
                    exact hPQ 4 p4 q4
                  | inr q5 =>
                    exact hPQ 5 p5 q5
              | inr q4 =>
                exact hPQ 4 p4 q4
  | inr q7 =>
    have hbr := hQ_7 q7
    cases hbr with
    | inl q2 =>
      have hbr := hQ_2 q2
      cases hbr with
      | inl q3 =>
        have hbr := hP_4 p4
        cases hbr with
        | inl p0 =>
          have hbr := hP_0 p0
          cases hbr with
          | inl p2 =>
            exact hPQ 2 p2 q2
          | inr hbr =>
            cases hbr with
            | inl p3 =>
              exact hPQ 3 p3 q3
            | inr p7 =>
              exact hPQ 7 p7 q7
        | inr hbr =>
          cases hbr with
          | inl p1 =>
            have hbr := hP_1 p1
            cases hbr with
            | inl p0 =>
              have hbr := hP_0 p0
              cases hbr with
              | inl p2 =>
                exact hPQ 2 p2 q2
              | inr hbr =>
                cases hbr with
                | inl p3 =>
                  exact hPQ 3 p3 q3
                | inr p7 =>
                  exact hPQ 7 p7 q7
            | inr hbr =>
              cases hbr with
              | inl p2 =>
                exact hPQ 2 p2 q2
              | inr hbr =>
                cases hbr with
                | inl p5 =>
                  have hbr := hP_5 p5
                  cases hbr with
                  | inl p0 =>
                    have hbr := hP_0 p0
                    cases hbr with
                    | inl p2 =>
                      exact hPQ 2 p2 q2
                    | inr hbr =>
                      cases hbr with
                      | inl p3 =>
                        exact hPQ 3 p3 q3
                      | inr p7 =>
                        exact hPQ 7 p7 q7
                  | inr p3 =>
                    exact hPQ 3 p3 q3
                | inr p6 =>
                  exact hPQ 6 p6 q6
          | inr p5 =>
            have hbr := hP_5 p5
            cases hbr with
            | inl p0 =>
              have hbr := hP_0 p0
              cases hbr with
              | inl p2 =>
                exact hPQ 2 p2 q2
              | inr hbr =>
                cases hbr with
                | inl p3 =>
                  exact hPQ 3 p3 q3
                | inr p7 =>
                  exact hPQ 7 p7 q7
            | inr p3 =>
              exact hPQ 3 p3 q3
      | inr hbr =>
        cases hbr with
        | inl q4 =>
          exact hPQ 4 p4 q4
        | inr q5 =>
          have hbr := hP_4 p4
          cases hbr with
          | inl p0 =>
            have hbr := hP_0 p0
            cases hbr with
            | inl p2 =>
              exact hPQ 2 p2 q2
            | inr hbr =>
              cases hbr with
              | inl p3 =>
                have hbr := hQ_5 q5
                cases hbr with
                | inl q0 =>
                  exact hPQ 0 p0 q0
                | inr q3 =>
                  exact hPQ 3 p3 q3
              | inr p7 =>
                exact hPQ 7 p7 q7
          | inr hbr =>
            cases hbr with
            | inl p1 =>
              have hbr := hP_1 p1
              cases hbr with
              | inl p0 =>
                have hbr := hP_0 p0
                cases hbr with
                | inl p2 =>
                  exact hPQ 2 p2 q2
                | inr hbr =>
                  cases hbr with
                  | inl p3 =>
                    have hbr := hQ_5 q5
                    cases hbr with
                    | inl q0 =>
                      exact hPQ 0 p0 q0
                    | inr q3 =>
                      exact hPQ 3 p3 q3
                  | inr p7 =>
                    exact hPQ 7 p7 q7
              | inr hbr =>
                cases hbr with
                | inl p2 =>
                  exact hPQ 2 p2 q2
                | inr hbr =>
                  cases hbr with
                  | inl p5 =>
                    exact hPQ 5 p5 q5
                  | inr p6 =>
                    exact hPQ 6 p6 q6
            | inr p5 =>
              exact hPQ 5 p5 q5
    | inr q4 =>
      exact hPQ 4 p4 q4
