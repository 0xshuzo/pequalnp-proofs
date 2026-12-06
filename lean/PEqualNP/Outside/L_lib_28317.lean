import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28317 :
  let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [15, 16], [5, 17], [6, 18], [7, 8], [8, 19], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [5, 6], [6, 7], [8, 9], [9, 10, 21], [9, 10], [0, 10]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 21 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hp : ∀ i, p (i + 1) ∈ N.getD (p i) [] := fun i => (hstep i).1
  have hq : ∀ i, q (i + 1) ∈ N.getD (q i) [] := fun i => (hstep i).2
  have all_nil : ∀ {P : ℕ → Prop} (y : ℕ), y ∈ ([] : List ℕ) → P y := fun _ h => nomatch h
  have all_cons : ∀ {P : ℕ → Prop} {a : ℕ} {l : List ℕ}, P a → (∀ y, y ∈ l → P y) → ∀ y, y ∈ a :: l → P y := by
    intro P a l ha hl y hy
    cases hy with
    | head => exact ha
    | tail _ h => exact hl _ h
  have sink_elim : ∀ {w : ℕ → ℕ}, (∀ i, w (i + 1) ∈ N.getD (w i) []) → ∀ {x : ℕ}, (∀ y, y ∈ N.getD x [] → ∀ i, w i ≠ y) → ∀ i, w i ≠ x := by
    intro w hs x hall i hi
    have h := hs i
    rw [hi] at h
    exact hall (w (i + 1)) h (i + 1) rfl
  have step_elim : ∀ {w : ℕ → ℕ}, (∀ i, w (i + 1) ∈ N.getD (w i) []) → ∀ {x : ℕ} {G : Prop}, (∃ i, w i = x) → (∀ y, y ∈ N.getD x [] → (∃ i, w i = y) → G) → G := by
    intro w hs x G hx hbr
    rcases hx with ⟨i, hi⟩
    have h := hs i
    rw [hi] at h
    exact hbr (w (i + 1)) h ⟨i + 1, rfl⟩
  have dead_elim : ∀ {w : ℕ → ℕ} {x : ℕ} {G : Prop}, (∀ i, w i ≠ x) → (∃ i, w i = x) → G := by
    intro w x G hd hx
    rcases hx with ⟨i, hi⟩
    exact False.elim (hd i hi)
  have disj_p : ∀ {x : ℕ}, (∀ i j, p i ≠ q j) → (∃ i, p i = x) → ∀ j, q j ≠ x := by
    intro x h hx j hj
    rcases hx with ⟨i, hi⟩
    exact h i j (hi.trans hj.symm)
  have disj_q : ∀ {x : ℕ}, (∀ i j, p i ≠ q j) → (∃ j, q j = x) → ∀ i, p i ≠ x := by
    intro x h hx i hi
    rcases hx with ⟨j, hj⟩
    exact h i j (hi.trans hj.symm)
  have not_in : ∀ {w : ℕ → ℕ} {x : ℕ}, ((∃ i, w i = x) → False) → ∀ i, w i ≠ x := fun h i hi => h ⟨i, hi⟩
  have p15 : ∃ i, p i = 15 := ⟨0, hp0⟩
  have q21 : ∃ j, q j = 21 := ⟨0, hq0⟩
  have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
  have dp21 : ∀ i, p i ≠ 21 := disj_q hdisj q21
  have dq9 : ∀ j, q j ≠ 9 := not_in fun q9 => by
    have dp9 : ∀ i, p i ≠ 9 := disj_q hdisj q9
    have dq10 : ∀ j, q j ≠ 10 := not_in fun q10 => by
      have dp10 : ∀ i, p i ≠ 10 := disj_q hdisj q10
      have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp9 (all_cons dp10 (all_cons dp21 all_nil)))
      have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp20 (all_cons dp21 all_nil))
      have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
      have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
      have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp8 all_nil))
      have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp6 (all_cons dp7 all_nil))
      have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp6 (all_cons dp18 all_nil))
      have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp5 (all_cons dp6 all_nil))
      have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp17 all_nil))
      have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp4 (all_cons dp5 all_nil))
      have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp4 (all_cons dp5 (all_cons dp16 all_nil)))
      exact dead_elim dp15 p15
    have q22 : ∃ j, q j = 22 := step_elim hq q9 (all_cons (dead_elim dq10) (all_cons id all_nil))
    have dp22 : ∀ i, p i ≠ 22 := disj_q hdisj q22
    have q0 : ∃ j, q j = 0 := step_elim hq q22 (all_cons id (all_cons (dead_elim dq10) all_nil))
    have dp0 : ∀ i, p i ≠ 0 := disj_q hdisj q0
    have dq11 : ∀ j, q j ≠ 11 := not_in fun q11 => by
      have dp11 : ∀ i, p i ≠ 11 := disj_q hdisj q11
      have dq1 : ∀ j, q j ≠ 1 := not_in fun q1 => by
        have dp1 : ∀ i, p i ≠ 1 := disj_q hdisj q1
        have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
        have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp9 (all_cons dp10 (all_cons dp21 all_nil)))
        have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp20 (all_cons dp21 all_nil))
        have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
        have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
        have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp8 all_nil))
        have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp6 (all_cons dp7 all_nil))
        have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp6 (all_cons dp18 all_nil))
        have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp5 (all_cons dp6 all_nil))
        have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp17 all_nil))
        have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp4 (all_cons dp5 all_nil))
        have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp4 (all_cons dp5 (all_cons dp16 all_nil)))
        exact dead_elim dp15 p15
      have dq12 : ∀ j, q j ≠ 12 := not_in fun q12 => by
        have dp12 : ∀ i, p i ≠ 12 := disj_q hdisj q12
        have q2 : ∃ j, q j = 2 := step_elim hq q12 (all_cons (dead_elim dq1) (all_cons id all_nil))
        have dp2 : ∀ i, p i ≠ 2 := disj_q hdisj q2
        have dp16 : ∀ i, p i ≠ 16 := not_in fun p16 => by
          have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
          have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq15 (all_cons dq16 all_nil))
          have q14 : ∃ j, q j = 14 := step_elim hq q2 (all_cons (dead_elim dq3) (all_cons id all_nil))
          have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
          have q4 : ∃ j, q j = 4 := step_elim hq q14 (all_cons (dead_elim dq3) (all_cons id all_nil))
          have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
          have p5 : ∃ i, p i = 5 := step_elim hp p16 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
          have q17 : ∃ j, q j = 17 := step_elim hq q4 (all_cons (dead_elim dq5) (all_cons id all_nil))
          have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
          have q6 : ∃ j, q j = 6 := step_elim hq q17 (all_cons (dead_elim dq5) (all_cons id all_nil))
          have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
          have p18 : ∃ i, p i = 18 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
          have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
          have p7 : ∃ i, p i = 7 := step_elim hp p18 (all_cons (dead_elim dp6) (all_cons id all_nil))
          have dq7 : ∀ j, q j ≠ 7 := disj_p hdisj p7
          have q8 : ∃ j, q j = 8 := step_elim hq q6 (all_cons (dead_elim dq7) (all_cons id all_nil))
          have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
          have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
          have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
          exact dead_elim dp7 p7
        have dq3 : ∀ j, q j ≠ 3 := not_in fun q3 => by
          have dp3 : ∀ i, p i ≠ 3 := disj_q hdisj q3
          have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp2 (all_cons dp3 all_nil))
          have dp1 : ∀ i, p i ≠ 1 := sink_elim hp (all_cons dp2 (all_cons dp13 all_nil))
          have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
          have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp9 (all_cons dp10 (all_cons dp21 all_nil)))
          have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp20 (all_cons dp21 all_nil))
          have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
          have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
          have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp8 all_nil))
          have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp6 (all_cons dp7 all_nil))
          have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp6 (all_cons dp18 all_nil))
          have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp5 (all_cons dp6 all_nil))
          have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp17 all_nil))
          have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp3 (all_cons dp4 all_nil))
          have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp4 (all_cons dp5 (all_cons dp16 all_nil)))
          exact dead_elim dp15 p15
        have q14 : ∃ j, q j = 14 := step_elim hq q2 (all_cons (dead_elim dq3) (all_cons id all_nil))
        have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
        have q4 : ∃ j, q j = 4 := step_elim hq q14 (all_cons (dead_elim dq3) (all_cons id all_nil))
        have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
        have p5 : ∃ i, p i = 5 := step_elim hp p15 (all_cons (dead_elim dp4) (all_cons id (all_cons (dead_elim dp16) all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
        have q17 : ∃ j, q j = 17 := step_elim hq q4 (all_cons (dead_elim dq5) (all_cons id all_nil))
        have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
        have q6 : ∃ j, q j = 6 := step_elim hq q17 (all_cons (dead_elim dq5) (all_cons id all_nil))
        have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
        have p18 : ∃ i, p i = 18 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p7 : ∃ i, p i = 7 := step_elim hp p18 (all_cons (dead_elim dp6) (all_cons id all_nil))
        have dq7 : ∀ j, q j ≠ 7 := disj_p hdisj p7
        have q8 : ∃ j, q j = 8 := step_elim hq q6 (all_cons (dead_elim dq7) (all_cons id all_nil))
        have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
        have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
        have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
        exact dead_elim dp7 p7
      have q2 : ∃ j, q j = 2 := step_elim hq q11 (all_cons (dead_elim dq1) (all_cons id (all_cons (dead_elim dq12) all_nil)))
      have dp2 : ∀ i, p i ≠ 2 := disj_q hdisj q2
      have dp16 : ∀ i, p i ≠ 16 := not_in fun p16 => by
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq15 (all_cons dq16 all_nil))
        have q14 : ∃ j, q j = 14 := step_elim hq q2 (all_cons (dead_elim dq3) (all_cons id all_nil))
        have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
        have q4 : ∃ j, q j = 4 := step_elim hq q14 (all_cons (dead_elim dq3) (all_cons id all_nil))
        have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
        have p5 : ∃ i, p i = 5 := step_elim hp p16 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
        have q17 : ∃ j, q j = 17 := step_elim hq q4 (all_cons (dead_elim dq5) (all_cons id all_nil))
        have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
        have q6 : ∃ j, q j = 6 := step_elim hq q17 (all_cons (dead_elim dq5) (all_cons id all_nil))
        have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
        have p18 : ∃ i, p i = 18 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p7 : ∃ i, p i = 7 := step_elim hp p18 (all_cons (dead_elim dp6) (all_cons id all_nil))
        have dq7 : ∀ j, q j ≠ 7 := disj_p hdisj p7
        have q8 : ∃ j, q j = 8 := step_elim hq q6 (all_cons (dead_elim dq7) (all_cons id all_nil))
        have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
        have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
        have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
        exact dead_elim dp7 p7
      have dq3 : ∀ j, q j ≠ 3 := not_in fun q3 => by
        have dp3 : ∀ i, p i ≠ 3 := disj_q hdisj q3
        have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp2 (all_cons dp3 all_nil))
        have dp1 : ∀ i, p i ≠ 1 := sink_elim hp (all_cons dp2 (all_cons dp13 all_nil))
        have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
        have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp1 (all_cons dp2 all_nil))
        have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp9 (all_cons dp10 (all_cons dp21 all_nil)))
        have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp20 (all_cons dp21 all_nil))
        have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
        have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
        have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp8 all_nil))
        have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp6 (all_cons dp7 all_nil))
        have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp6 (all_cons dp18 all_nil))
        have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp5 (all_cons dp6 all_nil))
        have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp17 all_nil))
        have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp3 (all_cons dp4 all_nil))
        have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp4 (all_cons dp5 (all_cons dp16 all_nil)))
        exact dead_elim dp15 p15
      have q14 : ∃ j, q j = 14 := step_elim hq q2 (all_cons (dead_elim dq3) (all_cons id all_nil))
      have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
      have q4 : ∃ j, q j = 4 := step_elim hq q14 (all_cons (dead_elim dq3) (all_cons id all_nil))
      have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
      have p5 : ∃ i, p i = 5 := step_elim hp p15 (all_cons (dead_elim dp4) (all_cons id (all_cons (dead_elim dp16) all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
      have q17 : ∃ j, q j = 17 := step_elim hq q4 (all_cons (dead_elim dq5) (all_cons id all_nil))
      have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
      have q6 : ∃ j, q j = 6 := step_elim hq q17 (all_cons (dead_elim dq5) (all_cons id all_nil))
      have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
      have p18 : ∃ i, p i = 18 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
      have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
      have p7 : ∃ i, p i = 7 := step_elim hp p18 (all_cons (dead_elim dp6) (all_cons id all_nil))
      have dq7 : ∀ j, q j ≠ 7 := disj_p hdisj p7
      have q8 : ∃ j, q j = 8 := step_elim hq q6 (all_cons (dead_elim dq7) (all_cons id all_nil))
      have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
      have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
      have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
      exact dead_elim dp7 p7
    have q12 : ∃ j, q j = 12 := step_elim hq q0 (all_cons (dead_elim dq11) (all_cons id all_nil))
    have dp12 : ∀ i, p i ≠ 12 := disj_q hdisj q12
    have dq1 : ∀ j, q j ≠ 1 := not_in fun q1 => by
      have dp1 : ∀ i, p i ≠ 1 := disj_q hdisj q1
      have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
      have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp9 (all_cons dp10 (all_cons dp21 all_nil)))
      have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp20 (all_cons dp21 all_nil))
      have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
      have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
      have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp8 all_nil))
      have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp6 (all_cons dp7 all_nil))
      have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp6 (all_cons dp18 all_nil))
      have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp5 (all_cons dp6 all_nil))
      have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp17 all_nil))
      have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp4 (all_cons dp5 all_nil))
      have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp4 (all_cons dp5 (all_cons dp16 all_nil)))
      exact dead_elim dp15 p15
    have q2 : ∃ j, q j = 2 := step_elim hq q12 (all_cons (dead_elim dq1) (all_cons id all_nil))
    have dp2 : ∀ i, p i ≠ 2 := disj_q hdisj q2
    have dp16 : ∀ i, p i ≠ 16 := not_in fun p16 => by
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq15 (all_cons dq16 all_nil))
      have q14 : ∃ j, q j = 14 := step_elim hq q2 (all_cons (dead_elim dq3) (all_cons id all_nil))
      have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
      have q4 : ∃ j, q j = 4 := step_elim hq q14 (all_cons (dead_elim dq3) (all_cons id all_nil))
      have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
      have p5 : ∃ i, p i = 5 := step_elim hp p16 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
      have q17 : ∃ j, q j = 17 := step_elim hq q4 (all_cons (dead_elim dq5) (all_cons id all_nil))
      have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
      have q6 : ∃ j, q j = 6 := step_elim hq q17 (all_cons (dead_elim dq5) (all_cons id all_nil))
      have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
      have p18 : ∃ i, p i = 18 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
      have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
      have p7 : ∃ i, p i = 7 := step_elim hp p18 (all_cons (dead_elim dp6) (all_cons id all_nil))
      have dq7 : ∀ j, q j ≠ 7 := disj_p hdisj p7
      have q8 : ∃ j, q j = 8 := step_elim hq q6 (all_cons (dead_elim dq7) (all_cons id all_nil))
      have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
      have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
      have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
      exact dead_elim dp7 p7
    have dq3 : ∀ j, q j ≠ 3 := not_in fun q3 => by
      have dp3 : ∀ i, p i ≠ 3 := disj_q hdisj q3
      have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp2 (all_cons dp3 all_nil))
      have dp1 : ∀ i, p i ≠ 1 := sink_elim hp (all_cons dp2 (all_cons dp13 all_nil))
      have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
      have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp1 (all_cons dp2 (all_cons dp12 all_nil)))
      have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp9 (all_cons dp10 (all_cons dp21 all_nil)))
      have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp20 (all_cons dp21 all_nil))
      have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
      have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
      have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp8 all_nil))
      have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp6 (all_cons dp7 all_nil))
      have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp6 (all_cons dp18 all_nil))
      have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp5 (all_cons dp6 all_nil))
      have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp17 all_nil))
      have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp3 (all_cons dp4 all_nil))
      have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp4 (all_cons dp5 (all_cons dp16 all_nil)))
      exact dead_elim dp15 p15
    have q14 : ∃ j, q j = 14 := step_elim hq q2 (all_cons (dead_elim dq3) (all_cons id all_nil))
    have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
    have q4 : ∃ j, q j = 4 := step_elim hq q14 (all_cons (dead_elim dq3) (all_cons id all_nil))
    have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
    have p5 : ∃ i, p i = 5 := step_elim hp p15 (all_cons (dead_elim dp4) (all_cons id (all_cons (dead_elim dp16) all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
    have q17 : ∃ j, q j = 17 := step_elim hq q4 (all_cons (dead_elim dq5) (all_cons id all_nil))
    have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
    have q6 : ∃ j, q j = 6 := step_elim hq q17 (all_cons (dead_elim dq5) (all_cons id all_nil))
    have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
    have p18 : ∃ i, p i = 18 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
    have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
    have p7 : ∃ i, p i = 7 := step_elim hp p18 (all_cons (dead_elim dp6) (all_cons id all_nil))
    have dq7 : ∀ j, q j ≠ 7 := disj_p hdisj p7
    have q8 : ∃ j, q j = 8 := step_elim hq q6 (all_cons (dead_elim dq7) (all_cons id all_nil))
    have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
    have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
    have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
    exact dead_elim dp7 p7
  have q10 : ∃ j, q j = 10 := step_elim hq q21 (all_cons (dead_elim dq9) (all_cons id all_nil))
  have dp10 : ∀ i, p i ≠ 10 := disj_q hdisj q10
  have dq0 : ∀ j, q j ≠ 0 := not_in fun q0 => by
    have dp0 : ∀ i, p i ≠ 0 := disj_q hdisj q0
    have dp22 : ∀ i, p i ≠ 22 := sink_elim hp (all_cons dp0 (all_cons dp10 all_nil))
    have dp9 : ∀ i, p i ≠ 9 := sink_elim hp (all_cons dp10 (all_cons dp22 all_nil))
    have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp9 (all_cons dp10 (all_cons dp21 all_nil)))
    have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp20 (all_cons dp21 all_nil))
    have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
    have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
    have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp8 all_nil))
    have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp6 (all_cons dp7 all_nil))
    have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp6 (all_cons dp18 all_nil))
    have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp5 (all_cons dp6 all_nil))
    have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp17 all_nil))
    have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp4 (all_cons dp5 all_nil))
    have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp4 (all_cons dp5 (all_cons dp16 all_nil)))
    exact dead_elim dp15 p15
  have q1 : ∃ j, q j = 1 := step_elim hq q10 (all_cons (dead_elim dq0) (all_cons id all_nil))
  have dp1 : ∀ i, p i ≠ 1 := disj_q hdisj q1
  have dq2 : ∀ j, q j ≠ 2 := not_in fun q2 => by
    have dp2 : ∀ i, p i ≠ 2 := disj_q hdisj q2
    have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp1 (all_cons dp2 all_nil))
    have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp1 (all_cons dp2 (all_cons dp12 all_nil)))
    have dp0 : ∀ i, p i ≠ 0 := sink_elim hp (all_cons dp11 (all_cons dp12 all_nil))
    have dp22 : ∀ i, p i ≠ 22 := sink_elim hp (all_cons dp0 (all_cons dp10 all_nil))
    have dp9 : ∀ i, p i ≠ 9 := sink_elim hp (all_cons dp10 (all_cons dp22 all_nil))
    have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp9 (all_cons dp10 (all_cons dp21 all_nil)))
    have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp20 (all_cons dp21 all_nil))
    have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
    have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
    have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp8 all_nil))
    have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp6 (all_cons dp7 all_nil))
    have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp6 (all_cons dp18 all_nil))
    have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp5 (all_cons dp6 all_nil))
    have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp17 all_nil))
    have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp4 (all_cons dp5 all_nil))
    have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp4 (all_cons dp5 (all_cons dp16 all_nil)))
    exact dead_elim dp15 p15
  have q13 : ∃ j, q j = 13 := step_elim hq q1 (all_cons (dead_elim dq2) (all_cons id all_nil))
  have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
  have q3 : ∃ j, q j = 3 := step_elim hq q13 (all_cons (dead_elim dq2) (all_cons id all_nil))
  have dp3 : ∀ i, p i ≠ 3 := disj_q hdisj q3
  have q16 : ∃ j, q j = 16 := step_elim hq q3 (all_cons (dead_elim dq15) (all_cons id all_nil))
  have dp16 : ∀ i, p i ≠ 16 := disj_q hdisj q16
  have dp4 : ∀ i, p i ≠ 4 := not_in fun p4 => by
    have dq4 : ∀ j, q j ≠ 4 := disj_p hdisj p4
    have q5 : ∃ j, q j = 5 := step_elim hq q16 (all_cons (dead_elim dq4) (all_cons id all_nil))
    have dp5 : ∀ i, p i ≠ 5 := disj_q hdisj q5
    have p17 : ∃ i, p i = 17 := step_elim hp p4 (all_cons (dead_elim dp5) (all_cons id all_nil))
    have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
    have p6 : ∃ i, p i = 6 := step_elim hp p17 (all_cons (dead_elim dp5) (all_cons id all_nil))
    have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
    have q18 : ∃ j, q j = 18 := step_elim hq q5 (all_cons (dead_elim dq6) (all_cons id all_nil))
    have dp18 : ∀ i, p i ≠ 18 := disj_q hdisj q18
    have q7 : ∃ j, q j = 7 := step_elim hq q18 (all_cons (dead_elim dq6) (all_cons id all_nil))
    have dp7 : ∀ i, p i ≠ 7 := disj_q hdisj q7
    have p8 : ∃ i, p i = 8 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons id all_nil))
    have dq8 : ∀ j, q j ≠ 8 := disj_p hdisj p8
    have q19 : ∃ j, q j = 19 := step_elim hq q7 (all_cons (dead_elim dq8) (all_cons id all_nil))
    have dp19 : ∀ i, p i ≠ 19 := disj_q hdisj q19
    have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq8 (all_cons dq9 all_nil))
    exact dead_elim dq19 q19
  have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp3 (all_cons dp4 all_nil))
  have dp2 : ∀ i, p i ≠ 2 := sink_elim hp (all_cons dp3 (all_cons dp14 all_nil))
  have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp1 (all_cons dp2 all_nil))
  have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp1 (all_cons dp2 (all_cons dp12 all_nil)))
  have dp0 : ∀ i, p i ≠ 0 := sink_elim hp (all_cons dp11 (all_cons dp12 all_nil))
  have dp22 : ∀ i, p i ≠ 22 := sink_elim hp (all_cons dp0 (all_cons dp10 all_nil))
  have dp9 : ∀ i, p i ≠ 9 := sink_elim hp (all_cons dp10 (all_cons dp22 all_nil))
  have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp9 (all_cons dp10 (all_cons dp21 all_nil)))
  have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp20 (all_cons dp21 all_nil))
  have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp8 (all_cons dp9 all_nil))
  have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp19 all_nil))
  have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp8 all_nil))
  have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp6 (all_cons dp7 all_nil))
  have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp6 (all_cons dp18 all_nil))
  have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp4 (all_cons dp5 (all_cons dp16 all_nil)))
  exact dead_elim dp15 p15
