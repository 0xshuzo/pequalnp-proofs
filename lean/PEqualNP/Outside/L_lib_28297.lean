import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28297 :
  let N : List (List ℕ) := [[3, 4], [9, 10], [15, 16], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 2, 8], [1, 2], [2, 10, 11], [0, 11, 12], [2, 12, 13], [0, 13, 14], [0, 2, 14], [0, 2], [0, 16, 17], [1, 17, 18], [0, 18, 19], [0, 1, 19], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 17 ∧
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
  have p14 : ∃ i, p i = 14 := ⟨0, hp0⟩
  have q17 : ∃ j, q j = 17 := ⟨0, hq0⟩
  have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
  have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
  have dp0 : ∀ i, p i ≠ 0 := not_in fun p0 => by
    have dq0 : ∀ j, q j ≠ 0 := disj_p hdisj p0
    have dp3 : ∀ i, p i ≠ 3 := not_in fun p3 => by
      have dq3 : ∀ j, q j ≠ 3 := disj_p hdisj p3
      have dp1 : ∀ i, p i ≠ 1 := not_in fun p1 => by
        have dq1 : ∀ j, q j ≠ 1 := disj_p hdisj p1
        have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
        have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq19 all_nil)))
        have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq0 (all_cons dq18 (all_cons dq19 all_nil)))
        exact dead_elim dq17 q17
      have dp4 : ∀ i, p i ≠ 4 := not_in fun p4 => by
        have dq4 : ∀ j, q j ≠ 4 := disj_p hdisj p4
        have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
          have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
          have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq14 all_nil)))
          have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq0 (all_cons dq13 (all_cons dq14 all_nil)))
          have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq2 (all_cons dq12 (all_cons dq13 all_nil)))
          have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq11 (all_cons dq12 all_nil)))
          have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq2 (all_cons dq10 (all_cons dq11 all_nil)))
          have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
          have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
          have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
          have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq19 all_nil)))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
          have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq0 (all_cons dq18 (all_cons dq19 all_nil)))
          exact dead_elim dq17 q17
        have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp1 (all_cons dp2 all_nil))
        have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp1 (all_cons dp2 (all_cons dp8 all_nil)))
        have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp2 (all_cons dp7 (all_cons dp8 all_nil)))
        have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp1 (all_cons dp6 (all_cons dp7 all_nil)))
        have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp2 (all_cons dp5 (all_cons dp6 all_nil)))
        exact dead_elim dp4 p4
      have p5 : ∃ i, p i = 5 := step_elim hp p3 (all_cons (dead_elim dp1) (all_cons (dead_elim dp4) (all_cons id all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
      have dp6 : ∀ i, p i ≠ 6 := not_in fun p6 => by
        have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
        have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
          have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq2 (all_cons dq5 (all_cons dq6 all_nil)))
          have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq14 all_nil)))
          have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq0 (all_cons dq13 (all_cons dq14 all_nil)))
          have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq2 (all_cons dq12 (all_cons dq13 all_nil)))
          have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq11 (all_cons dq12 all_nil)))
          have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq2 (all_cons dq10 (all_cons dq11 all_nil)))
          have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
          have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
          have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
          have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq19 all_nil)))
          have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq0 (all_cons dq18 (all_cons dq19 all_nil)))
          exact dead_elim dq17 q17
        have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp1 (all_cons dp2 all_nil))
        have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp1 (all_cons dp2 (all_cons dp8 all_nil)))
        have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp2 (all_cons dp7 (all_cons dp8 all_nil)))
        exact dead_elim dp6 p6
      have p7 : ∃ i, p i = 7 := step_elim hp p5 (all_cons (dead_elim dp1) (all_cons (dead_elim dp6) (all_cons id all_nil)))
      have dq7 : ∀ j, q j ≠ 7 := disj_p hdisj p7
      have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
        have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq14 all_nil)))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq0 (all_cons dq13 (all_cons dq14 all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq2 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq11 (all_cons dq12 all_nil)))
        have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq2 (all_cons dq10 (all_cons dq11 all_nil)))
        have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
        have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
        have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
        have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq19 all_nil)))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq2 (all_cons dq5 (all_cons dq6 all_nil)))
        have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq0 (all_cons dq18 (all_cons dq19 all_nil)))
        exact dead_elim dq17 q17
      have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp1 (all_cons dp2 all_nil))
      have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp1 (all_cons dp2 (all_cons dp8 all_nil)))
      exact dead_elim dp7 p7
    have p4 : ∃ i, p i = 4 := step_elim hp p0 (all_cons (dead_elim dp3) (all_cons id all_nil))
    have dq4 : ∀ j, q j ≠ 4 := disj_p hdisj p4
    have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
      have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq14 all_nil)))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq0 (all_cons dq13 (all_cons dq14 all_nil)))
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq2 (all_cons dq12 (all_cons dq13 all_nil)))
      have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq11 (all_cons dq12 all_nil)))
      have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq2 (all_cons dq10 (all_cons dq11 all_nil)))
      have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
      have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
      have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
      have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq19 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
      have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq0 (all_cons dq18 (all_cons dq19 all_nil)))
      exact dead_elim dq17 q17
    have dq19 : ∀ j, q j ≠ 19 := not_in fun q19 => by
      have dp19 : ∀ i, p i ≠ 19 := disj_q hdisj q19
      have q1 : ∃ j, q j = 1 := step_elim hq q19 (all_cons (dead_elim dq0) (all_cons id all_nil))
      have dp1 : ∀ i, p i ≠ 1 := disj_q hdisj q1
      have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp1 (all_cons dp2 all_nil))
      have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp1 (all_cons dp2 (all_cons dp8 all_nil)))
      have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp2 (all_cons dp7 (all_cons dp8 all_nil)))
      have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp1 (all_cons dp6 (all_cons dp7 all_nil)))
      have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp2 (all_cons dp5 (all_cons dp6 all_nil)))
      exact dead_elim dp4 p4
    have q18 : ∃ j, q j = 18 := step_elim hq q17 (all_cons (dead_elim dq0) (all_cons id (all_cons (dead_elim dq19) all_nil)))
    have dp18 : ∀ i, p i ≠ 18 := disj_q hdisj q18
    have q1 : ∃ j, q j = 1 := step_elim hq q18 (all_cons (dead_elim dq0) (all_cons id (all_cons (dead_elim dq19) all_nil)))
    have dp1 : ∀ i, p i ≠ 1 := disj_q hdisj q1
    have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp1 (all_cons dp2 all_nil))
    have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp1 (all_cons dp17 (all_cons dp18 all_nil)))
    have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp1 (all_cons dp2 (all_cons dp8 all_nil)))
    have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp2 (all_cons dp7 (all_cons dp8 all_nil)))
    have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp1 (all_cons dp6 (all_cons dp7 all_nil)))
    have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp2 (all_cons dp5 (all_cons dp6 all_nil)))
    exact dead_elim dp4 p4
  have p2 : ∃ i, p i = 2 := step_elim hp p14 (all_cons (dead_elim dp0) (all_cons id all_nil))
  have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
  have dp15 : ∀ i, p i ≠ 15 := not_in fun p15 => by
    have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
    have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp0) (all_cons id (all_cons (dead_elim dp17) all_nil)))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have dp1 : ∀ i, p i ≠ 1 := not_in fun p1 => by
      have dq1 : ∀ j, q j ≠ 1 := disj_p hdisj p1
      have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq1 (all_cons dq6 (all_cons dq7 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq2 (all_cons dq5 (all_cons dq6 all_nil)))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq1 (all_cons dq4 (all_cons dq5 all_nil)))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq3 (all_cons dq4 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq14 all_nil)))
      have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq0 (all_cons dq13 (all_cons dq14 all_nil)))
      have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq19 all_nil)))
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq2 (all_cons dq12 (all_cons dq13 all_nil)))
      have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq0 (all_cons dq18 (all_cons dq19 all_nil)))
      exact dead_elim dq17 q17
    have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
    have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp0 (all_cons dp1 (all_cons dp19 all_nil)))
    have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp1 (all_cons dp17 (all_cons dp18 all_nil)))
    exact dead_elim dp16 p16
  have p16 : ∃ i, p i = 16 := step_elim hp p2 (all_cons (dead_elim dp15) (all_cons id all_nil))
  have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
  have dp1 : ∀ i, p i ≠ 1 := not_in fun p1 => by
    have dq1 : ∀ j, q j ≠ 1 := disj_p hdisj p1
    have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq1 (all_cons dq6 (all_cons dq7 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq2 (all_cons dq5 (all_cons dq6 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq1 (all_cons dq4 (all_cons dq5 all_nil)))
    have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq3 (all_cons dq4 all_nil))
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq14 all_nil)))
    have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
    have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq0 (all_cons dq13 (all_cons dq14 all_nil)))
    have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq19 all_nil)))
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq2 (all_cons dq12 (all_cons dq13 all_nil)))
    have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq0 (all_cons dq18 (all_cons dq19 all_nil)))
    exact dead_elim dq17 q17
  have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
  have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp0 (all_cons dp1 (all_cons dp19 all_nil)))
  have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp1 (all_cons dp17 (all_cons dp18 all_nil)))
  exact dead_elim dp16 p16
