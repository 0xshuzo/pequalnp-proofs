import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28215 :
  let N : List (List ℕ) := [[1, 7, 12], [3, 7, 8], [1, 3, 4, 5, 6], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [2, 13], [2, 14], [2, 15], [2, 16], [0, 2, 6, 11, 13]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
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
  have p0 : ∃ i, p i = 0 := ⟨0, hp0⟩
  have q2 : ∃ j, q j = 2 := ⟨0, hq0⟩
  have dq0 : ∀ j, q j ≠ 0 := disj_p hdisj p0
  have dp2 : ∀ i, p i ≠ 2 := disj_q hdisj q2
  have dp12 : ∀ i, p i ≠ 12 := not_in fun p12 => by
    have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
    have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
    have p14 : ∃ i, p i = 14 := step_elim hp p13 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
    have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
    have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq0 (all_cons dq11 all_nil))
    have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq14 (all_cons dq15 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq9 (all_cons dq13 (all_cons dq14 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq12 (all_cons dq13 all_nil)))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq3 (all_cons dq7 (all_cons dq8 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
    exact dead_elim dq2 q2
  have dq6 : ∀ j, q j ≠ 6 := not_in fun q6 => by
    have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
    have q11 : ∃ j, q j = 11 := step_elim hq q6 (all_cons (dead_elim dq0) (all_cons id all_nil))
    have dp11 : ∀ i, p i ≠ 11 := disj_q hdisj q11
    have q16 : ∃ j, q j = 16 := step_elim hq q11 (all_cons (dead_elim dq0) (all_cons id all_nil))
    have dp16 : ∀ i, p i ≠ 16 := disj_q hdisj q16
    have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp2 (all_cons dp16 all_nil))
    have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp11 (all_cons dp15 (all_cons dp16 all_nil)))
    have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp2 (all_cons dp15 all_nil))
    have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp6 (all_cons dp10 (all_cons dp11 all_nil)))
    have dp9 : ∀ i, p i ≠ 9 := sink_elim hp (all_cons dp10 (all_cons dp14 (all_cons dp15 all_nil)))
    have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp2 (all_cons dp14 all_nil))
    have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp9 (all_cons dp10 all_nil)))
    have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp9 (all_cons dp13 (all_cons dp14 all_nil)))
    have dp3 : ∀ i, p i ≠ 3 := sink_elim hp (all_cons dp4 (all_cons dp8 (all_cons dp9 all_nil)))
    have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp12 (all_cons dp13 all_nil)))
    have dp1 : ∀ i, p i ≠ 1 := sink_elim hp (all_cons dp3 (all_cons dp7 (all_cons dp8 all_nil)))
    have dp0 : ∀ i, p i ≠ 0 := sink_elim hp (all_cons dp1 (all_cons dp7 (all_cons dp12 all_nil)))
    exact dead_elim dp0 p0
  have dp1 : ∀ i, p i ≠ 1 := not_in fun p1 => by
    have dq1 : ∀ j, q j ≠ 1 := disj_p hdisj p1
    have dp3 : ∀ i, p i ≠ 3 := not_in fun p3 => by
      have dq3 : ∀ j, q j ≠ 3 := disj_p hdisj p3
      have dq4 : ∀ j, q j ≠ 4 := not_in fun q4 => by
        have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
        have dp8 : ∀ i, p i ≠ 8 := not_in fun p8 => by
          have dq8 : ∀ j, q j ≠ 8 := disj_p hdisj p8
          have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
            have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
            have p14 : ∃ i, p i = 14 := step_elim hp p13 (all_cons (dead_elim dp2) (all_cons id all_nil))
            have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
            have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp2) (all_cons id all_nil))
            have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
            have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
            have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
            have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
            have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
            have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
            have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq14 (all_cons dq15 all_nil)))
            have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
            exact dead_elim dq4 q4
          have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
            have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
            have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp2) (all_cons id all_nil))
            have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
            have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
            have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
            have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
            have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
            have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
            have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq14 (all_cons dq15 all_nil)))
            have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
            exact dead_elim dq4 q4
          have p9 : ∃ i, p i = 9 := step_elim hp p8 (all_cons id (all_cons (dead_elim dp13) (all_cons (dead_elim dp14) all_nil)))
          have dq9 : ∀ j, q j ≠ 9 := disj_p hdisj p9
          have dp10 : ∀ i, p i ≠ 10 := not_in fun p10 => by
            have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
            have q5 : ∃ j, q j = 5 := step_elim hq q4 (all_cons id (all_cons (dead_elim dq9) (all_cons (dead_elim dq10) all_nil)))
            have dp5 : ∀ i, p i ≠ 5 := disj_q hdisj q5
            have q11 : ∃ j, q j = 11 := step_elim hq q5 (all_cons (dead_elim dq6) (all_cons (dead_elim dq10) (all_cons id all_nil)))
            have dp11 : ∀ i, p i ≠ 11 := disj_q hdisj q11
            have q16 : ∃ j, q j = 16 := step_elim hq q11 (all_cons (dead_elim dq0) (all_cons id all_nil))
            have dp16 : ∀ i, p i ≠ 16 := disj_q hdisj q16
            have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp2 (all_cons dp16 all_nil))
            have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp11 (all_cons dp15 (all_cons dp16 all_nil)))
            exact dead_elim dp10 p10
          have p15 : ∃ i, p i = 15 := step_elim hp p9 (all_cons (dead_elim dp10) (all_cons (dead_elim dp14) (all_cons id all_nil)))
          have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
          have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
          have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
          have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
          have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
          have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
          exact dead_elim dq4 q4
        have p9 : ∃ i, p i = 9 := step_elim hp p3 (all_cons (dead_elim dp4) (all_cons (dead_elim dp8) (all_cons id all_nil)))
        have dq9 : ∀ j, q j ≠ 9 := disj_p hdisj p9
        have dp10 : ∀ i, p i ≠ 10 := not_in fun p10 => by
          have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
          have q5 : ∃ j, q j = 5 := step_elim hq q4 (all_cons id (all_cons (dead_elim dq9) (all_cons (dead_elim dq10) all_nil)))
          have dp5 : ∀ i, p i ≠ 5 := disj_q hdisj q5
          have q11 : ∃ j, q j = 11 := step_elim hq q5 (all_cons (dead_elim dq6) (all_cons (dead_elim dq10) (all_cons id all_nil)))
          have dp11 : ∀ i, p i ≠ 11 := disj_q hdisj q11
          have q16 : ∃ j, q j = 16 := step_elim hq q11 (all_cons (dead_elim dq0) (all_cons id all_nil))
          have dp16 : ∀ i, p i ≠ 16 := disj_q hdisj q16
          have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp2 (all_cons dp16 all_nil))
          have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp11 (all_cons dp15 (all_cons dp16 all_nil)))
          exact dead_elim dp10 p10
        have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
          have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
          have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp2) (all_cons id all_nil))
          have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
          have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
          have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
          have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
          have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
          have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
          exact dead_elim dq4 q4
        have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp2 (all_cons dp14 all_nil))
        have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp12 (all_cons dp13 all_nil)))
        have p15 : ∃ i, p i = 15 := step_elim hp p9 (all_cons (dead_elim dp10) (all_cons (dead_elim dp14) (all_cons id all_nil)))
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
        have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
        exact dead_elim dq4 q4
      have q5 : ∃ j, q j = 5 := step_elim hq q2 (all_cons (dead_elim dq1) (all_cons (dead_elim dq3) (all_cons (dead_elim dq4) (all_cons id (all_cons (dead_elim dq6) all_nil)))))
      have dp5 : ∀ i, p i ≠ 5 := disj_q hdisj q5
      have dq11 : ∀ j, q j ≠ 11 := not_in fun q11 => by
        have dp11 : ∀ i, p i ≠ 11 := disj_q hdisj q11
        have q16 : ∃ j, q j = 16 := step_elim hq q11 (all_cons (dead_elim dq0) (all_cons id all_nil))
        have dp16 : ∀ i, p i ≠ 16 := disj_q hdisj q16
        have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp2 (all_cons dp16 all_nil))
        have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp11 (all_cons dp15 (all_cons dp16 all_nil)))
        have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp2 (all_cons dp15 all_nil))
        have dp9 : ∀ i, p i ≠ 9 := sink_elim hp (all_cons dp10 (all_cons dp14 (all_cons dp15 all_nil)))
        have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp2 (all_cons dp14 all_nil))
        have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp9 (all_cons dp10 all_nil)))
        have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp9 (all_cons dp13 (all_cons dp14 all_nil)))
        have dp3 : ∀ i, p i ≠ 3 := sink_elim hp (all_cons dp4 (all_cons dp8 (all_cons dp9 all_nil)))
        exact dead_elim dp3 p3
      have q10 : ∃ j, q j = 10 := step_elim hq q5 (all_cons (dead_elim dq6) (all_cons id (all_cons (dead_elim dq11) all_nil)))
      have dp10 : ∀ i, p i ≠ 10 := disj_q hdisj q10
      have dq15 : ∀ j, q j ≠ 15 := not_in fun q15 => by
        have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
        have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp2 (all_cons dp15 all_nil))
        have dp9 : ∀ i, p i ≠ 9 := sink_elim hp (all_cons dp10 (all_cons dp14 (all_cons dp15 all_nil)))
        have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp2 (all_cons dp14 all_nil))
        have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp9 (all_cons dp10 all_nil)))
        have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp9 (all_cons dp13 (all_cons dp14 all_nil)))
        have dp3 : ∀ i, p i ≠ 3 := sink_elim hp (all_cons dp4 (all_cons dp8 (all_cons dp9 all_nil)))
        exact dead_elim dp3 p3
      have q16 : ∃ j, q j = 16 := step_elim hq q10 (all_cons (dead_elim dq11) (all_cons (dead_elim dq15) (all_cons id all_nil)))
      have dp16 : ∀ i, p i ≠ 16 := disj_q hdisj q16
      have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp2 (all_cons dp16 all_nil))
      have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp2 (all_cons dp15 all_nil))
      have dp9 : ∀ i, p i ≠ 9 := sink_elim hp (all_cons dp10 (all_cons dp14 (all_cons dp15 all_nil)))
      have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp2 (all_cons dp14 all_nil))
      have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp9 (all_cons dp10 all_nil)))
      have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp9 (all_cons dp13 (all_cons dp14 all_nil)))
      have dp3 : ∀ i, p i ≠ 3 := sink_elim hp (all_cons dp4 (all_cons dp8 (all_cons dp9 all_nil)))
      exact dead_elim dp3 p3
    have dp7 : ∀ i, p i ≠ 7 := not_in fun p7 => by
      have dq7 : ∀ j, q j ≠ 7 := disj_p hdisj p7
      have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
        have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
        have p14 : ∃ i, p i = 14 := step_elim hp p13 (all_cons (dead_elim dp2) (all_cons id all_nil))
        have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
        have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp2) (all_cons id all_nil))
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
        have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
        have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq14 (all_cons dq15 all_nil)))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
        have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq9 (all_cons dq13 (all_cons dq14 all_nil)))
        have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
        have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
        exact dead_elim dq2 q2
      have p8 : ∃ i, p i = 8 := step_elim hp p7 (all_cons id (all_cons (dead_elim dp12) (all_cons (dead_elim dp13) all_nil)))
      have dq8 : ∀ j, q j ≠ 8 := disj_p hdisj p8
      have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
        have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
        have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp2) (all_cons id all_nil))
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
        have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
        have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq14 (all_cons dq15 all_nil)))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
        have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
        have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
        exact dead_elim dq2 q2
      have p9 : ∃ i, p i = 9 := step_elim hp p8 (all_cons id (all_cons (dead_elim dp13) (all_cons (dead_elim dp14) all_nil)))
      have dq9 : ∀ j, q j ≠ 9 := disj_p hdisj p9
      have dp15 : ∀ i, p i ≠ 15 := not_in fun p15 => by
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
        have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
        have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
        have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
        exact dead_elim dq2 q2
      have p10 : ∃ i, p i = 10 := step_elim hp p9 (all_cons id (all_cons (dead_elim dp14) (all_cons (dead_elim dp15) all_nil)))
      have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
      have dp11 : ∀ i, p i ≠ 11 := not_in fun p11 => by
        have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
        have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
        have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
        exact dead_elim dq2 q2
      have p16 : ∃ i, p i = 16 := step_elim hp p10 (all_cons (dead_elim dp11) (all_cons (dead_elim dp15) (all_cons id all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
      exact dead_elim dq2 q2
    have p8 : ∃ i, p i = 8 := step_elim hp p1 (all_cons (dead_elim dp3) (all_cons (dead_elim dp7) (all_cons id all_nil)))
    have dq8 : ∀ j, q j ≠ 8 := disj_p hdisj p8
    have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
      have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
      have p14 : ∃ i, p i = 14 := step_elim hp p13 (all_cons (dead_elim dp2) (all_cons id all_nil))
      have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
      have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp2) (all_cons id all_nil))
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
      have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
      have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq14 (all_cons dq15 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
      exact dead_elim dq2 q2
    have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
      have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
      have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp2) (all_cons id all_nil))
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
      have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
      have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq14 (all_cons dq15 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
      exact dead_elim dq2 q2
    have p9 : ∃ i, p i = 9 := step_elim hp p8 (all_cons id (all_cons (dead_elim dp13) (all_cons (dead_elim dp14) all_nil)))
    have dq9 : ∀ j, q j ≠ 9 := disj_p hdisj p9
    have dp15 : ∀ i, p i ≠ 15 := not_in fun p15 => by
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
      have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
      exact dead_elim dq2 q2
    have p10 : ∃ i, p i = 10 := step_elim hp p9 (all_cons id (all_cons (dead_elim dp14) (all_cons (dead_elim dp15) all_nil)))
    have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
    have dp11 : ∀ i, p i ≠ 11 := not_in fun p11 => by
      have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
      exact dead_elim dq2 q2
    have p16 : ∃ i, p i = 16 := step_elim hp p10 (all_cons (dead_elim dp11) (all_cons (dead_elim dp15) (all_cons id all_nil)))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
    exact dead_elim dq2 q2
  have p7 : ∃ i, p i = 7 := step_elim hp p0 (all_cons (dead_elim dp1) (all_cons id (all_cons (dead_elim dp12) all_nil)))
  have dq7 : ∀ j, q j ≠ 7 := disj_p hdisj p7
  have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
    have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
    have p14 : ∃ i, p i = 14 := step_elim hp p13 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
    have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
    have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
    have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq14 (all_cons dq15 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq9 (all_cons dq13 (all_cons dq14 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq3 (all_cons dq7 (all_cons dq8 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
    exact dead_elim dq2 q2
  have p8 : ∃ i, p i = 8 := step_elim hp p7 (all_cons id (all_cons (dead_elim dp12) (all_cons (dead_elim dp13) all_nil)))
  have dq8 : ∀ j, q j ≠ 8 := disj_p hdisj p8
  have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
    have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
    have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
    have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
    have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq14 (all_cons dq15 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq3 (all_cons dq7 (all_cons dq8 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
    exact dead_elim dq2 q2
  have p9 : ∃ i, p i = 9 := step_elim hp p8 (all_cons id (all_cons (dead_elim dp13) (all_cons (dead_elim dp14) all_nil)))
  have dq9 : ∀ j, q j ≠ 9 := disj_p hdisj p9
  have dp15 : ∀ i, p i ≠ 15 := not_in fun p15 => by
    have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
    have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
    have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq15 (all_cons dq16 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq3 (all_cons dq7 (all_cons dq8 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
    exact dead_elim dq2 q2
  have p10 : ∃ i, p i = 10 := step_elim hp p9 (all_cons id (all_cons (dead_elim dp14) (all_cons (dead_elim dp15) all_nil)))
  have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
  have dp11 : ∀ i, p i ≠ 11 := not_in fun p11 => by
    have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq3 (all_cons dq7 (all_cons dq8 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
    exact dead_elim dq2 q2
  have p16 : ∃ i, p i = 16 := step_elim hp p10 (all_cons (dead_elim dp11) (all_cons (dead_elim dp15) (all_cons id all_nil)))
  have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
  have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq0 (all_cons dq16 all_nil))
  have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq10 (all_cons dq11 all_nil)))
  have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq9 (all_cons dq10 all_nil)))
  have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq8 (all_cons dq9 all_nil)))
  have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq3 (all_cons dq7 (all_cons dq8 all_nil)))
  have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq1 (all_cons dq3 (all_cons dq4 (all_cons dq5 (all_cons dq6 all_nil)))))
  exact dead_elim dq2 q2
