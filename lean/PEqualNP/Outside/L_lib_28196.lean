import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28196 :
  let N : List (List ℕ) := [[2, 6, 10, 14], [2, 3, 4, 5], [3, 6], [4, 7], [5, 8], [0, 9], [7, 10, 11], [8, 11, 12], [9, 12], [0, 13], [11, 14], [12, 15], [13, 16], [0, 17], [1, 15], [1, 12, 16], [1, 17], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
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
  have q1 : ∃ j, q j = 1 := ⟨0, hq0⟩
  have dq0 : ∀ j, q j ≠ 0 := disj_p hdisj p0
  have dp1 : ∀ i, p i ≠ 1 := disj_q hdisj q1
  have dq5 : ∀ j, q j ≠ 5 := not_in fun q5 => by
    have dp5 : ∀ i, p i ≠ 5 := disj_q hdisj q5
    have q9 : ∃ j, q j = 9 := step_elim hq q5 (all_cons (dead_elim dq0) (all_cons id all_nil))
    have dp9 : ∀ i, p i ≠ 9 := disj_q hdisj q9
    have q13 : ∃ j, q j = 13 := step_elim hq q9 (all_cons (dead_elim dq0) (all_cons id all_nil))
    have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
    have q17 : ∃ j, q j = 17 := step_elim hq q13 (all_cons (dead_elim dq0) (all_cons id all_nil))
    have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
    have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp1 (all_cons dp17 all_nil))
    have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp13 (all_cons dp16 all_nil))
    have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp1 (all_cons dp12 (all_cons dp16 all_nil)))
    have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp9 (all_cons dp12 all_nil))
    have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp12 (all_cons dp15 all_nil))
    have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp1 (all_cons dp15 all_nil))
    have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp5 (all_cons dp8 all_nil))
    have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp11 (all_cons dp12 all_nil)))
    have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp11 (all_cons dp14 all_nil))
    have dp3 : ∀ i, p i ≠ 3 := sink_elim hp (all_cons dp4 (all_cons dp7 all_nil))
    have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp10 (all_cons dp11 all_nil)))
    have dp2 : ∀ i, p i ≠ 2 := sink_elim hp (all_cons dp3 (all_cons dp6 all_nil))
    have dp0 : ∀ i, p i ≠ 0 := sink_elim hp (all_cons dp2 (all_cons dp6 (all_cons dp10 (all_cons dp14 all_nil))))
    exact dead_elim dp0 p0
  have dq4 : ∀ j, q j ≠ 4 := not_in fun q4 => by
    have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
    have q8 : ∃ j, q j = 8 := step_elim hq q4 (all_cons (dead_elim dq5) (all_cons id all_nil))
    have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
    have dq9 : ∀ j, q j ≠ 9 := not_in fun q9 => by
      have dp9 : ∀ i, p i ≠ 9 := disj_q hdisj q9
      have q13 : ∃ j, q j = 13 := step_elim hq q9 (all_cons (dead_elim dq0) (all_cons id all_nil))
      have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
      have q17 : ∃ j, q j = 17 := step_elim hq q13 (all_cons (dead_elim dq0) (all_cons id all_nil))
      have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
      have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp1 (all_cons dp17 all_nil))
      have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp13 (all_cons dp16 all_nil))
      have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp1 (all_cons dp12 (all_cons dp16 all_nil)))
      have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp12 (all_cons dp15 all_nil))
      have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp1 (all_cons dp15 all_nil))
      have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp11 (all_cons dp12 all_nil)))
      have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp11 (all_cons dp14 all_nil))
      have dp3 : ∀ i, p i ≠ 3 := sink_elim hp (all_cons dp4 (all_cons dp7 all_nil))
      have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp10 (all_cons dp11 all_nil)))
      have dp2 : ∀ i, p i ≠ 2 := sink_elim hp (all_cons dp3 (all_cons dp6 all_nil))
      have dp0 : ∀ i, p i ≠ 0 := sink_elim hp (all_cons dp2 (all_cons dp6 (all_cons dp10 (all_cons dp14 all_nil))))
      exact dead_elim dp0 p0
    have q12 : ∃ j, q j = 12 := step_elim hq q8 (all_cons (dead_elim dq9) (all_cons id all_nil))
    have dp12 : ∀ i, p i ≠ 12 := disj_q hdisj q12
    have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
      have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
      have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
      have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
      have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
      exact dead_elim dq13 q13
    have dp10 : ∀ i, p i ≠ 10 := not_in fun p10 => by
      have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
      have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons id (all_cons (dead_elim dp14) all_nil))
      have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
      have p15 : ∃ i, p i = 15 := step_elim hp p11 (all_cons (dead_elim dp12) (all_cons id all_nil))
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
      have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
      have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
      exact dead_elim dq13 q13
    have dq13 : ∀ j, q j ≠ 13 := not_in fun q13 => by
      have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
      have q17 : ∃ j, q j = 17 := step_elim hq q13 (all_cons (dead_elim dq0) (all_cons id all_nil))
      have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
      have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp1 (all_cons dp17 all_nil))
      have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp1 (all_cons dp12 (all_cons dp16 all_nil)))
      have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp12 (all_cons dp15 all_nil))
      have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp11 (all_cons dp12 all_nil)))
      have dp3 : ∀ i, p i ≠ 3 := sink_elim hp (all_cons dp4 (all_cons dp7 all_nil))
      have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp10 (all_cons dp11 all_nil)))
      have dp2 : ∀ i, p i ≠ 2 := sink_elim hp (all_cons dp3 (all_cons dp6 all_nil))
      have dp0 : ∀ i, p i ≠ 0 := sink_elim hp (all_cons dp2 (all_cons dp6 (all_cons dp10 (all_cons dp14 all_nil))))
      exact dead_elim dp0 p0
    have q16 : ∃ j, q j = 16 := step_elim hq q12 (all_cons (dead_elim dq13) (all_cons id all_nil))
    have dp16 : ∀ i, p i ≠ 16 := disj_q hdisj q16
    have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp1 (all_cons dp12 (all_cons dp16 all_nil)))
    have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp12 (all_cons dp15 all_nil))
    have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp11 (all_cons dp12 all_nil)))
    have dp3 : ∀ i, p i ≠ 3 := sink_elim hp (all_cons dp4 (all_cons dp7 all_nil))
    have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp10 (all_cons dp11 all_nil)))
    have dp2 : ∀ i, p i ≠ 2 := sink_elim hp (all_cons dp3 (all_cons dp6 all_nil))
    have dp0 : ∀ i, p i ≠ 0 := sink_elim hp (all_cons dp2 (all_cons dp6 (all_cons dp10 (all_cons dp14 all_nil))))
    exact dead_elim dp0 p0
  have dq3 : ∀ j, q j ≠ 3 := not_in fun q3 => by
    have dp3 : ∀ i, p i ≠ 3 := disj_q hdisj q3
    have q7 : ∃ j, q j = 7 := step_elim hq q3 (all_cons (dead_elim dq4) (all_cons id all_nil))
    have dp7 : ∀ i, p i ≠ 7 := disj_q hdisj q7
    have dq8 : ∀ j, q j ≠ 8 := not_in fun q8 => by
      have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
      have dq9 : ∀ j, q j ≠ 9 := not_in fun q9 => by
        have dp9 : ∀ i, p i ≠ 9 := disj_q hdisj q9
        have q13 : ∃ j, q j = 13 := step_elim hq q9 (all_cons (dead_elim dq0) (all_cons id all_nil))
        have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
        have q17 : ∃ j, q j = 17 := step_elim hq q13 (all_cons (dead_elim dq0) (all_cons id all_nil))
        have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
        have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp1 (all_cons dp17 all_nil))
        have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp13 (all_cons dp16 all_nil))
        have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp1 (all_cons dp12 (all_cons dp16 all_nil)))
        have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp12 (all_cons dp15 all_nil))
        have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp1 (all_cons dp15 all_nil))
        have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp11 (all_cons dp14 all_nil))
        have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp10 (all_cons dp11 all_nil)))
        have dp2 : ∀ i, p i ≠ 2 := sink_elim hp (all_cons dp3 (all_cons dp6 all_nil))
        have dp0 : ∀ i, p i ≠ 0 := sink_elim hp (all_cons dp2 (all_cons dp6 (all_cons dp10 (all_cons dp14 all_nil))))
        exact dead_elim dp0 p0
      have q12 : ∃ j, q j = 12 := step_elim hq q8 (all_cons (dead_elim dq9) (all_cons id all_nil))
      have dp12 : ∀ i, p i ≠ 12 := disj_q hdisj q12
      have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
        have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
        have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
        have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
        exact dead_elim dq13 q13
      have dp10 : ∀ i, p i ≠ 10 := not_in fun p10 => by
        have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
        have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons id (all_cons (dead_elim dp14) all_nil))
        have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
        have p15 : ∃ i, p i = 15 := step_elim hp p11 (all_cons (dead_elim dp12) (all_cons id all_nil))
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
        have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
        exact dead_elim dq13 q13
      have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
        have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
        have p6 : ∃ i, p i = 6 := step_elim hp p2 (all_cons (dead_elim dp3) (all_cons id all_nil))
        have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
        have p11 : ∃ i, p i = 11 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons (dead_elim dp10) (all_cons id all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
        have p15 : ∃ i, p i = 15 := step_elim hp p11 (all_cons (dead_elim dp12) (all_cons id all_nil))
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
        have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
        exact dead_elim dq13 q13
      have p6 : ∃ i, p i = 6 := step_elim hp p0 (all_cons (dead_elim dp2) (all_cons id (all_cons (dead_elim dp10) (all_cons (dead_elim dp14) all_nil))))
      have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
      have p11 : ∃ i, p i = 11 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons (dead_elim dp10) (all_cons id all_nil)))
      have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
      have p15 : ∃ i, p i = 15 := step_elim hp p11 (all_cons (dead_elim dp12) (all_cons id all_nil))
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
      have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
      have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
      exact dead_elim dq13 q13
    have dq11 : ∀ j, q j ≠ 11 := not_in fun q11 => by
      have dp11 : ∀ i, p i ≠ 11 := disj_q hdisj q11
      have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
        have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
        have p6 : ∃ i, p i = 6 := step_elim hp p2 (all_cons (dead_elim dp3) (all_cons id all_nil))
        have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
        have p10 : ∃ i, p i = 10 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons id (all_cons (dead_elim dp11) all_nil)))
        have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
        have p14 : ∃ i, p i = 14 := step_elim hp p10 (all_cons (dead_elim dp11) (all_cons id all_nil))
        have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
        have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have q12 : ∃ j, q j = 12 := step_elim hq q11 (all_cons id (all_cons (dead_elim dq15) all_nil))
        have dp12 : ∀ i, p i ≠ 12 := disj_q hdisj q12
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
        have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
        exact dead_elim dq13 q13
      have dp6 : ∀ i, p i ≠ 6 := not_in fun p6 => by
        have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
        have p10 : ∃ i, p i = 10 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons id (all_cons (dead_elim dp11) all_nil)))
        have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
        have p14 : ∃ i, p i = 14 := step_elim hp p10 (all_cons (dead_elim dp11) (all_cons id all_nil))
        have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
        have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have q12 : ∃ j, q j = 12 := step_elim hq q11 (all_cons id (all_cons (dead_elim dq15) all_nil))
        have dp12 : ∀ i, p i ≠ 12 := disj_q hdisj q12
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
        have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
        exact dead_elim dq13 q13
      have dp10 : ∀ i, p i ≠ 10 := not_in fun p10 => by
        have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
        have p14 : ∃ i, p i = 14 := step_elim hp p10 (all_cons (dead_elim dp11) (all_cons id all_nil))
        have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
        have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have q12 : ∃ j, q j = 12 := step_elim hq q11 (all_cons id (all_cons (dead_elim dq15) all_nil))
        have dp12 : ∀ i, p i ≠ 12 := disj_q hdisj q12
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
        have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
        exact dead_elim dq13 q13
      have p14 : ∃ i, p i = 14 := step_elim hp p0 (all_cons (dead_elim dp2) (all_cons (dead_elim dp6) (all_cons (dead_elim dp10) (all_cons id all_nil))))
      have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
      have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have q12 : ∃ j, q j = 12 := step_elim hq q11 (all_cons id (all_cons (dead_elim dq15) all_nil))
      have dp12 : ∀ i, p i ≠ 12 := disj_q hdisj q12
      have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
      have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
      have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
      exact dead_elim dq13 q13
    have q12 : ∃ j, q j = 12 := step_elim hq q7 (all_cons (dead_elim dq8) (all_cons (dead_elim dq11) (all_cons id all_nil)))
    have dp12 : ∀ i, p i ≠ 12 := disj_q hdisj q12
    have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
      have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
      have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq14 all_nil))
      have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
      have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
      have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
      exact dead_elim dq13 q13
    have dp10 : ∀ i, p i ≠ 10 := not_in fun p10 => by
      have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
      have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons id (all_cons (dead_elim dp14) all_nil))
      have p15 : ∃ i, p i = 15 := step_elim hp p11 (all_cons (dead_elim dp12) (all_cons id all_nil))
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
      have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
      have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
      exact dead_elim dq13 q13
    have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
      have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
      have p6 : ∃ i, p i = 6 := step_elim hp p2 (all_cons (dead_elim dp3) (all_cons id all_nil))
      have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
      have p11 : ∃ i, p i = 11 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons (dead_elim dp10) (all_cons id all_nil)))
      have p15 : ∃ i, p i = 15 := step_elim hp p11 (all_cons (dead_elim dp12) (all_cons id all_nil))
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
      have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
      have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
      exact dead_elim dq13 q13
    have p6 : ∃ i, p i = 6 := step_elim hp p0 (all_cons (dead_elim dp2) (all_cons id (all_cons (dead_elim dp10) (all_cons (dead_elim dp14) all_nil))))
    have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
    have p11 : ∃ i, p i = 11 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons (dead_elim dp10) (all_cons id all_nil)))
    have p15 : ∃ i, p i = 15 := step_elim hp p11 (all_cons (dead_elim dp12) (all_cons id all_nil))
    have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
    have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
    have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
    have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
    exact dead_elim dq13 q13
  have q2 : ∃ j, q j = 2 := step_elim hq q1 (all_cons id (all_cons (dead_elim dq3) (all_cons (dead_elim dq4) (all_cons (dead_elim dq5) all_nil))))
  have dp2 : ∀ i, p i ≠ 2 := disj_q hdisj q2
  have q6 : ∃ j, q j = 6 := step_elim hq q2 (all_cons (dead_elim dq3) (all_cons id all_nil))
  have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
  have dq10 : ∀ j, q j ≠ 10 := not_in fun q10 => by
    have dp10 : ∀ i, p i ≠ 10 := disj_q hdisj q10
    have p14 : ∃ i, p i = 14 := step_elim hp p0 (all_cons (dead_elim dp2) (all_cons (dead_elim dp6) (all_cons (dead_elim dp10) (all_cons id all_nil))))
    have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
    have q11 : ∃ j, q j = 11 := step_elim hq q10 (all_cons id (all_cons (dead_elim dq14) all_nil))
    have dp11 : ∀ i, p i ≠ 11 := disj_q hdisj q11
    have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
    have q12 : ∃ j, q j = 12 := step_elim hq q11 (all_cons id (all_cons (dead_elim dq15) all_nil))
    have dp12 : ∀ i, p i ≠ 12 := disj_q hdisj q12
    have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq16) all_nil))
    have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
    have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
    exact dead_elim dq13 q13
  have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
    have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
    have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
    have dp12 : ∀ i, p i ≠ 12 := not_in fun p12 => by
      have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq15 all_nil))
      have q7 : ∃ j, q j = 7 := step_elim hq q6 (all_cons id (all_cons (dead_elim dq10) (all_cons (dead_elim dq11) all_nil)))
      have dp7 : ∀ i, p i ≠ 7 := disj_q hdisj q7
      have q8 : ∃ j, q j = 8 := step_elim hq q7 (all_cons id (all_cons (dead_elim dq11) (all_cons (dead_elim dq12) all_nil)))
      have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
      have q9 : ∃ j, q j = 9 := step_elim hq q8 (all_cons id (all_cons (dead_elim dq12) all_nil))
      have dp9 : ∀ i, p i ≠ 9 := disj_q hdisj q9
      have q13 : ∃ j, q j = 13 := step_elim hq q9 (all_cons (dead_elim dq0) (all_cons id all_nil))
      have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
      have p16 : ∃ i, p i = 16 := step_elim hp p12 (all_cons (dead_elim dp13) (all_cons id all_nil))
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have q17 : ∃ j, q j = 17 := step_elim hq q13 (all_cons (dead_elim dq0) (all_cons id all_nil))
      have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
      have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp1 (all_cons dp17 all_nil))
      exact dead_elim dp16 p16
    have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
    have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
    have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq16 all_nil))
    have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq9 (all_cons dq12 all_nil))
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq15 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq11 (all_cons dq12 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq10 (all_cons dq11 all_nil)))
    exact dead_elim dq6 q6
  have p10 : ∃ i, p i = 10 := step_elim hp p0 (all_cons (dead_elim dp2) (all_cons (dead_elim dp6) (all_cons id (all_cons (dead_elim dp14) all_nil))))
  have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons id (all_cons (dead_elim dp14) all_nil))
  have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
  have q7 : ∃ j, q j = 7 := step_elim hq q6 (all_cons id (all_cons (dead_elim dq10) (all_cons (dead_elim dq11) all_nil)))
  have dp7 : ∀ i, p i ≠ 7 := disj_q hdisj q7
  have dp12 : ∀ i, p i ≠ 12 := not_in fun p12 => by
    have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
    have q8 : ∃ j, q j = 8 := step_elim hq q7 (all_cons id (all_cons (dead_elim dq11) (all_cons (dead_elim dq12) all_nil)))
    have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
    have q9 : ∃ j, q j = 9 := step_elim hq q8 (all_cons id (all_cons (dead_elim dq12) all_nil))
    have dp9 : ∀ i, p i ≠ 9 := disj_q hdisj q9
    have q13 : ∃ j, q j = 13 := step_elim hq q9 (all_cons (dead_elim dq0) (all_cons id all_nil))
    have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
    have p16 : ∃ i, p i = 16 := step_elim hp p12 (all_cons (dead_elim dp13) (all_cons id all_nil))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have q17 : ∃ j, q j = 17 := step_elim hq q13 (all_cons (dead_elim dq0) (all_cons id all_nil))
    have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
    have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp1 (all_cons dp17 all_nil))
    exact dead_elim dp16 p16
  have p15 : ∃ i, p i = 15 := step_elim hp p11 (all_cons (dead_elim dp12) (all_cons id all_nil))
  have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
  have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons (dead_elim dp12) (all_cons id all_nil)))
  have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
  have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
  have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
  have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq17 all_nil))
  have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
  have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq16 all_nil))
  have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq9 (all_cons dq12 all_nil))
  have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq11 (all_cons dq12 all_nil)))
  exact dead_elim dq7 q7
