import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28070 :
  let N : List (List ℕ) := [[2, 8, 14], [2, 3, 5], [3, 8, 9], [4, 9, 10], [5, 10, 11], [6, 11, 12], [7, 12, 13], [0, 13], [9, 14, 15], [10, 15, 16], [11, 16, 17], [12, 17, 18], [13, 18, 19], [0, 19], [1, 15], [1, 16], [1, 17], [1, 18], [1, 19], [0, 1]]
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
  have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
    have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
    have p15 : ∃ i, p i = 15 := step_elim hp p14 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
    have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
    have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
    have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
    have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
    have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq16 (all_cons dq17 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq15 (all_cons dq16 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq9 (all_cons dq14 (all_cons dq15 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq2 (all_cons dq3 (all_cons dq5 all_nil)))
    exact dead_elim dq1 q1
  have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
    have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
    have dq3 : ∀ j, q j ≠ 3 := not_in fun q3 => by
      have dp3 : ∀ i, p i ≠ 3 := disj_q hdisj q3
      have dq9 : ∀ j, q j ≠ 9 := not_in fun q9 => by
        have dp9 : ∀ i, p i ≠ 9 := disj_q hdisj q9
        have p8 : ∃ i, p i = 8 := step_elim hp p2 (all_cons (dead_elim dp3) (all_cons id (all_cons (dead_elim dp9) all_nil)))
        have dq8 : ∀ j, q j ≠ 8 := disj_p hdisj p8
        have p15 : ∃ i, p i = 15 := step_elim hp p8 (all_cons (dead_elim dp9) (all_cons (dead_elim dp14) (all_cons id all_nil)))
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have q10 : ∃ j, q j = 10 := step_elim hq q9 (all_cons id (all_cons (dead_elim dq15) (all_cons (dead_elim dq16) all_nil)))
        have dp10 : ∀ i, p i ≠ 10 := disj_q hdisj q10
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have q11 : ∃ j, q j = 11 := step_elim hq q10 (all_cons id (all_cons (dead_elim dq16) (all_cons (dead_elim dq17) all_nil)))
        have dp11 : ∀ i, p i ≠ 11 := disj_q hdisj q11
        have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have q12 : ∃ j, q j = 12 := step_elim hq q11 (all_cons id (all_cons (dead_elim dq17) (all_cons (dead_elim dq18) all_nil)))
        have dp12 : ∀ i, p i ≠ 12 := disj_q hdisj q12
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have q13 : ∃ j, q j = 13 := step_elim hq q12 (all_cons id (all_cons (dead_elim dq18) (all_cons (dead_elim dq19) all_nil)))
        have dp13 : ∀ i, p i ≠ 13 := disj_q hdisj q13
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        exact dead_elim dq13 q13
      have dp8 : ∀ i, p i ≠ 8 := not_in fun p8 => by
        have dq8 : ∀ j, q j ≠ 8 := disj_p hdisj p8
        have dp15 : ∀ i, p i ≠ 15 := not_in fun p15 => by
          have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
          have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
          have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
          have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
          have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
          have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
          have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
          have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
          have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
          have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq16 (all_cons dq17 all_nil)))
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
          have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq9 (all_cons dq10 all_nil)))
          exact dead_elim dq3 q3
        have p9 : ∃ i, p i = 9 := step_elim hp p8 (all_cons id (all_cons (dead_elim dp14) (all_cons (dead_elim dp15) all_nil)))
        have dp16 : ∀ i, p i ≠ 16 := not_in fun p16 => by
          have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
          have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
          have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
          have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
          have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
          have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
          have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
          have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
          have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq16 (all_cons dq17 all_nil)))
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
          have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq9 (all_cons dq10 all_nil)))
          exact dead_elim dq3 q3
        have p10 : ∃ i, p i = 10 := step_elim hp p9 (all_cons id (all_cons (dead_elim dp15) (all_cons (dead_elim dp16) all_nil)))
        have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
        have q4 : ∃ j, q j = 4 := step_elim hq q3 (all_cons id (all_cons (dead_elim dq9) (all_cons (dead_elim dq10) all_nil)))
        have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
        have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
          have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
          have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
          have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
          have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
          have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
          have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
          have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
          exact dead_elim dq4 q4
        have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons id (all_cons (dead_elim dp16) (all_cons (dead_elim dp17) all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
        have q5 : ∃ j, q j = 5 := step_elim hq q4 (all_cons id (all_cons (dead_elim dq10) (all_cons (dead_elim dq11) all_nil)))
        have dp5 : ∀ i, p i ≠ 5 := disj_q hdisj q5
        have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
          have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
          have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
          have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
          have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
          have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
          exact dead_elim dq5 q5
        have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons id (all_cons (dead_elim dp17) (all_cons (dead_elim dp18) all_nil)))
        have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
        have q6 : ∃ j, q j = 6 := step_elim hq q5 (all_cons id (all_cons (dead_elim dq11) (all_cons (dead_elim dq12) all_nil)))
        have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
        have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
          have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
          exact dead_elim dq6 q6
        have p19 : ∃ i, p i = 19 := step_elim hp p12 (all_cons (dead_elim dp13) (all_cons (dead_elim dp18) (all_cons id all_nil)))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        exact dead_elim dq6 q6
      have p9 : ∃ i, p i = 9 := step_elim hp p2 (all_cons (dead_elim dp3) (all_cons (dead_elim dp8) (all_cons id all_nil)))
      have dp15 : ∀ i, p i ≠ 15 := not_in fun p15 => by
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq16 (all_cons dq17 all_nil)))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
        have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq9 (all_cons dq10 all_nil)))
        exact dead_elim dq3 q3
      have dp16 : ∀ i, p i ≠ 16 := not_in fun p16 => by
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq16 (all_cons dq17 all_nil)))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
        have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq9 (all_cons dq10 all_nil)))
        exact dead_elim dq3 q3
      have p10 : ∃ i, p i = 10 := step_elim hp p9 (all_cons id (all_cons (dead_elim dp15) (all_cons (dead_elim dp16) all_nil)))
      have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
      have q4 : ∃ j, q j = 4 := step_elim hq q3 (all_cons id (all_cons (dead_elim dq9) (all_cons (dead_elim dq10) all_nil)))
      have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
      have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
        exact dead_elim dq4 q4
      have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons id (all_cons (dead_elim dp16) (all_cons (dead_elim dp17) all_nil)))
      have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
      have q5 : ∃ j, q j = 5 := step_elim hq q4 (all_cons id (all_cons (dead_elim dq10) (all_cons (dead_elim dq11) all_nil)))
      have dp5 : ∀ i, p i ≠ 5 := disj_q hdisj q5
      have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        exact dead_elim dq5 q5
      have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons id (all_cons (dead_elim dp17) (all_cons (dead_elim dp18) all_nil)))
      have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
      have q6 : ∃ j, q j = 6 := step_elim hq q5 (all_cons id (all_cons (dead_elim dq11) (all_cons (dead_elim dq12) all_nil)))
      have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
      have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
        have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        exact dead_elim dq6 q6
      have p19 : ∃ i, p i = 19 := step_elim hp p12 (all_cons (dead_elim dp13) (all_cons (dead_elim dp18) (all_cons id all_nil)))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
      exact dead_elim dq6 q6
    have q5 : ∃ j, q j = 5 := step_elim hq q1 (all_cons (dead_elim dq2) (all_cons (dead_elim dq3) (all_cons id all_nil)))
    have dp5 : ∀ i, p i ≠ 5 := disj_q hdisj q5
    have dp8 : ∀ i, p i ≠ 8 := not_in fun p8 => by
      have dq8 : ∀ j, q j ≠ 8 := disj_p hdisj p8
      have dp15 : ∀ i, p i ≠ 15 := not_in fun p15 => by
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        exact dead_elim dq5 q5
      have p9 : ∃ i, p i = 9 := step_elim hp p8 (all_cons id (all_cons (dead_elim dp14) (all_cons (dead_elim dp15) all_nil)))
      have dq9 : ∀ j, q j ≠ 9 := disj_p hdisj p9
      have dp16 : ∀ i, p i ≠ 16 := not_in fun p16 => by
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        exact dead_elim dq5 q5
      have p10 : ∃ i, p i = 10 := step_elim hp p9 (all_cons id (all_cons (dead_elim dp15) (all_cons (dead_elim dp16) all_nil)))
      have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
      have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        exact dead_elim dq5 q5
      have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons id (all_cons (dead_elim dp16) (all_cons (dead_elim dp17) all_nil)))
      have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
      have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        exact dead_elim dq5 q5
      have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons id (all_cons (dead_elim dp17) (all_cons (dead_elim dp18) all_nil)))
      have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
      have q6 : ∃ j, q j = 6 := step_elim hq q5 (all_cons id (all_cons (dead_elim dq11) (all_cons (dead_elim dq12) all_nil)))
      have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
      have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
        have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        exact dead_elim dq6 q6
      have p19 : ∃ i, p i = 19 := step_elim hp p12 (all_cons (dead_elim dp13) (all_cons (dead_elim dp18) (all_cons id all_nil)))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
      exact dead_elim dq6 q6
    have dp9 : ∀ i, p i ≠ 9 := not_in fun p9 => by
      have dq9 : ∀ j, q j ≠ 9 := disj_p hdisj p9
      have dp15 : ∀ i, p i ≠ 15 := not_in fun p15 => by
        have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
        have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        exact dead_elim dq5 q5
      have dp16 : ∀ i, p i ≠ 16 := not_in fun p16 => by
        have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
        have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        exact dead_elim dq5 q5
      have p10 : ∃ i, p i = 10 := step_elim hp p9 (all_cons id (all_cons (dead_elim dp15) (all_cons (dead_elim dp16) all_nil)))
      have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
      have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        exact dead_elim dq5 q5
      have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons id (all_cons (dead_elim dp16) (all_cons (dead_elim dp17) all_nil)))
      have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
      have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        exact dead_elim dq5 q5
      have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons id (all_cons (dead_elim dp17) (all_cons (dead_elim dp18) all_nil)))
      have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
      have q6 : ∃ j, q j = 6 := step_elim hq q5 (all_cons id (all_cons (dead_elim dq11) (all_cons (dead_elim dq12) all_nil)))
      have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
      have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
        have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        exact dead_elim dq6 q6
      have p19 : ∃ i, p i = 19 := step_elim hp p12 (all_cons (dead_elim dp13) (all_cons (dead_elim dp18) (all_cons id all_nil)))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
      exact dead_elim dq6 q6
    have p3 : ∃ i, p i = 3 := step_elim hp p2 (all_cons id (all_cons (dead_elim dp8) (all_cons (dead_elim dp9) all_nil)))
    have dp4 : ∀ i, p i ≠ 4 := not_in fun p4 => by
      have dq4 : ∀ j, q j ≠ 4 := disj_p hdisj p4
      have dp10 : ∀ i, p i ≠ 10 := not_in fun p10 => by
        have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
        have dp16 : ∀ i, p i ≠ 16 := not_in fun p16 => by
          have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
          have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
          have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
          have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
          have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
          have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
          have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
          have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
          exact dead_elim dq5 q5
        have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp1 (all_cons dp16 all_nil))
        have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
          have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
          have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
          have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
          have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
          have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
          have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
          have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
          exact dead_elim dq5 q5
        have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons id (all_cons (dead_elim dp16) (all_cons (dead_elim dp17) all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
        have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
          have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
          have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
          have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
          have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
          have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
          have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
          exact dead_elim dq5 q5
        have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons id (all_cons (dead_elim dp17) (all_cons (dead_elim dp18) all_nil)))
        have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
        have q6 : ∃ j, q j = 6 := step_elim hq q5 (all_cons id (all_cons (dead_elim dq11) (all_cons (dead_elim dq12) all_nil)))
        have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
        have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
          have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
          exact dead_elim dq6 q6
        have p19 : ∃ i, p i = 19 := step_elim hp p12 (all_cons (dead_elim dp13) (all_cons (dead_elim dp18) (all_cons id all_nil)))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        exact dead_elim dq6 q6
      have p11 : ∃ i, p i = 11 := step_elim hp p4 (all_cons (dead_elim dp5) (all_cons (dead_elim dp10) (all_cons id all_nil)))
      have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
      have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
        have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
        have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        exact dead_elim dq5 q5
      have dp16 : ∀ i, p i ≠ 16 := sink_elim hp (all_cons dp1 (all_cons dp17 all_nil))
      have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp1 (all_cons dp16 all_nil))
      have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
        exact dead_elim dq5 q5
      have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons id (all_cons (dead_elim dp17) (all_cons (dead_elim dp18) all_nil)))
      have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
      have q6 : ∃ j, q j = 6 := step_elim hq q5 (all_cons id (all_cons (dead_elim dq11) (all_cons (dead_elim dq12) all_nil)))
      have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
      have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
        have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
        exact dead_elim dq6 q6
      have p19 : ∃ i, p i = 19 := step_elim hp p12 (all_cons (dead_elim dp13) (all_cons (dead_elim dp18) (all_cons id all_nil)))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
      exact dead_elim dq6 q6
    have p10 : ∃ i, p i = 10 := step_elim hp p3 (all_cons (dead_elim dp4) (all_cons (dead_elim dp9) (all_cons id all_nil)))
    have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
    have dp16 : ∀ i, p i ≠ 16 := not_in fun p16 => by
      have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
      have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
      have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
      have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
      exact dead_elim dq5 q5
    have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp1 (all_cons dp16 all_nil))
    have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
      have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
      have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
      have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
      exact dead_elim dq5 q5
    have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons id (all_cons (dead_elim dp16) (all_cons (dead_elim dp17) all_nil)))
    have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
    have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
      have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
      have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
      exact dead_elim dq5 q5
    have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons id (all_cons (dead_elim dp17) (all_cons (dead_elim dp18) all_nil)))
    have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
    have q6 : ∃ j, q j = 6 := step_elim hq q5 (all_cons id (all_cons (dead_elim dq11) (all_cons (dead_elim dq12) all_nil)))
    have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
    have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
      have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
      exact dead_elim dq6 q6
    have p19 : ∃ i, p i = 19 := step_elim hp p12 (all_cons (dead_elim dp13) (all_cons (dead_elim dp18) (all_cons id all_nil)))
    have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
    exact dead_elim dq6 q6
  have p8 : ∃ i, p i = 8 := step_elim hp p0 (all_cons (dead_elim dp2) (all_cons id (all_cons (dead_elim dp14) all_nil)))
  have dq8 : ∀ j, q j ≠ 8 := disj_p hdisj p8
  have dp15 : ∀ i, p i ≠ 15 := not_in fun p15 => by
    have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
    have p16 : ∃ i, p i = 16 := step_elim hp p15 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
    have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
    have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
    have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
    have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq16 (all_cons dq17 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq15 (all_cons dq16 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq2 (all_cons dq3 (all_cons dq5 all_nil)))
    exact dead_elim dq1 q1
  have p9 : ∃ i, p i = 9 := step_elim hp p8 (all_cons id (all_cons (dead_elim dp14) (all_cons (dead_elim dp15) all_nil)))
  have dq9 : ∀ j, q j ≠ 9 := disj_p hdisj p9
  have dp16 : ∀ i, p i ≠ 16 := not_in fun p16 => by
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
    have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
    have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
    have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
    have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq11 (all_cons dq16 (all_cons dq17 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq2 (all_cons dq3 (all_cons dq5 all_nil)))
    exact dead_elim dq1 q1
  have p10 : ∃ i, p i = 10 := step_elim hp p9 (all_cons id (all_cons (dead_elim dp15) (all_cons (dead_elim dp16) all_nil)))
  have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
  have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
    have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
    have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
    have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
    have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq12 (all_cons dq17 (all_cons dq18 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq2 (all_cons dq3 (all_cons dq5 all_nil)))
    exact dead_elim dq1 q1
  have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons id (all_cons (dead_elim dp16) (all_cons (dead_elim dp17) all_nil)))
  have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
  have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
    have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
    have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp1) (all_cons id all_nil))
    have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
    have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq18 (all_cons dq19 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq2 (all_cons dq3 (all_cons dq5 all_nil)))
    exact dead_elim dq1 q1
  have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons id (all_cons (dead_elim dp17) (all_cons (dead_elim dp18) all_nil)))
  have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
  have dp13 : ∀ i, p i ≠ 13 := not_in fun p13 => by
    have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq8 (all_cons dq9 all_nil)))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq2 (all_cons dq3 (all_cons dq5 all_nil)))
    exact dead_elim dq1 q1
  have p19 : ∃ i, p i = 19 := step_elim hp p12 (all_cons (dead_elim dp13) (all_cons (dead_elim dp18) (all_cons id all_nil)))
  have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
  have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq19 all_nil))
  have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq0 (all_cons dq13 all_nil))
  have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq12 (all_cons dq13 all_nil)))
  have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq11 (all_cons dq12 all_nil)))
  have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq10 (all_cons dq11 all_nil)))
  have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq4 (all_cons dq9 (all_cons dq10 all_nil)))
  have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq8 (all_cons dq9 all_nil)))
  have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq2 (all_cons dq3 (all_cons dq5 all_nil)))
  exact dead_elim dq1 q1
