import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28231 :
  let N : List (List ℕ) := [[3, 4, 5], [9, 10], [15, 16, 17], [1, 4, 5, 8], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 2, 8], [1, 2], [2, 10, 11], [0, 11, 12], [2, 12, 13], [0, 13, 14], [0, 2, 14], [0, 2], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 1, 20], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 16 ∧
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
  have p9 : ∃ i, p i = 9 := ⟨0, hp0⟩
  have q16 : ∃ j, q j = 16 := ⟨0, hq0⟩
  have dq9 : ∀ j, q j ≠ 9 := disj_p hdisj p9
  have dp16 : ∀ i, p i ≠ 16 := disj_q hdisj q16
  have dp10 : ∀ i, p i ≠ 10 := not_in fun p10 => by
    have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
    have dp0 : ∀ i, p i ≠ 0 := not_in fun p0 => by
      have dq0 : ∀ j, q j ≠ 0 := disj_p hdisj p0
      have dq20 : ∀ j, q j ≠ 20 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
      have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq20 all_nil)))
      have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq1 (all_cons dq19 (all_cons dq20 all_nil)))
      have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq0 (all_cons dq18 (all_cons dq19 all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq1 (all_cons dq17 (all_cons dq18 all_nil)))
      exact dead_elim dq16 q16
    have dq17 : ∀ j, q j ≠ 17 := not_in fun q17 => by
      have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
      have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp0 (all_cons dp16 (all_cons dp17 all_nil)))
      have dp2 : ∀ i, p i ≠ 2 := sink_elim hp (all_cons dp15 (all_cons dp16 (all_cons dp17 all_nil)))
      have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp0 (all_cons dp2 all_nil))
      have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp0 (all_cons dp2 (all_cons dp14 all_nil)))
      have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp0 (all_cons dp13 (all_cons dp14 all_nil)))
      have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp2 (all_cons dp12 (all_cons dp13 all_nil)))
      have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp0 (all_cons dp11 (all_cons dp12 all_nil)))
      exact dead_elim dp10 p10
    have q18 : ∃ j, q j = 18 := step_elim hq q16 (all_cons (dead_elim dq1) (all_cons (dead_elim dq17) (all_cons id all_nil)))
    have dp18 : ∀ i, p i ≠ 18 := disj_q hdisj q18
    have dq19 : ∀ j, q j ≠ 19 := not_in fun q19 => by
      have dp19 : ∀ i, p i ≠ 19 := disj_q hdisj q19
      have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp0 (all_cons dp18 (all_cons dp19 all_nil)))
      have dp15 : ∀ i, p i ≠ 15 := sink_elim hp (all_cons dp0 (all_cons dp16 (all_cons dp17 all_nil)))
      have dp2 : ∀ i, p i ≠ 2 := sink_elim hp (all_cons dp15 (all_cons dp16 (all_cons dp17 all_nil)))
      have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp0 (all_cons dp2 all_nil))
      have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp0 (all_cons dp2 (all_cons dp14 all_nil)))
      have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp0 (all_cons dp13 (all_cons dp14 all_nil)))
      have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp2 (all_cons dp12 (all_cons dp13 all_nil)))
      have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp0 (all_cons dp11 (all_cons dp12 all_nil)))
      exact dead_elim dp10 p10
    have q20 : ∃ j, q j = 20 := step_elim hq q18 (all_cons (dead_elim dq1) (all_cons (dead_elim dq19) (all_cons id all_nil)))
    have dp20 : ∀ i, p i ≠ 20 := disj_q hdisj q20
    have q0 : ∃ j, q j = 0 := step_elim hq q20 (all_cons id (all_cons (dead_elim dq1) all_nil))
    have dp11 : ∀ i, p i ≠ 11 := not_in fun p11 => by
      have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
      have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
        have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
        have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq1 (all_cons dq6 (all_cons dq7 all_nil)))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq2 (all_cons dq5 (all_cons dq6 all_nil)))
        have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq1 (all_cons dq4 (all_cons dq5 (all_cons dq8 all_nil))))
        have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq3 (all_cons dq4 (all_cons dq5 all_nil)))
        exact dead_elim dq0 q0
      have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp0 (all_cons dp2 all_nil))
      have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp0 (all_cons dp2 (all_cons dp14 all_nil)))
      have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp0 (all_cons dp13 (all_cons dp14 all_nil)))
      have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp2 (all_cons dp12 (all_cons dp13 all_nil)))
      exact dead_elim dp11 p11
    have p12 : ∃ i, p i = 12 := step_elim hp p10 (all_cons (dead_elim dp0) (all_cons (dead_elim dp11) (all_cons id all_nil)))
    have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
    have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
      have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
      have p2 : ∃ i, p i = 2 := step_elim hp p14 (all_cons (dead_elim dp0) (all_cons id all_nil))
      have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
      have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq1 (all_cons dq6 (all_cons dq7 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq2 (all_cons dq5 (all_cons dq6 all_nil)))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq1 (all_cons dq4 (all_cons dq5 (all_cons dq8 all_nil))))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq3 (all_cons dq4 (all_cons dq5 all_nil)))
      exact dead_elim dq0 q0
    have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons (dead_elim dp0) (all_cons id (all_cons (dead_elim dp14) all_nil)))
    have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
    have p2 : ∃ i, p i = 2 := step_elim hp p13 (all_cons (dead_elim dp0) (all_cons id (all_cons (dead_elim dp14) all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
    have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq2 (all_cons dq12 (all_cons dq13 all_nil)))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq1 (all_cons dq6 (all_cons dq7 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq2 (all_cons dq5 (all_cons dq6 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq1 (all_cons dq4 (all_cons dq5 (all_cons dq8 all_nil))))
    have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq3 (all_cons dq4 (all_cons dq5 all_nil)))
    exact dead_elim dq0 q0
  have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
    have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
    have dq17 : ∀ j, q j ≠ 17 := not_in fun q17 => by
      have dp17 : ∀ i, p i ≠ 17 := disj_q hdisj q17
      have p15 : ∃ i, p i = 15 := step_elim hp p2 (all_cons id (all_cons (dead_elim dp16) (all_cons (dead_elim dp17) all_nil)))
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have p0 : ∃ i, p i = 0 := step_elim hp p15 (all_cons id (all_cons (dead_elim dp16) (all_cons (dead_elim dp17) all_nil)))
      have dq0 : ∀ j, q j ≠ 0 := disj_p hdisj p0
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq0 (all_cons dq2 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq14 all_nil)))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq0 (all_cons dq13 (all_cons dq14 all_nil)))
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq2 (all_cons dq12 (all_cons dq13 all_nil)))
      have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq11 (all_cons dq12 all_nil)))
      have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
      have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
      have dq20 : ∀ j, q j ≠ 20 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
      have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq20 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
      have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq1 (all_cons dq19 (all_cons dq20 all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq1 (all_cons dq6 (all_cons dq7 all_nil)))
      have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq0 (all_cons dq18 (all_cons dq19 all_nil)))
      exact dead_elim dq17 q17
    have dp15 : ∀ i, p i ≠ 15 := not_in fun p15 => by
      have dq15 : ∀ j, q j ≠ 15 := disj_p hdisj p15
      have dp0 : ∀ i, p i ≠ 0 := not_in fun p0 => by
        have dq0 : ∀ j, q j ≠ 0 := disj_p hdisj p0
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq0 (all_cons dq2 all_nil))
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq14 all_nil)))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq0 (all_cons dq13 (all_cons dq14 all_nil)))
        have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq2 (all_cons dq12 (all_cons dq13 all_nil)))
        have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq11 (all_cons dq12 all_nil)))
        have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
        have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
        have dq20 : ∀ j, q j ≠ 20 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
        have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq20 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
        have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq1 (all_cons dq19 (all_cons dq20 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq1 (all_cons dq6 (all_cons dq7 all_nil)))
        have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq1 (all_cons dq17 (all_cons dq18 all_nil)))
        exact dead_elim dq16 q16
      have p17 : ∃ i, p i = 17 := step_elim hp p15 (all_cons (dead_elim dp0) (all_cons (dead_elim dp16) (all_cons id all_nil)))
      have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have q1 : ∃ j, q j = 1 := step_elim hq q16 (all_cons id (all_cons (dead_elim dq17) (all_cons (dead_elim dq18) all_nil)))
        have dp1 : ∀ i, p i ≠ 1 := disj_q hdisj q1
        have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
        have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp0 (all_cons dp1 (all_cons dp20 all_nil)))
        have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp1 (all_cons dp19 (all_cons dp20 all_nil)))
        exact dead_elim dp18 p18
      have p19 : ∃ i, p i = 19 := step_elim hp p17 (all_cons (dead_elim dp0) (all_cons (dead_elim dp18) (all_cons id all_nil)))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have dp1 : ∀ i, p i ≠ 1 := not_in fun p1 => by
        have dq1 : ∀ j, q j ≠ 1 := disj_p hdisj p1
        have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq1 (all_cons dq6 (all_cons dq7 all_nil)))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq2 (all_cons dq5 (all_cons dq6 all_nil)))
        have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq1 (all_cons dq4 (all_cons dq5 (all_cons dq8 all_nil))))
        have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq3 (all_cons dq4 (all_cons dq5 all_nil)))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq0 (all_cons dq2 all_nil))
        have dq20 : ∀ j, q j ≠ 20 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq14 all_nil)))
        have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq1 (all_cons dq19 (all_cons dq20 all_nil)))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq0 (all_cons dq13 (all_cons dq14 all_nil)))
        have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq1 (all_cons dq17 (all_cons dq18 all_nil)))
        exact dead_elim dq16 q16
      have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
      have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp0 (all_cons dp1 (all_cons dp20 all_nil)))
      exact dead_elim dp19 p19
    have p17 : ∃ i, p i = 17 := step_elim hp p2 (all_cons (dead_elim dp15) (all_cons (dead_elim dp16) (all_cons id all_nil)))
    have dp0 : ∀ i, p i ≠ 0 := not_in fun p0 => by
      have dq0 : ∀ j, q j ≠ 0 := disj_p hdisj p0
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq0 (all_cons dq2 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq14 all_nil)))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq0 (all_cons dq13 (all_cons dq14 all_nil)))
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq2 (all_cons dq12 (all_cons dq13 all_nil)))
      have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq11 (all_cons dq12 all_nil)))
      have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
      have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
      have dq20 : ∀ j, q j ≠ 20 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
      have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq20 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
      have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq1 (all_cons dq19 (all_cons dq20 all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq1 (all_cons dq6 (all_cons dq7 all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq1 (all_cons dq17 (all_cons dq18 all_nil)))
      exact dead_elim dq16 q16
    have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
      have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
      have q1 : ∃ j, q j = 1 := step_elim hq q16 (all_cons id (all_cons (dead_elim dq17) (all_cons (dead_elim dq18) all_nil)))
      have dp1 : ∀ i, p i ≠ 1 := disj_q hdisj q1
      have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
      have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp0 (all_cons dp1 (all_cons dp20 all_nil)))
      have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp1 (all_cons dp19 (all_cons dp20 all_nil)))
      exact dead_elim dp18 p18
    have p19 : ∃ i, p i = 19 := step_elim hp p17 (all_cons (dead_elim dp0) (all_cons (dead_elim dp18) (all_cons id all_nil)))
    have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
    have dp1 : ∀ i, p i ≠ 1 := not_in fun p1 => by
      have dq1 : ∀ j, q j ≠ 1 := disj_p hdisj p1
      have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq2 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq8 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq2 (all_cons dq7 (all_cons dq8 all_nil)))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq1 (all_cons dq6 (all_cons dq7 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq2 (all_cons dq5 (all_cons dq6 all_nil)))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq1 (all_cons dq4 (all_cons dq5 (all_cons dq8 all_nil))))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq3 (all_cons dq4 (all_cons dq5 all_nil)))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq0 (all_cons dq2 all_nil))
      have dq20 : ∀ j, q j ≠ 20 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq14 all_nil)))
      have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq1 (all_cons dq19 (all_cons dq20 all_nil)))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq0 (all_cons dq13 (all_cons dq14 all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq1 (all_cons dq17 (all_cons dq18 all_nil)))
      exact dead_elim dq16 q16
    have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
    have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp0 (all_cons dp1 (all_cons dp20 all_nil)))
    exact dead_elim dp19 p19
  have p11 : ∃ i, p i = 11 := step_elim hp p9 (all_cons (dead_elim dp2) (all_cons (dead_elim dp10) (all_cons id all_nil)))
  have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
  have dq1 : ∀ j, q j ≠ 1 := not_in fun q1 => by
    have dp1 : ∀ i, p i ≠ 1 := disj_q hdisj q1
    have dp8 : ∀ i, p i ≠ 8 := sink_elim hp (all_cons dp1 (all_cons dp2 all_nil))
    have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp1 (all_cons dp2 (all_cons dp8 all_nil)))
    have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp2 (all_cons dp7 (all_cons dp8 all_nil)))
    have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp1 (all_cons dp6 (all_cons dp7 all_nil)))
    have dp4 : ∀ i, p i ≠ 4 := sink_elim hp (all_cons dp2 (all_cons dp5 (all_cons dp6 all_nil)))
    have dp3 : ∀ i, p i ≠ 3 := sink_elim hp (all_cons dp1 (all_cons dp4 (all_cons dp5 (all_cons dp8 all_nil))))
    have dp0 : ∀ i, p i ≠ 0 := sink_elim hp (all_cons dp3 (all_cons dp4 (all_cons dp5 all_nil)))
    have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp0 (all_cons dp2 all_nil))
    have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
    have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp0 (all_cons dp2 (all_cons dp14 all_nil)))
    have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp0 (all_cons dp1 (all_cons dp20 all_nil)))
    have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp0 (all_cons dp13 (all_cons dp14 all_nil)))
    have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp1 (all_cons dp19 (all_cons dp20 all_nil)))
    have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp2 (all_cons dp12 (all_cons dp13 all_nil)))
    exact dead_elim dp11 p11
  have dp12 : ∀ i, p i ≠ 12 := not_in fun p12 => by
    have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
    have dp0 : ∀ i, p i ≠ 0 := not_in fun p0 => by
      have dq0 : ∀ j, q j ≠ 0 := disj_p hdisj p0
      have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq11 (all_cons dq12 all_nil)))
      have dq20 : ∀ j, q j ≠ 20 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
      have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq20 all_nil)))
      have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq1 (all_cons dq19 (all_cons dq20 all_nil)))
      have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq0 (all_cons dq18 (all_cons dq19 all_nil)))
      have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq1 (all_cons dq17 (all_cons dq18 all_nil)))
      exact dead_elim dq16 q16
    have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp0 (all_cons dp2 all_nil))
    have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp0 (all_cons dp2 (all_cons dp14 all_nil)))
    have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp0 (all_cons dp13 (all_cons dp14 all_nil)))
    exact dead_elim dp12 p12
  have p13 : ∃ i, p i = 13 := step_elim hp p11 (all_cons (dead_elim dp2) (all_cons (dead_elim dp12) (all_cons id all_nil)))
  have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
  have dp0 : ∀ i, p i ≠ 0 := not_in fun p0 => by
    have dq0 : ∀ j, q j ≠ 0 := disj_p hdisj p0
    have dq20 : ∀ j, q j ≠ 20 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
    have dq19 : ∀ j, q j ≠ 19 := sink_elim hq (all_cons dq0 (all_cons dq1 (all_cons dq20 all_nil)))
    have dq18 : ∀ j, q j ≠ 18 := sink_elim hq (all_cons dq1 (all_cons dq19 (all_cons dq20 all_nil)))
    have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq0 (all_cons dq18 (all_cons dq19 all_nil)))
    have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq1 (all_cons dq17 (all_cons dq18 all_nil)))
    exact dead_elim dq16 q16
  have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp0 (all_cons dp2 all_nil))
  have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp0 (all_cons dp2 (all_cons dp14 all_nil)))
  exact dead_elim dp13 p13
