import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28193 :
  let N : List (List ℕ) := [[2, 9, 10], [0, 9, 16], [3, 10], [5, 11], [0, 2, 3, 5, 6, 7, 8], [6, 12], [7, 13], [8, 14], [1, 15], [10, 16], [3, 11, 17], [5, 12, 18], [13, 19], [14, 20, 21], [15, 21], [1, 22], [4, 17], [4, 18], [4, 19], [4, 20], [4, 21], [4, 22], [1, 4, 9, 15, 17, 18]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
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
  have p1 : ∃ i, p i = 1 := ⟨0, hp0⟩
  have q4 : ∃ j, q j = 4 := ⟨0, hq0⟩
  have dq1 : ∀ j, q j ≠ 1 := disj_p hdisj p1
  have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
  have dp16 : ∀ i, p i ≠ 16 := not_in fun p16 => by
    have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
    have p17 : ∃ i, p i = 17 := step_elim hp p16 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
    have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
    have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
    have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
    have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
    have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
    have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
    have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq1 (all_cons dq15 all_nil))
    have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
    have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq19 all_nil))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq5 (all_cons dq12 (all_cons dq18 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
    have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq3 (all_cons dq11 (all_cons dq17 all_nil)))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
    have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq10 (all_cons dq16 all_nil))
    have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq2 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
    exact dead_elim dq4 q4
  have dq8 : ∀ j, q j ≠ 8 := not_in fun q8 => by
    have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
    have q15 : ∃ j, q j = 15 := step_elim hq q8 (all_cons (dead_elim dq1) (all_cons id all_nil))
    have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
    have q22 : ∃ j, q j = 22 := step_elim hq q15 (all_cons (dead_elim dq1) (all_cons id all_nil))
    have dp22 : ∀ i, p i ≠ 22 := disj_q hdisj q22
    have dp21 : ∀ i, p i ≠ 21 := sink_elim hp (all_cons dp4 (all_cons dp22 all_nil))
    have dp14 : ∀ i, p i ≠ 14 := sink_elim hp (all_cons dp15 (all_cons dp21 all_nil))
    have dp20 : ∀ i, p i ≠ 20 := sink_elim hp (all_cons dp4 (all_cons dp21 all_nil))
    have dp7 : ∀ i, p i ≠ 7 := sink_elim hp (all_cons dp8 (all_cons dp14 all_nil))
    have dp13 : ∀ i, p i ≠ 13 := sink_elim hp (all_cons dp14 (all_cons dp20 (all_cons dp21 all_nil)))
    have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp4 (all_cons dp20 all_nil))
    have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp7 (all_cons dp13 all_nil))
    have dp12 : ∀ i, p i ≠ 12 := sink_elim hp (all_cons dp13 (all_cons dp19 all_nil))
    have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp4 (all_cons dp19 all_nil))
    have dp5 : ∀ i, p i ≠ 5 := sink_elim hp (all_cons dp6 (all_cons dp12 all_nil))
    have dp11 : ∀ i, p i ≠ 11 := sink_elim hp (all_cons dp5 (all_cons dp12 (all_cons dp18 all_nil)))
    have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp4 (all_cons dp18 all_nil))
    have dp3 : ∀ i, p i ≠ 3 := sink_elim hp (all_cons dp5 (all_cons dp11 all_nil))
    have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp3 (all_cons dp11 (all_cons dp17 all_nil)))
    have dp2 : ∀ i, p i ≠ 2 := sink_elim hp (all_cons dp3 (all_cons dp10 all_nil))
    have dp9 : ∀ i, p i ≠ 9 := sink_elim hp (all_cons dp10 (all_cons dp16 all_nil))
    have dp0 : ∀ i, p i ≠ 0 := sink_elim hp (all_cons dp2 (all_cons dp9 (all_cons dp10 all_nil)))
    have dp1 : ∀ i, p i ≠ 1 := sink_elim hp (all_cons dp0 (all_cons dp9 (all_cons dp16 all_nil)))
    exact dead_elim dp1 p1
  have dp9 : ∀ i, p i ≠ 9 := not_in fun p9 => by
    have dq9 : ∀ j, q j ≠ 9 := disj_p hdisj p9
    have p10 : ∃ i, p i = 10 := step_elim hp p9 (all_cons id (all_cons (dead_elim dp16) all_nil))
    have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
    have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
      have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
      have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
      have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq19 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq5 (all_cons dq12 (all_cons dq18 all_nil)))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq2 (all_cons dq9 (all_cons dq10 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have dp3 : ∀ i, p i ≠ 3 := not_in fun p3 => by
      have dq3 : ∀ j, q j ≠ 3 := disj_p hdisj p3
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq2 (all_cons dq9 (all_cons dq10 all_nil)))
      have dp5 : ∀ i, p i ≠ 5 := not_in fun p5 => by
        have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
        have dp6 : ∀ i, p i ≠ 6 := not_in fun p6 => by
          have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
          have q7 : ∃ j, q j = 7 := step_elim hq q4 (all_cons (dead_elim dq0) (all_cons (dead_elim dq2) (all_cons (dead_elim dq3) (all_cons (dead_elim dq5) (all_cons (dead_elim dq6) (all_cons id (all_cons (dead_elim dq8) all_nil)))))))
          have dp7 : ∀ i, p i ≠ 7 := disj_q hdisj q7
          have p13 : ∃ i, p i = 13 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons id all_nil))
          have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
          have q14 : ∃ j, q j = 14 := step_elim hq q7 (all_cons (dead_elim dq8) (all_cons id all_nil))
          have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
          have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
            have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
            have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
            have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
            have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
            have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
            have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
            have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
            have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
            exact dead_elim dq15 q15
          have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp4 (all_cons dp20 all_nil))
          have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp4 (all_cons dp19 all_nil))
          have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
          have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
          have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
          have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
          have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
          have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
          exact dead_elim dq15 q15
        have p12 : ∃ i, p i = 12 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
        have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
        have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
          have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
          have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
          have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
          have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
          have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
          have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
          have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
          exact dead_elim dq4 q4
        have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp4 (all_cons dp19 all_nil))
        have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
        have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
        have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
          have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
          exact dead_elim dq4 q4
        have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
          have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
          have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
          have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
          have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
          have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
          exact dead_elim dq4 q4
        have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p11 : ∃ i, p i = 11 := step_elim hp p3 (all_cons (dead_elim dp5) (all_cons id all_nil))
      have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
      have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq19 all_nil))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons (dead_elim dp5) (all_cons id (all_cons (dead_elim dp18) all_nil)))
      have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
      have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
      have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
      have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
        have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons (dead_elim dp3) (all_cons id (all_cons (dead_elim dp17) all_nil)))
    have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
    have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
      have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
      have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq19 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq2 (all_cons dq9 (all_cons dq10 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have dp5 : ∀ i, p i ≠ 5 := not_in fun p5 => by
      have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq2 (all_cons dq9 (all_cons dq10 all_nil)))
      have dp6 : ∀ i, p i ≠ 6 := not_in fun p6 => by
        have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
        have q7 : ∃ j, q j = 7 := step_elim hq q4 (all_cons (dead_elim dq0) (all_cons (dead_elim dq2) (all_cons (dead_elim dq3) (all_cons (dead_elim dq5) (all_cons (dead_elim dq6) (all_cons id (all_cons (dead_elim dq8) all_nil)))))))
        have dp7 : ∀ i, p i ≠ 7 := disj_q hdisj q7
        have p13 : ∃ i, p i = 13 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons id all_nil))
        have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
        have q14 : ∃ j, q j = 14 := step_elim hq q7 (all_cons (dead_elim dq8) (all_cons id all_nil))
        have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
        have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
          have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
          have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
          have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
          have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
          have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
          have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
          exact dead_elim dq15 q15
        have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp4 (all_cons dp20 all_nil))
        have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
        have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        exact dead_elim dq15 q15
      have p12 : ∃ i, p i = 12 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
      have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
      have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
      have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
      have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
        have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons (dead_elim dp5) (all_cons id (all_cons (dead_elim dp18) all_nil)))
    have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
    have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq2 (all_cons dq9 (all_cons dq10 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
    have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
    have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
      have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq2 (all_cons dq9 (all_cons dq10 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq2 (all_cons dq9 (all_cons dq10 all_nil)))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
    have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
    have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
    have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
    have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
    have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq2 (all_cons dq9 (all_cons dq10 all_nil)))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
    exact dead_elim dq4 q4
  have p0 : ∃ i, p i = 0 := step_elim hp p1 (all_cons id (all_cons (dead_elim dp9) (all_cons (dead_elim dp16) all_nil)))
  have dq0 : ∀ j, q j ≠ 0 := disj_p hdisj p0
  have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
    have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
    have dp3 : ∀ i, p i ≠ 3 := not_in fun p3 => by
      have dq3 : ∀ j, q j ≠ 3 := disj_p hdisj p3
      have dp5 : ∀ i, p i ≠ 5 := not_in fun p5 => by
        have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
        have dp6 : ∀ i, p i ≠ 6 := not_in fun p6 => by
          have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
          have q7 : ∃ j, q j = 7 := step_elim hq q4 (all_cons (dead_elim dq0) (all_cons (dead_elim dq2) (all_cons (dead_elim dq3) (all_cons (dead_elim dq5) (all_cons (dead_elim dq6) (all_cons id (all_cons (dead_elim dq8) all_nil)))))))
          have dp7 : ∀ i, p i ≠ 7 := disj_q hdisj q7
          have p13 : ∃ i, p i = 13 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons id all_nil))
          have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
          have q14 : ∃ j, q j = 14 := step_elim hq q7 (all_cons (dead_elim dq8) (all_cons id all_nil))
          have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
          have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
            have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
            have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
            have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
            have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
            have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
            have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
            have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
            have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
            exact dead_elim dq15 q15
          have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp4 (all_cons dp20 all_nil))
          have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp4 (all_cons dp19 all_nil))
          have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp4 (all_cons dp18 all_nil))
          have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
          have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
          have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
          have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
          have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
          have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
          exact dead_elim dq15 q15
        have p12 : ∃ i, p i = 12 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
        have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
        have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
          have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
          have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
          have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
          have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
          have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
          have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
          have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
          exact dead_elim dq4 q4
        have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp4 (all_cons dp19 all_nil))
        have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp4 (all_cons dp18 all_nil))
        have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
        have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
        have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
          have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
          exact dead_elim dq4 q4
        have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
          have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
          have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
          have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
          have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
          have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
          have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
          have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
          have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
          exact dead_elim dq4 q4
        have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p11 : ∃ i, p i = 11 := step_elim hp p3 (all_cons (dead_elim dp5) (all_cons id all_nil))
      have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
      have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
        have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
        have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq19 all_nil))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have dp17 : ∀ i, p i ≠ 17 := sink_elim hp (all_cons dp4 (all_cons dp18 all_nil))
      have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons (dead_elim dp5) (all_cons id (all_cons (dead_elim dp18) all_nil)))
      have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
      have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
      have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
      have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
        have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p10 : ∃ i, p i = 10 := step_elim hp p2 (all_cons (dead_elim dp3) (all_cons id all_nil))
    have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
    have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
      have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
      have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
      have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq19 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq5 (all_cons dq12 (all_cons dq18 all_nil)))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons (dead_elim dp3) (all_cons id (all_cons (dead_elim dp17) all_nil)))
    have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
    have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
      have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
      have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq19 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have dp5 : ∀ i, p i ≠ 5 := not_in fun p5 => by
      have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dp6 : ∀ i, p i ≠ 6 := not_in fun p6 => by
        have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
        have q7 : ∃ j, q j = 7 := step_elim hq q4 (all_cons (dead_elim dq0) (all_cons (dead_elim dq2) (all_cons (dead_elim dq3) (all_cons (dead_elim dq5) (all_cons (dead_elim dq6) (all_cons id (all_cons (dead_elim dq8) all_nil)))))))
        have dp7 : ∀ i, p i ≠ 7 := disj_q hdisj q7
        have p13 : ∃ i, p i = 13 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons id all_nil))
        have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
        have q14 : ∃ j, q j = 14 := step_elim hq q7 (all_cons (dead_elim dq8) (all_cons id all_nil))
        have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
        have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
          have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
          have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
          have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
          have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
          have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
          have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
          exact dead_elim dq15 q15
        have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp4 (all_cons dp20 all_nil))
        have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
        have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        exact dead_elim dq15 q15
      have p12 : ∃ i, p i = 12 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
      have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
      have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
      have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
      have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
        have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons (dead_elim dp5) (all_cons id (all_cons (dead_elim dp18) all_nil)))
    have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
    have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
    have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
    have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
      have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
    have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
    have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
    have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
    have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
    exact dead_elim dq4 q4
  have p10 : ∃ i, p i = 10 := step_elim hp p0 (all_cons (dead_elim dp2) (all_cons (dead_elim dp9) (all_cons id all_nil)))
  have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
  have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
    have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
    have p18 : ∃ i, p i = 18 := step_elim hp p17 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
    have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
    have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
    have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
    have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
    have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
    have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
    have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq19 all_nil))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq5 (all_cons dq12 (all_cons dq18 all_nil)))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
    exact dead_elim dq4 q4
  have dp3 : ∀ i, p i ≠ 3 := not_in fun p3 => by
    have dq3 : ∀ j, q j ≠ 3 := disj_p hdisj p3
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
    have dp5 : ∀ i, p i ≠ 5 := not_in fun p5 => by
      have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
      have dp6 : ∀ i, p i ≠ 6 := not_in fun p6 => by
        have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
        have q7 : ∃ j, q j = 7 := step_elim hq q4 (all_cons (dead_elim dq0) (all_cons (dead_elim dq2) (all_cons (dead_elim dq3) (all_cons (dead_elim dq5) (all_cons (dead_elim dq6) (all_cons id (all_cons (dead_elim dq8) all_nil)))))))
        have dp7 : ∀ i, p i ≠ 7 := disj_q hdisj q7
        have p13 : ∃ i, p i = 13 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons id all_nil))
        have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
        have q14 : ∃ j, q j = 14 := step_elim hq q7 (all_cons (dead_elim dq8) (all_cons id all_nil))
        have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
        have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
          have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
          have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
          have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
          have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
          have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
          have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
          have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
          exact dead_elim dq15 q15
        have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp4 (all_cons dp20 all_nil))
        have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp4 (all_cons dp19 all_nil))
        have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
        have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        exact dead_elim dq15 q15
      have p12 : ∃ i, p i = 12 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
      have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
      have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
        have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
        have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have dp18 : ∀ i, p i ≠ 18 := sink_elim hp (all_cons dp4 (all_cons dp19 all_nil))
      have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
      have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
      have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
        have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
        have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
        have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
        have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
        exact dead_elim dq4 q4
      have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p11 : ∃ i, p i = 11 := step_elim hp p3 (all_cons (dead_elim dp5) (all_cons id all_nil))
    have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
    have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
      have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
      have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq19 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons (dead_elim dp5) (all_cons id (all_cons (dead_elim dp18) all_nil)))
    have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
    have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
    have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
    have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
      have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
    have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
    have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
    have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
    have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
    exact dead_elim dq4 q4
  have p11 : ∃ i, p i = 11 := step_elim hp p10 (all_cons (dead_elim dp3) (all_cons id (all_cons (dead_elim dp17) all_nil)))
  have dq11 : ∀ j, q j ≠ 11 := disj_p hdisj p11
  have dp18 : ∀ i, p i ≠ 18 := not_in fun p18 => by
    have dq18 : ∀ j, q j ≠ 18 := disj_p hdisj p18
    have p19 : ∃ i, p i = 19 := step_elim hp p18 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
    have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
    have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
    have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
    have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
    have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
    have dq12 : ∀ j, q j ≠ 12 := sink_elim hq (all_cons dq13 (all_cons dq19 all_nil))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
    exact dead_elim dq4 q4
  have dp5 : ∀ i, p i ≠ 5 := not_in fun p5 => by
    have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
    have dp6 : ∀ i, p i ≠ 6 := not_in fun p6 => by
      have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
      have q7 : ∃ j, q j = 7 := step_elim hq q4 (all_cons (dead_elim dq0) (all_cons (dead_elim dq2) (all_cons (dead_elim dq3) (all_cons (dead_elim dq5) (all_cons (dead_elim dq6) (all_cons id (all_cons (dead_elim dq8) all_nil)))))))
      have dp7 : ∀ i, p i ≠ 7 := disj_q hdisj q7
      have p13 : ∃ i, p i = 13 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons id all_nil))
      have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
      have q14 : ∃ j, q j = 14 := step_elim hq q7 (all_cons (dead_elim dq8) (all_cons id all_nil))
      have dp14 : ∀ i, p i ≠ 14 := disj_q hdisj q14
      have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
        have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
        have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
        have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
        have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
        have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
        have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
        have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
        exact dead_elim dq15 q15
      have dp19 : ∀ i, p i ≠ 19 := sink_elim hp (all_cons dp4 (all_cons dp20 all_nil))
      have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have q15 : ∃ j, q j = 15 := step_elim hq q14 (all_cons id (all_cons (dead_elim dq21) all_nil))
      have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      exact dead_elim dq15 q15
    have p12 : ∃ i, p i = 12 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
    have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
    have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
      have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
      have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
    have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
    have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
      have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
      have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
      have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
      have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
      have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
      have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
      exact dead_elim dq4 q4
    have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
    have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
    have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
    have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
    have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
    exact dead_elim dq4 q4
  have p12 : ∃ i, p i = 12 := step_elim hp p11 (all_cons (dead_elim dp5) (all_cons id (all_cons (dead_elim dp18) all_nil)))
  have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
  have dp19 : ∀ i, p i ≠ 19 := not_in fun p19 => by
    have dq19 : ∀ j, q j ≠ 19 := disj_p hdisj p19
    have p20 : ∃ i, p i = 20 := step_elim hp p19 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
    have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
    have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
    have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
    have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq14 (all_cons dq20 (all_cons dq21 all_nil)))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
    exact dead_elim dq4 q4
  have p13 : ∃ i, p i = 13 := step_elim hp p12 (all_cons id (all_cons (dead_elim dp19) all_nil))
  have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
  have dp14 : ∀ i, p i ≠ 14 := not_in fun p14 => by
    have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
    exact dead_elim dq4 q4
  have dp20 : ∀ i, p i ≠ 20 := not_in fun p20 => by
    have dq20 : ∀ j, q j ≠ 20 := disj_p hdisj p20
    have p21 : ∃ i, p i = 21 := step_elim hp p20 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
    have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
    have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
    have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
    have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
    have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
    have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
    exact dead_elim dq4 q4
  have p21 : ∃ i, p i = 21 := step_elim hp p13 (all_cons (dead_elim dp14) (all_cons (dead_elim dp20) (all_cons id all_nil)))
  have dq21 : ∀ j, q j ≠ 21 := disj_p hdisj p21
  have p22 : ∃ i, p i = 22 := step_elim hp p21 (all_cons (dead_elim dp4) (all_cons id all_nil))
  have dq22 : ∀ j, q j ≠ 22 := disj_p hdisj p22
  have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq1 (all_cons dq22 all_nil))
  have dq14 : ∀ j, q j ≠ 14 := sink_elim hq (all_cons dq15 (all_cons dq21 all_nil))
  have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq14 all_nil))
  have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq13 all_nil))
  have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq12 all_nil))
  have dq3 : ∀ j, q j ≠ 3 := sink_elim hq (all_cons dq5 (all_cons dq11 all_nil))
  have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq10 all_nil))
  have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq0 (all_cons dq2 (all_cons dq3 (all_cons dq5 (all_cons dq6 (all_cons dq7 (all_cons dq8 all_nil)))))))
  exact dead_elim dq4 q4
