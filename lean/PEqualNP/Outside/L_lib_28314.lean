import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28314 :
  let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [14, 15], [5, 6], [6, 7], [7, 8], [8, 9], [16, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5, 15], [4, 5], [9, 10, 17], [9, 10]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 15 ∧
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
  have p12 : ∃ i, p i = 12 := ⟨0, hp0⟩
  have q15 : ∃ j, q j = 15 := ⟨0, hq0⟩
  have dq12 : ∀ j, q j ≠ 12 := disj_p hdisj p12
  have dp15 : ∀ i, p i ≠ 15 := disj_q hdisj q15
  have dp1 : ∀ i, p i ≠ 1 := not_in fun p1 => by
    have dq1 : ∀ j, q j ≠ 1 := disj_p hdisj p1
    have dp2 : ∀ i, p i ≠ 2 := not_in fun p2 => by
      have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq12 all_nil)))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq11 (all_cons dq12 all_nil))
      have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
      have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq0 (all_cons dq10 all_nil))
      have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
      have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq9 (all_cons dq10 (all_cons dq17 all_nil)))
      have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq16 (all_cons dq17 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq9 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq8 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq7 all_nil))
      have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq6 all_nil))
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq4 (all_cons dq5 all_nil))
      exact dead_elim dq15 q15
    have p13 : ∃ i, p i = 13 := step_elim hp p1 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq13 : ∀ j, q j ≠ 13 := disj_p hdisj p13
    have p3 : ∃ i, p i = 3 := step_elim hp p13 (all_cons (dead_elim dp2) (all_cons id all_nil))
    have dq3 : ∀ j, q j ≠ 3 := disj_p hdisj p3
    have p14 : ∃ i, p i = 14 := step_elim hp p3 (all_cons id (all_cons (dead_elim dp15) all_nil))
    have dq14 : ∀ j, q j ≠ 14 := disj_p hdisj p14
    have dp4 : ∀ i, p i ≠ 4 := not_in fun p4 => by
      have dq4 : ∀ j, q j ≠ 4 := disj_p hdisj p4
      have dq2 : ∀ j, q j ≠ 2 := sink_elim hq (all_cons dq3 (all_cons dq4 all_nil))
      have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq12 all_nil)))
      have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq11 (all_cons dq12 all_nil))
      have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
      have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq0 (all_cons dq10 all_nil))
      have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
      have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq9 (all_cons dq10 (all_cons dq17 all_nil)))
      have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq16 (all_cons dq17 all_nil))
      have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq9 all_nil))
      have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq8 all_nil))
      have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq7 all_nil))
      have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq4 (all_cons dq5 all_nil))
      exact dead_elim dq15 q15
    have p5 : ∃ i, p i = 5 := step_elim hp p14 (all_cons (dead_elim dp4) (all_cons id (all_cons (dead_elim dp15) all_nil)))
    have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
    have q4 : ∃ j, q j = 4 := step_elim hq q15 (all_cons id (all_cons (dead_elim dq5) all_nil))
    have q6 : ∃ j, q j = 6 := step_elim hq q4 (all_cons (dead_elim dq5) (all_cons id all_nil))
    have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
    have p7 : ∃ i, p i = 7 := step_elim hp p5 (all_cons (dead_elim dp6) (all_cons id all_nil))
    have dq7 : ∀ j, q j ≠ 7 := disj_p hdisj p7
    have q8 : ∃ j, q j = 8 := step_elim hq q6 (all_cons (dead_elim dq7) (all_cons id all_nil))
    have dp8 : ∀ i, p i ≠ 8 := disj_q hdisj q8
    have p9 : ∃ i, p i = 9 := step_elim hp p7 (all_cons (dead_elim dp8) (all_cons id all_nil))
    have dq9 : ∀ j, q j ≠ 9 := disj_p hdisj p9
    have dp0 : ∀ i, p i ≠ 0 := not_in fun p0 => by
      have dq0 : ∀ j, q j ≠ 0 := disj_p hdisj p0
      have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
      have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
      have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq9 (all_cons dq10 (all_cons dq17 all_nil)))
      have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq16 (all_cons dq17 all_nil))
      exact dead_elim dq8 q8
    have p10 : ∃ i, p i = 10 := step_elim hp p9 (all_cons (dead_elim dp0) (all_cons id all_nil))
    have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
    have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
    have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq9 (all_cons dq10 (all_cons dq17 all_nil)))
    have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq16 (all_cons dq17 all_nil))
    exact dead_elim dq8 q8
  have p2 : ∃ i, p i = 2 := step_elim hp p12 (all_cons (dead_elim dp1) (all_cons id all_nil))
  have dq2 : ∀ j, q j ≠ 2 := disj_p hdisj p2
  have dp3 : ∀ i, p i ≠ 3 := not_in fun p3 => by
    have dq3 : ∀ j, q j ≠ 3 := disj_p hdisj p3
    have dq13 : ∀ j, q j ≠ 13 := sink_elim hq (all_cons dq2 (all_cons dq3 all_nil))
    have dq1 : ∀ j, q j ≠ 1 := sink_elim hq (all_cons dq2 (all_cons dq13 all_nil))
    have dq11 : ∀ j, q j ≠ 11 := sink_elim hq (all_cons dq1 (all_cons dq2 (all_cons dq12 all_nil)))
    have dq0 : ∀ j, q j ≠ 0 := sink_elim hq (all_cons dq11 (all_cons dq12 all_nil))
    have dq10 : ∀ j, q j ≠ 10 := sink_elim hq (all_cons dq0 (all_cons dq1 all_nil))
    have dq9 : ∀ j, q j ≠ 9 := sink_elim hq (all_cons dq0 (all_cons dq10 all_nil))
    have dq17 : ∀ j, q j ≠ 17 := sink_elim hq (all_cons dq9 (all_cons dq10 all_nil))
    have dq16 : ∀ j, q j ≠ 16 := sink_elim hq (all_cons dq9 (all_cons dq10 (all_cons dq17 all_nil)))
    have dq8 : ∀ j, q j ≠ 8 := sink_elim hq (all_cons dq16 (all_cons dq17 all_nil))
    have dq7 : ∀ j, q j ≠ 7 := sink_elim hq (all_cons dq8 (all_cons dq9 all_nil))
    have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq7 (all_cons dq8 all_nil))
    have dq5 : ∀ j, q j ≠ 5 := sink_elim hq (all_cons dq6 (all_cons dq7 all_nil))
    have dq4 : ∀ j, q j ≠ 4 := sink_elim hq (all_cons dq5 (all_cons dq6 all_nil))
    have dq15 : ∀ j, q j ≠ 15 := sink_elim hq (all_cons dq4 (all_cons dq5 all_nil))
    exact dead_elim dq15 q15
  have p4 : ∃ i, p i = 4 := step_elim hp p2 (all_cons (dead_elim dp3) (all_cons id all_nil))
  have dq4 : ∀ j, q j ≠ 4 := disj_p hdisj p4
  have q5 : ∃ j, q j = 5 := step_elim hq q15 (all_cons (dead_elim dq4) (all_cons id all_nil))
  have dp5 : ∀ i, p i ≠ 5 := disj_q hdisj q5
  have p6 : ∃ i, p i = 6 := step_elim hp p4 (all_cons (dead_elim dp5) (all_cons id all_nil))
  have dq6 : ∀ j, q j ≠ 6 := disj_p hdisj p6
  have q7 : ∃ j, q j = 7 := step_elim hq q5 (all_cons (dead_elim dq6) (all_cons id all_nil))
  have dp7 : ∀ i, p i ≠ 7 := disj_q hdisj q7
  have p8 : ∃ i, p i = 8 := step_elim hp p6 (all_cons (dead_elim dp7) (all_cons id all_nil))
  have dq8 : ∀ j, q j ≠ 8 := disj_p hdisj p8
  have q9 : ∃ j, q j = 9 := step_elim hq q7 (all_cons (dead_elim dq8) (all_cons id all_nil))
  have dp9 : ∀ i, p i ≠ 9 := disj_q hdisj q9
  have dp17 : ∀ i, p i ≠ 17 := not_in fun p17 => by
    have dq17 : ∀ j, q j ≠ 17 := disj_p hdisj p17
    have p10 : ∃ i, p i = 10 := step_elim hp p17 (all_cons (dead_elim dp9) (all_cons id all_nil))
    have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
    have q0 : ∃ j, q j = 0 := step_elim hq q9 (all_cons id (all_cons (dead_elim dq10) all_nil))
    have dp0 : ∀ i, p i ≠ 0 := disj_q hdisj q0
    have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
    exact dead_elim dp10 p10
  have p16 : ∃ i, p i = 16 := step_elim hp p8 (all_cons id (all_cons (dead_elim dp17) all_nil))
  have dq16 : ∀ j, q j ≠ 16 := disj_p hdisj p16
  have p10 : ∃ i, p i = 10 := step_elim hp p16 (all_cons (dead_elim dp9) (all_cons id (all_cons (dead_elim dp17) all_nil)))
  have dq10 : ∀ j, q j ≠ 10 := disj_p hdisj p10
  have q0 : ∃ j, q j = 0 := step_elim hq q9 (all_cons id (all_cons (dead_elim dq10) all_nil))
  have dp0 : ∀ i, p i ≠ 0 := disj_q hdisj q0
  have dp10 : ∀ i, p i ≠ 10 := sink_elim hp (all_cons dp0 (all_cons dp1 all_nil))
  exact dead_elim dp10 p10
