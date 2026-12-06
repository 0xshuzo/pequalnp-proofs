import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26789 :
  let N : List (List ℕ) := [[1, 3], [3, 4, 5, 6], [1, 3], [1, 5], [0, 1, 2, 3, 5, 6], [1, 4], [3, 4, 5]]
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
  have dp1 : ∀ i, p i ≠ 1 := not_in fun p1 => by
    have dq1 : ∀ j, q j ≠ 1 := disj_p hdisj p1
    have q3 : ∃ j, q j = 3 := step_elim hq q2 (all_cons (dead_elim dq1) (all_cons id all_nil))
    have dp3 : ∀ i, p i ≠ 3 := disj_q hdisj q3
    have q5 : ∃ j, q j = 5 := step_elim hq q3 (all_cons (dead_elim dq1) (all_cons id all_nil))
    have dp5 : ∀ i, p i ≠ 5 := disj_q hdisj q5
    have q4 : ∃ j, q j = 4 := step_elim hq q5 (all_cons (dead_elim dq1) (all_cons id all_nil))
    have dp4 : ∀ i, p i ≠ 4 := disj_q hdisj q4
    have dp6 : ∀ i, p i ≠ 6 := sink_elim hp (all_cons dp3 (all_cons dp4 (all_cons dp5 all_nil)))
    have dp1 : ∀ i, p i ≠ 1 := sink_elim hp (all_cons dp3 (all_cons dp4 (all_cons dp5 (all_cons dp6 all_nil))))
    exact dead_elim dp1 p1
  have p3 : ∃ i, p i = 3 := step_elim hp p0 (all_cons (dead_elim dp1) (all_cons id all_nil))
  have dq3 : ∀ j, q j ≠ 3 := disj_p hdisj p3
  have q1 : ∃ j, q j = 1 := step_elim hq q2 (all_cons id (all_cons (dead_elim dq3) all_nil))
  have p5 : ∃ i, p i = 5 := step_elim hp p3 (all_cons (dead_elim dp1) (all_cons id all_nil))
  have dq5 : ∀ j, q j ≠ 5 := disj_p hdisj p5
  have p4 : ∃ i, p i = 4 := step_elim hp p5 (all_cons (dead_elim dp1) (all_cons id all_nil))
  have dq4 : ∀ j, q j ≠ 4 := disj_p hdisj p4
  have q6 : ∃ j, q j = 6 := step_elim hq q1 (all_cons (dead_elim dq3) (all_cons (dead_elim dq4) (all_cons (dead_elim dq5) (all_cons id all_nil))))
  have dp6 : ∀ i, p i ≠ 6 := disj_q hdisj q6
  have dq6 : ∀ j, q j ≠ 6 := sink_elim hq (all_cons dq3 (all_cons dq4 (all_cons dq5 all_nil)))
  exact dead_elim dq6 q6
