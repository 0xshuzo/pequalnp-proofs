import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28293 : (
  let N : List (List ℕ) := [[3, 4], [9, 10], [14, 15], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 2, 8], [1, 2], [2, 10, 11], [0, 11, 12], [2, 12, 13], [0, 2, 13], [0, 2], [0, 15, 16], [1, 16, 17], [0, 17, 18], [0, 1, 18], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hne⟩
  have closed : ∀ X : ℕ → Prop, (∀ v, X v → ∃ w, w ∈ N.getD v [] ∧ X w) →
      (X 0 → X 1 ∨ X 2) ∧ (X 1 → X 0 ∨ X 2) ∧ (X 2 → X 0 ∨ X 1) ∧ (X 4 → X 1 ∨ X 2) ∧ (X 14 → X 0 ∨ X 1) := by
    intro X hX
    have s0 : X 0 → X 3 ∨ X 4 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 0 hv
      have hw' : w ∈ ([3, 4] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [hXw]
    have s1 : X 1 → X 9 ∨ X 10 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 1 hv
      have hw' : w ∈ ([9, 10] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [hXw]
    have s2 : X 2 → X 14 ∨ X 15 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 2 hv
      have hw' : w ∈ ([14, 15] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [hXw]
    have s3 : X 3 → X 1 ∨ X 4 ∨ X 5 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 3 hv
      have hw' : w ∈ ([1, 4, 5] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s4 : X 4 → X 2 ∨ X 5 ∨ X 6 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 4 hv
      have hw' : w ∈ ([2, 5, 6] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s5 : X 5 → X 1 ∨ X 6 ∨ X 7 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 5 hv
      have hw' : w ∈ ([1, 6, 7] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s6 : X 6 → X 2 ∨ X 7 ∨ X 8 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 6 hv
      have hw' : w ∈ ([2, 7, 8] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s7 : X 7 → X 1 ∨ X 2 ∨ X 8 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 7 hv
      have hw' : w ∈ ([1, 2, 8] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s8 : X 8 → X 1 ∨ X 2 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 8 hv
      have hw' : w ∈ ([1, 2] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [hXw]
    have s9 : X 9 → X 2 ∨ X 10 ∨ X 11 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 9 hv
      have hw' : w ∈ ([2, 10, 11] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s10 : X 10 → X 0 ∨ X 11 ∨ X 12 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 10 hv
      have hw' : w ∈ ([0, 11, 12] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s11 : X 11 → X 2 ∨ X 12 ∨ X 13 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 11 hv
      have hw' : w ∈ ([2, 12, 13] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s12 : X 12 → X 0 ∨ X 2 ∨ X 13 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 12 hv
      have hw' : w ∈ ([0, 2, 13] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s13 : X 13 → X 0 ∨ X 2 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 13 hv
      have hw' : w ∈ ([0, 2] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [hXw]
    have s14 : X 14 → X 0 ∨ X 15 ∨ X 16 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 14 hv
      have hw' : w ∈ ([0, 15, 16] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s15 : X 15 → X 1 ∨ X 16 ∨ X 17 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 15 hv
      have hw' : w ∈ ([1, 16, 17] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s16 : X 16 → X 0 ∨ X 17 ∨ X 18 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 16 hv
      have hw' : w ∈ ([0, 17, 18] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s17 : X 17 → X 0 ∨ X 1 ∨ X 18 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 17 hv
      have hw' : w ∈ ([0, 1, 18] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> simp [hXw]
    have s18 : X 18 → X 0 ∨ X 1 := by
      intro hv
      obtain ⟨w, hw, hXw⟩ := hX 18 hv
      have hw' : w ∈ ([0, 1] : List ℕ) := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [hXw]
    have e8 : X 8 → X 1 ∨ X 2 := by
      intro hv
      rcases s8 hv with h1 | h1
      · simp [h1]
      · simp [h1]
    have e7 : X 7 → X 1 ∨ X 2 := by
      intro hv
      rcases s7 hv with h1 | h1 | h1
      · simp [h1]
      · simp [h1]
      · rcases e8 h1 with h2 | h2 <;> simp [h2]
    have e6 : X 6 → X 1 ∨ X 2 := by
      intro hv
      rcases s6 hv with h1 | h1 | h1
      · simp [h1]
      · rcases e7 h1 with h2 | h2 <;> simp [h2]
      · rcases e8 h1 with h2 | h2 <;> simp [h2]
    have e5 : X 5 → X 1 ∨ X 2 := by
      intro hv
      rcases s5 hv with h1 | h1 | h1
      · simp [h1]
      · rcases e6 h1 with h2 | h2 <;> simp [h2]
      · rcases e7 h1 with h2 | h2 <;> simp [h2]
    have e4 : X 4 → X 1 ∨ X 2 := by
      intro hv
      rcases s4 hv with h1 | h1 | h1
      · simp [h1]
      · rcases e5 h1 with h2 | h2 <;> simp [h2]
      · rcases e6 h1 with h2 | h2 <;> simp [h2]
    have e3 : X 3 → X 1 ∨ X 2 := by
      intro hv
      rcases s3 hv with h1 | h1 | h1
      · simp [h1]
      · rcases e4 h1 with h2 | h2 <;> simp [h2]
      · rcases e5 h1 with h2 | h2 <;> simp [h2]
    have e0 : X 0 → X 1 ∨ X 2 := by
      intro hv
      rcases s0 hv with h1 | h1
      · rcases e3 h1 with h2 | h2 <;> simp [h2]
      · rcases e4 h1 with h2 | h2 <;> simp [h2]
    have e13 : X 13 → X 0 ∨ X 2 := by
      intro hv
      rcases s13 hv with h1 | h1
      · simp [h1]
      · simp [h1]
    have e12 : X 12 → X 0 ∨ X 2 := by
      intro hv
      rcases s12 hv with h1 | h1 | h1
      · simp [h1]
      · simp [h1]
      · rcases e13 h1 with h2 | h2 <;> simp [h2]
    have e11 : X 11 → X 0 ∨ X 2 := by
      intro hv
      rcases s11 hv with h1 | h1 | h1
      · simp [h1]
      · rcases e12 h1 with h2 | h2 <;> simp [h2]
      · rcases e13 h1 with h2 | h2 <;> simp [h2]
    have e10 : X 10 → X 0 ∨ X 2 := by
      intro hv
      rcases s10 hv with h1 | h1 | h1
      · simp [h1]
      · rcases e11 h1 with h2 | h2 <;> simp [h2]
      · rcases e12 h1 with h2 | h2 <;> simp [h2]
    have e9 : X 9 → X 0 ∨ X 2 := by
      intro hv
      rcases s9 hv with h1 | h1 | h1
      · simp [h1]
      · rcases e10 h1 with h2 | h2 <;> simp [h2]
      · rcases e11 h1 with h2 | h2 <;> simp [h2]
    have e1 : X 1 → X 0 ∨ X 2 := by
      intro hv
      rcases s1 hv with h1 | h1
      · rcases e9 h1 with h2 | h2 <;> simp [h2]
      · rcases e10 h1 with h2 | h2 <;> simp [h2]
    have e18 : X 18 → X 0 ∨ X 1 := by
      intro hv
      rcases s18 hv with h1 | h1
      · simp [h1]
      · simp [h1]
    have e17 : X 17 → X 0 ∨ X 1 := by
      intro hv
      rcases s17 hv with h1 | h1 | h1
      · simp [h1]
      · simp [h1]
      · rcases e18 h1 with h2 | h2 <;> simp [h2]
    have e16 : X 16 → X 0 ∨ X 1 := by
      intro hv
      rcases s16 hv with h1 | h1 | h1
      · simp [h1]
      · rcases e17 h1 with h2 | h2 <;> simp [h2]
      · rcases e18 h1 with h2 | h2 <;> simp [h2]
    have e15 : X 15 → X 0 ∨ X 1 := by
      intro hv
      rcases s15 hv with h1 | h1 | h1
      · simp [h1]
      · rcases e16 h1 with h2 | h2 <;> simp [h2]
      · rcases e17 h1 with h2 | h2 <;> simp [h2]
    have e14 : X 14 → X 0 ∨ X 1 := by
      intro hv
      rcases s14 hv with h1 | h1 | h1
      · simp [h1]
      · rcases e15 h1 with h2 | h2 <;> simp [h2]
      · rcases e16 h1 with h2 | h2 <;> simp [h2]
    have e2 : X 2 → X 0 ∨ X 1 := by
      intro hv
      rcases s2 hv with h1 | h1
      · rcases e14 h1 with h2 | h2 <;> simp [h2]
      · rcases e15 h1 with h2 | h2 <;> simp [h2]
    exact ⟨e0, e1, e2, e4, e14⟩
  have cP := closed (fun v => ∃ i, p i = v) (by
    rintro v ⟨i, hi⟩
    refine ⟨p (i + 1), ?_, i + 1, rfl⟩
    have h3 := (hstep i).1
    rw [hi] at h3
    exact h3)
  have stP : ∃ i, p i = 4 := ⟨0, hp0⟩
  have cQ := closed (fun v => ∃ i, q i = v) (by
    rintro v ⟨i, hi⟩
    refine ⟨q (i + 1), ?_, i + 1, rfl⟩
    have h3 := (hstep i).2
    rw [hi] at h3
    exact h3)
  have stQ : ∃ i, q i = 14 := ⟨0, hq0⟩
  have d0 : (∃ i, p i = 0) → (∃ j, q j = 0) → False := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    exact hne i j (hi.trans hj.symm)
  have d1 : (∃ i, p i = 1) → (∃ j, q j = 1) → False := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    exact hne i j (hi.trans hj.symm)
  have d2 : (∃ i, p i = 2) → (∃ j, q j = 2) → False := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    exact hne i j (hi.trans hj.symm)
  obtain ⟨a0, a1, a2, a4, a14⟩ := cP
  obtain ⟨b0, b1, b2, b4, b14⟩ := cQ
  have fP := a4 stP
  have fQ := b14 stQ
  clear closed hstep hne hp0 hq0 stP stQ
  rcases fP with xP1 | xP2
  · skip
    rcases fQ with xQ0 | xQ1
    · skip
      rcases a1 xP1 with xP0 | xP2
      · skip
        exact d0 xP0 xQ0
      · skip
        rcases b0 xQ0 with xQ1 | xQ2
        · skip
          exact d1 xP1 xQ1
        · skip
          exact d2 xP2 xQ2
    · skip
      exact d1 xP1 xQ1
  · skip
    rcases fQ with xQ0 | xQ1
    · skip
      rcases a2 xP2 with xP0 | xP1
      · skip
        exact d0 xP0 xQ0
      · skip
        rcases b0 xQ0 with xQ1 | xQ2
        · skip
          exact d1 xP1 xQ1
        · skip
          exact d2 xP2 xQ2
    · skip
      rcases a2 xP2 with xP0 | xP1
      · skip
        rcases b1 xQ1 with xQ0 | xQ2
        · skip
          exact d0 xP0 xQ0
        · skip
          exact d2 xP2 xQ2
      · skip
        exact d1 xP1 xQ1
