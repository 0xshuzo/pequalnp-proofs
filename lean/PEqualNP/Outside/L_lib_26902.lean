import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26902 : (
  let N : List (List ℕ) := [[1, 2], [2, 3], [1, 3], [0, 1, 2, 4, 5, 6], [0, 1, 2, 3, 5, 7], [1, 2], [1, 2, 5], [0, 5, 6]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  have key :
      ∀ s1 : Bool,
      ∀ s2 : Bool,
      (true = true → s1 = true ∨ s2 = true) →
      ∀ s3 : Bool,
      (s1 = true → s2 = true ∨ s3 = true) →
      (s2 = true → s1 = true ∨ s3 = true) →
      ∀ s4 : Bool,
      ∀ s5 : Bool,
      (s5 = true → s1 = true ∨ s2 = true) →
      ¬ (s5 = true ∧ true = true) →
      ∀ s6 : Bool,
      (s3 = true → true = true ∨ s1 = true ∨ s2 = true ∨ s4 = true ∨ s5 = true ∨ s6 = true) →
      (s6 = true → s1 = true ∨ s2 = true ∨ s5 = true) →
      ∀ s7 : Bool,
      (s4 = true → true = true ∨ s1 = true ∨ s2 = true ∨ s3 = true ∨ s5 = true ∨ s7 = true) →
      (s7 = true → true = true ∨ s5 = true ∨ s6 = true) →
      ∀ t0 : Bool,
      ¬ (true = true ∧ t0 = true) →
      ∀ t1 : Bool,
      ¬ (s1 = true ∧ t1 = true) →
      ∀ t2 : Bool,
      (t0 = true → t1 = true ∨ t2 = true) →
      (true = true → t1 = true ∨ t2 = true) →
      ¬ (s2 = true ∧ t2 = true) →
      ∀ t3 : Bool,
      (t1 = true → t2 = true ∨ t3 = true) →
      (t2 = true → t1 = true ∨ t3 = true) →
      ¬ (s3 = true ∧ t3 = true) →
      ∀ t4 : Bool,
      ¬ (s4 = true ∧ t4 = true) →
      ∀ t6 : Bool,
      (t3 = true → t0 = true ∨ t1 = true ∨ t2 = true ∨ t4 = true ∨ true = true ∨ t6 = true) →
      (t6 = true → t1 = true ∨ t2 = true ∨ true = true) →
      ¬ (s6 = true ∧ t6 = true) →
      ∀ t7 : Bool,
      (t4 = true → t0 = true ∨ t1 = true ∨ t2 = true ∨ t3 = true ∨ true = true ∨ t7 = true) →
      (t7 = true → t0 = true ∨ true = true ∨ t6 = true) →
      ¬ (s7 = true ∧ t7 = true) →
      False := by
    set_option synthInstance.maxSize 1000000 in set_option synthInstance.maxHeartbeats 2000000 in set_option maxRecDepth 100000 in decide +kernel
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  classical

  let sf : ℕ → Bool := fun v => decide (∃ i, p i = v)
  let tf : ℕ → Bool := fun v => decide (∃ j, q j = v)
  have hs : ∀ v, sf v = true → ∃ w ∈ N.getD v [], sf w = true := by
    intro v hv
    simp only [sf, decide_eq_true_eq] at hv ⊢
    obtain ⟨i, rfl⟩ := hv
    exact ⟨p (i + 1), (hstep i).1, i + 1, rfl⟩
  have ht : ∀ v, tf v = true → ∃ w ∈ N.getD v [], tf w = true := by
    intro v hv
    simp only [tf, decide_eq_true_eq] at hv ⊢
    obtain ⟨j, rfl⟩ := hv
    exact ⟨q (j + 1), (hstep j).2, j + 1, rfl⟩
  have hst : ∀ v, ¬ (sf v = true ∧ tf v = true) := by
    rintro v ⟨h1, h2⟩
    simp only [sf, tf, decide_eq_true_eq] at h1 h2
    obtain ⟨i, rfl⟩ := h1
    obtain ⟨j, hj⟩ := h2
    exact hdis i j hj.symm
  have hs0 : sf 0 = true := by simp only [sf, decide_eq_true_eq]; exact ⟨0, hp0⟩
  have ht0 : tf 5 = true := by simp only [tf, decide_eq_true_eq]; exact ⟨0, hq0⟩
  have cs0 : sf 0 = true → sf 1 = true ∨ sf 2 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := hs 0 h
    rw [show N.getD 0 [] = [1, 2] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> simp [hw']
  have cs1 : sf 1 = true → sf 2 = true ∨ sf 3 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := hs 1 h
    rw [show N.getD 1 [] = [2, 3] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> simp [hw']
  have cs2 : sf 2 = true → sf 1 = true ∨ sf 3 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := hs 2 h
    rw [show N.getD 2 [] = [1, 3] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> simp [hw']
  have cs3 : sf 3 = true → sf 0 = true ∨ sf 1 = true ∨ sf 2 = true ∨ sf 4 = true ∨ sf 5 = true ∨ sf 6 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := hs 3 h
    rw [show N.getD 3 [] = [0, 1, 2, 4, 5, 6] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hw']
  have cs4 : sf 4 = true → sf 0 = true ∨ sf 1 = true ∨ sf 2 = true ∨ sf 3 = true ∨ sf 5 = true ∨ sf 7 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := hs 4 h
    rw [show N.getD 4 [] = [0, 1, 2, 3, 5, 7] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hw']
  have cs5 : sf 5 = true → sf 1 = true ∨ sf 2 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := hs 5 h
    rw [show N.getD 5 [] = [1, 2] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> simp [hw']
  have cs6 : sf 6 = true → sf 1 = true ∨ sf 2 = true ∨ sf 5 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := hs 6 h
    rw [show N.getD 6 [] = [1, 2, 5] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [hw']
  have cs7 : sf 7 = true → sf 0 = true ∨ sf 5 = true ∨ sf 6 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := hs 7 h
    rw [show N.getD 7 [] = [0, 5, 6] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [hw']
  have ct0 : tf 0 = true → tf 1 = true ∨ tf 2 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := ht 0 h
    rw [show N.getD 0 [] = [1, 2] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> simp [hw']
  have ct1 : tf 1 = true → tf 2 = true ∨ tf 3 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := ht 1 h
    rw [show N.getD 1 [] = [2, 3] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> simp [hw']
  have ct2 : tf 2 = true → tf 1 = true ∨ tf 3 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := ht 2 h
    rw [show N.getD 2 [] = [1, 3] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> simp [hw']
  have ct3 : tf 3 = true → tf 0 = true ∨ tf 1 = true ∨ tf 2 = true ∨ tf 4 = true ∨ tf 5 = true ∨ tf 6 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := ht 3 h
    rw [show N.getD 3 [] = [0, 1, 2, 4, 5, 6] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hw']
  have ct4 : tf 4 = true → tf 0 = true ∨ tf 1 = true ∨ tf 2 = true ∨ tf 3 = true ∨ tf 5 = true ∨ tf 7 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := ht 4 h
    rw [show N.getD 4 [] = [0, 1, 2, 3, 5, 7] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hw']
  have ct5 : tf 5 = true → tf 1 = true ∨ tf 2 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := ht 5 h
    rw [show N.getD 5 [] = [1, 2] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> simp [hw']
  have ct6 : tf 6 = true → tf 1 = true ∨ tf 2 = true ∨ tf 5 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := ht 6 h
    rw [show N.getD 6 [] = [1, 2, 5] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [hw']
  have ct7 : tf 7 = true → tf 0 = true ∨ tf 5 = true ∨ tf 6 = true := by
    intro h
    obtain ⟨w, hw, hw'⟩ := ht 7 h
    rw [show N.getD 7 [] = [0, 5, 6] from rfl] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [hw']
  have hst' := fun v => hst v
  exact key (sf 1) (sf 2) (by simpa [hs0, ht0] using cs0) (sf 3) cs1 cs2 (sf 4) (sf 5) cs5 (by simpa [hs0, ht0] using hst 5) (sf 6) (by simpa [hs0, ht0] using cs3) cs6 (sf 7) (by simpa [hs0, ht0] using cs4) (by simpa [hs0, ht0] using cs7) (tf 0) (by simpa [hs0, ht0] using hst 0) (tf 1) (hst 1) (tf 2) ct0 (by simpa [hs0, ht0] using ct5) (hst 2) (tf 3) ct1 ct2 (hst 3) (tf 4) (hst 4) (tf 6) (by simpa [hs0, ht0] using ct3) (by simpa [hs0, ht0] using ct6) (hst 6) (tf 7) (by simpa [hs0, ht0] using ct4) (by simpa [hs0, ht0] using ct7) (hst 7)
