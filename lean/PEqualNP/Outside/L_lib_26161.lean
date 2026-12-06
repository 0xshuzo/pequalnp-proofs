import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26161 : (
  let N : List (List ℕ) := [[2, 4], [2, 3], [3, 4], [5, 0], [5, 1], [0, 1]]
  (¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) ∧
  (∀ x : ℕ, ((x ≠ 0 → ∃ p : ℕ → ℕ, p 0 = 0 ∧ (∀ i : ℕ, p (i + 1) ∈ N.getD (p i) []) ∧ (∀ i : ℕ, (p i ≠ 1 ∧ p i ≠ x))) ∧
              (x ≠ 1 → ∃ q : ℕ → ℕ, q 0 = 1 ∧ (∀ i : ℕ, q (i + 1) ∈ N.getD (q i) []) ∧ (∀ i : ℕ, (q i ≠ 0 ∧ q i ≠ x)))))
  ) := by
  intro N
  refine ⟨?_, ?_⟩
  · rintro ⟨p, q, hp0, hq0, hstep, hne⟩
    obtain ⟨a0, b0⟩ := hstep 0
    obtain ⟨a1, b1⟩ := hstep 1
    obtain ⟨a2, b2⟩ := hstep 2
    have n01 := hne 0 1; have n02 := hne 0 2; have n03 := hne 0 3
    have n10 := hne 1 0; have n11 := hne 1 1; have n12 := hne 1 2; have n13 := hne 1 3
    have n20 := hne 2 0; have n21 := hne 2 1; have n22 := hne 2 2; have n23 := hne 2 3
    have n30 := hne 3 0; have n31 := hne 3 1; have n32 := hne 3 2; have n33 := hne 3 3
    clear hne hstep
    rw [hp0] at a0 n01 n02 n03
    rw [hq0] at b0 n10 n20 n30
    generalize p 1 = x1 at *
    generalize p 2 = x2 at *
    generalize p 3 = x3 at *
    generalize q 1 = y1 at *
    generalize q 2 = y2 at *
    generalize q 3 = y3 at *
    simp only [N, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
      or_false] at a0 b0
    rcases a0 with rfl | rfl <;> rcases b0 with rfl | rfl <;>
      simp only [N, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
        or_false] at a1 b1 <;>
      rcases a1 with rfl | rfl <;> rcases b1 with rfl | rfl <;>
      simp only [N, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
        or_false] at a2 b2 <;>
      rcases a2 with rfl | rfl <;> rcases b2 with rfl | rfl <;> omega
  · have key : ∀ a b c : ℕ, b ∈ N.getD a [] → c ∈ N.getD b [] → a ∈ N.getD c [] →
        ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p (i + 1) ∈ N.getD (p i) []) ∧
          ∀ i, p i = a ∨ p i = b ∨ p i = c := by
      intro a b c hab hbc hca
      refine ⟨fun i => if i % 3 = 0 then a else if i % 3 = 1 then b else c, by simp, ?_, ?_⟩
      · intro i
        rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h
        · have h' : (i + 1) % 3 = 1 := by omega
          simpa [h, h'] using hab
        · have h' : (i + 1) % 3 = 2 := by omega
          simpa [h, h'] using hbc
        · have h' : (i + 1) % 3 = 0 := by omega
          simpa [h, h'] using hca
      · intro i
        dsimp only
        split_ifs <;> simp
    intro x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · by_cases hx2 : x = 2 ∨ x = 3
      · obtain ⟨p, h0, hs, hv⟩ := key 0 4 5 (by simp [N]) (by simp [N]) (by simp [N])
        exact ⟨p, h0, hs, fun i => by rcases hv i with h | h | h <;> omega⟩
      · obtain ⟨p, h0, hs, hv⟩ := key 0 2 3 (by simp [N]) (by simp [N]) (by simp [N])
        exact ⟨p, h0, hs, fun i => by rcases hv i with h | h | h <;> omega⟩
    · by_cases hx2 : x = 2 ∨ x = 4
      · obtain ⟨p, h0, hs, hv⟩ := key 1 3 5 (by simp [N]) (by simp [N]) (by simp [N])
        exact ⟨p, h0, hs, fun i => by rcases hv i with h | h | h <;> omega⟩
      · obtain ⟨p, h0, hs, hv⟩ := key 1 2 4 (by simp [N]) (by simp [N]) (by simp [N])
        exact ⟨p, h0, hs, fun i => by rcases hv i with h | h | h <;> omega⟩
