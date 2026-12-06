import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28934 : (
  let N : List (List ℕ) := [[1, 5], [3, 9], [0, 4], [0, 2], [1, 6], [1, 7], [0, 1], [3, 8], [1, 3], [0, 3]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have ex : ∀ v, v < 10 → ∃ w ∈ M.getD v [], w ∉ N.getD v [] := by
    intro v hv
    by_contra h
    push_neg at h
    have h1 : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
      intro x hx
      simp only [List.mem_toFinset] at hx ⊢
      exact h x hx
    have h2 := Finset.card_le_card h1
    have h3 := (hM v hv).2.2
    have h4 : (N.getD v []).toFinset.card ≤ 2 := by
      interval_cases v <;> simp [N]
    omega
  have fin : ∀ (S T : List ℕ) (A B : List ℕ), 3 ∈ A → 5 ∈ B →
      (∀ v ∈ A, S.getD v 0 ∈ A) → (∀ v ∈ B, T.getD v 0 ∈ B) →
      (∀ v ∈ A, S.getD v 0 ∈ M.getD v []) → (∀ v ∈ B, T.getD v 0 ∈ M.getD v []) →
      (∀ x ∈ A, x ∉ B) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro S T A B h3 h5 hA hB hmA hmB hd
    have iA : ∀ i, (fun x => S.getD x 0)^[i] 3 ∈ A := by
      intro i; induction i with
      | zero => exact h3
      | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
    have iB : ∀ i, (fun x => T.getD x 0)^[i] 5 ∈ B := by
      intro i; induction i with
      | zero => exact h5
      | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
    refine ⟨fun i => (fun x => S.getD x 0)^[i] 3, fun i => (fun x => T.getD x 0)^[i] 5, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [Function.iterate_succ_apply']
      exact ⟨hmA _ (iA i), hmB _ (iB i)⟩
    · intro i j h
      apply hd _ (iA i)
      simp only at h
      rw [h]
      exact iB j
  have a01 : 1 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 1 (by simp [N])
  have a05 : 5 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 5 (by simp [N])
  have a13 : 3 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 3 (by simp [N])
  have a19 : 9 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 9 (by simp [N])
  have a20 : 0 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 0 (by simp [N])
  have a24 : 4 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 4 (by simp [N])
  have a30 : 0 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 0 (by simp [N])
  have a32 : 2 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 2 (by simp [N])
  have a41 : 1 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 1 (by simp [N])
  have a46 : 6 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 6 (by simp [N])
  have a51 : 1 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 1 (by simp [N])
  have a57 : 7 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 7 (by simp [N])
  have a60 : 0 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 0 (by simp [N])
  have a61 : 1 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 1 (by simp [N])
  have a73 : 3 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 3 (by simp [N])
  have a78 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have a81 : 1 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 1 (by simp [N])
  have a83 : 3 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 3 (by simp [N])
  have a90 : 0 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 0 (by simp [N])
  have a93 : 3 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 3 (by simp [N])
  obtain ⟨w, hw1, hwN⟩ := ex 0 (by norm_num)
  obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw1
  interval_cases w
  · exact absurd rfl hne
  · simp [N] at hwN
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 6 (by norm_num)
    obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw2
    interval_cases w
    · simp [N] at hwN
    · simp [N] at hwN
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 2, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 3, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 4, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · simp [N] at hwN
      · clear hwN hne hlt
        exact fin [2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 4, 0, 0, 1, 1, 0, 0, 0, 0] [0, 2, 3] [1, 4, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a20, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a41, a51, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 5, 0, 0, 0, 1, 0, 0, 0, 0] [0, 2, 3] [1, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a20, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a51, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 6, 0, 0, 0, 1, 1, 0, 0, 0] [0, 2, 3] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a20, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a51, a61, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 7, 0, 0, 0, 1, 0, 8, 1, 0] [0, 2, 3] [1, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a20, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a51, a78, a81, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 1, 0, 0, 1, 0] [0, 2, 3] [1, 5, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a20, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a51, a81, by simp⟩) (by decide)
      · simp [N] at hwN
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 7, 3, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 7] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 8, 0, 3, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 8] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw3, by simp⟩) (by decide)
      · simp [N] at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 1] [0, 2, 3] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a20, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 2] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 4] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 5] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 6] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 7] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 8] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
      · simp [N] at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 1] [0, 2, 3] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a20, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 4, 2] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 4] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 5] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 6] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 7] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 8] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 6, 0] [1, 2, 3, 4] [0, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a60, a78, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw3, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw3, a90, by simp⟩) (by decide)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 1 (by norm_num)
    obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp [N] at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 1] [0, 3] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 4, 0, 1, 1, 0, 0, 0, 2] [0, 3] [1, 2, 4, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a24, a41, a51, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 1, 1, 0, 0, 0, 4] [0, 3] [1, 4, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a41, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 5] [0, 3] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 1, 0, 0, 6] [0, 3] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, a61, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 8, 1, 7] [0, 3] [1, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, a78, a81, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 1, 8] [0, 3] [1, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, a81, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 3, 2, 0, 0, 0, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a32, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · simp [N] at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 1] [0, 3] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 4, 0, 1, 1, 0, 0, 0, 2] [0, 3] [1, 2, 4, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a24, a41, a51, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 1, 1, 0, 0, 0, 4] [0, 3] [1, 4, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a41, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 5] [0, 3] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 1, 0, 0, 6] [0, 3] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, a61, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 8, 1, 7] [0, 3] [1, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, a78, a81, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 1, 8] [0, 3] [1, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, a81, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 1] [0, 3] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 4, 0, 1, 1, 0, 0, 0, 2] [0, 3] [1, 2, 4, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a24, a41, a51, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 1, 1, 0, 0, 0, 4] [0, 3] [1, 4, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a41, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 5] [0, 3] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 1, 0, 0, 6] [0, 3] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, a61, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 8, 1, 7] [0, 3] [1, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, a78, a81, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 1, 8] [0, 3] [1, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, a81, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 7, 2, 0, 0, 0, 3, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 7] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a32, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 8, 2, 0, 0, 0, 0, 3, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 8] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a32, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 9, 2, 0, 0, 0, 0, 0, 3] [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 9] [0, 1, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a32, a93, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, hw2, a51, by simp⟩) (by decide)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 4, 0, 1, 1, 0, 0, 0, 0] [0, 3] [1, 2, 4, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a24, a41, a51, by simp⟩) (by decide)
    · simp [N] at hwN
    · clear hwN hne hlt
      exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 4, 0, 0, 1, 1, 0, 0, 0, 0] [0, 3] [1, 4, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a41, a51, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 5, 0, 0, 0, 1, 0, 0, 0, 0] [0, 3] [1, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 6, 0, 0, 0, 1, 1, 0, 0, 0] [0, 3] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a61, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 7, 0, 0, 0, 1, 0, 8, 1, 0] [0, 3] [1, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a78, a81, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 1, 0, 0, 1, 0] [0, 3] [1, 5, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a81, by simp⟩) (by decide)
    · simp [N] at hwN
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 6 (by norm_num)
    obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw2
    interval_cases w
    · simp [N] at hwN
    · simp [N] at hwN
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 2, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 3, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 4, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · simp [N] at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 5, 0, 0, 0, 1, 0, 0, 0, 0] [0, 3, 4, 6] [1, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a46, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a51, by simp⟩) (by decide)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 7, 0, 0, 0, 1, 0, 8, 1, 0] [0, 3, 4, 6] [1, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a46, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a51, a78, a81, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 1, 0, 0, 1, 0] [0, 3, 4, 6] [1, 5, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a46, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a51, a81, by simp⟩) (by decide)
      · simp [N] at hwN
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 7, 3, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 7] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 8, 0, 3, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 8] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw3, by simp⟩) (by decide)
      · simp [N] at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [4, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 1] [0, 3, 4, 6] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a46, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 2] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 4] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 5] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 6] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 7] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 8] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
      · simp [N] at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [4, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 1] [0, 3, 4, 6] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a46, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 4, 2] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 4] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 5] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 6] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 7] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 8] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 6, 0] [1, 2, 3, 4] [0, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a60, a78, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw3, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw3, a90, by simp⟩) (by decide)
  · simp [N] at hwN
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 6 (by norm_num)
    obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw2
    interval_cases w
    · simp [N] at hwN
    · simp [N] at hwN
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 2, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 3, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 4, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 4, 0, 1, 1, 0, 0, 0, 0] [0, 3, 6] [1, 2, 4, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a24, a41, a51, by simp⟩) (by decide)
      · simp [N] at hwN
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 4, 0, 0, 1, 1, 0, 0, 0, 0] [0, 3, 6] [1, 4, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a41, a51, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 5, 0, 0, 0, 1, 0, 0, 0, 0] [0, 3, 6] [1, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a51, by simp⟩) (by decide)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw2, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 7, 0, 0, 0, 1, 0, 8, 1, 0] [0, 3, 6] [1, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a51, a78, a81, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 1, 0, 0, 1, 0] [0, 3, 6] [1, 5, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a51, a81, by simp⟩) (by decide)
      · simp [N] at hwN
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 7, 3, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 7] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 2, 6, 0, 8, 0, 3, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 8] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw2, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw3, by simp⟩) (by decide)
      · simp [N] at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [6, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 1] [0, 3, 6] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 2] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 4] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 5] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 6] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 7] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 2, 8] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
      · simp [N] at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [6, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 0, 0, 0, 1] [0, 3, 6] [1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a60, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a19, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 9, 8, 4, 2] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 4] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 5] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 6] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 7] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 9, 8, 4, 8] [0, 1, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw2, a78, hw3, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 6, 0] [1, 2, 3, 4] [0, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a60, a78, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw3, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw3, a90, by simp⟩) (by decide)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 1 (by norm_num)
    obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp [N] at hwN
      · simp [N] at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 2, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 3, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 4, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw3, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw3, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw3, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 7, 3, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 7] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 8, 0, 3, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 8] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 9, 0, 0, 3] [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 9] [0, 1, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a93, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, hw2, a51, by simp⟩) (by decide)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 2, 4, 0, 1, 1, 0, 0, 0, 0] [0, 3, 7] [1, 2, 4, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a24, a41, a51, by simp⟩) (by decide)
    · simp [N] at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 4, 0, 0, 1, 1, 0, 0, 0, 0] [0, 3, 7] [1, 4, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a41, a51, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 5, 0, 0, 0, 1, 0, 0, 0, 0] [0, 3, 7] [1, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 6, 0, 0, 0, 1, 1, 0, 0, 0] [0, 3, 7] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a61, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp [N] at hwN
      · simp [N] at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 2, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 3, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 4, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw3, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw3, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw3, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 7, 3, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 7] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 8, 0, 3, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 8] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 9, 0, 0, 3] [0, 7, 0, 0, 0, 1, 0, 8, 1, 0] [2, 3, 4, 6, 9] [1, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a93, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a78, a81, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 8, 0, 0, 0, 1, 0, 0, 1, 0] [0, 3, 7] [1, 5, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a81, by simp⟩) (by decide)
    · simp [N] at hwN
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 1 (by norm_num)
    obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp [N] at hwN
      · simp [N] at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 2, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 3, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 4, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw3, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw3, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw3, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 7, 3, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 7] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 8, 0, 3, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 8] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 9, 0, 0, 3] [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 9] [0, 1, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a93, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, hw2, a51, by simp⟩) (by decide)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 2, 4, 0, 1, 1, 0, 0, 0, 0] [0, 3, 8] [1, 2, 4, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a24, a41, a51, by simp⟩) (by decide)
    · simp [N] at hwN
    · clear hwN hne hlt
      exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 4, 0, 0, 1, 1, 0, 0, 0, 0] [0, 3, 8] [1, 4, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a41, a51, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 5, 0, 0, 0, 1, 0, 0, 0, 0] [0, 3, 8] [1, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 6, 0, 0, 0, 1, 1, 0, 0, 0] [0, 3, 8] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a61, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp [N] at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 7 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 0, 0, 0] [1, 2, 3, 4] [0, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 7, 0, 0, 0, 1, 0, 1, 0, 0] [0, 3, 8] [1, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 7, 4, 0, 1, 1, 0, 2, 0, 0] [0, 3, 8] [1, 2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a24, a41, a51, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 7, 0, 0, 1, 1, 0, 4, 0, 0] [0, 3, 8] [1, 4, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a41, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 5, 0, 0] [0, 1, 3] [5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 7, 0, 0, 0, 1, 1, 6, 0, 0] [0, 3, 8] [1, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a61, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 9, 0, 0] [1, 2, 3, 4] [0, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, hw4, a90, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 3, 2, 0, 0, 0, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a32, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · simp [N] at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 7 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 0, 0, 0] [1, 2, 3, 4] [0, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 7, 0, 0, 0, 1, 0, 1, 0, 0] [0, 3, 8] [1, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 5, 0, 0, 7, 0, 2, 0, 0] [0, 1, 3] [2, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw3, a57, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 7, 0, 0, 1, 1, 0, 4, 0, 0] [0, 3, 8] [1, 4, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a41, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 5, 0, 0] [0, 1, 3] [5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 7, 0, 0, 0, 1, 1, 6, 0, 0] [0, 3, 8] [1, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a61, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 9, 0, 0] [1, 2, 3, 4] [0, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, hw4, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 7 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 0, 0, 0] [1, 2, 3, 4] [0, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 7, 0, 0, 0, 1, 0, 1, 0, 0] [0, 3, 8] [1, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 7, 4, 0, 1, 1, 0, 2, 0, 0] [0, 3, 8] [1, 2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a24, a41, a51, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 7, 0, 0, 1, 1, 0, 4, 0, 0] [0, 3, 8] [1, 4, 5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a41, a51, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 5, 0, 0] [0, 1, 3] [5, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 7, 0, 0, 0, 1, 1, 6, 0, 0] [0, 3, 8] [1, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a61, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 9, 0, 0] [1, 2, 3, 4] [0, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, hw4, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 7, 2, 0, 0, 0, 3, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 7] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a32, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 8, 2, 0, 0, 0, 0, 3, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 8] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a32, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 9, 2, 0, 0, 0, 0, 0, 3] [0, 7, 0, 0, 0, 1, 0, 8, 1, 0] [2, 3, 9] [1, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a32, a93, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a78, a81, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp [N] at hwN
      · simp [N] at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 2, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 3, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 4, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw3, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw3, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw3, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 7, 3, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 7] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 8, 0, 3, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 8] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 9, 0, 0, 3] [0, 8, 0, 0, 0, 1, 0, 0, 1, 0] [2, 3, 4, 6, 9] [1, 5, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a93, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a81, by simp⟩) (by decide)
    · simp [N] at hwN
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 1 (by norm_num)
    obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp [N] at hwN
      · simp [N] at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 2, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 3, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 4, 0, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 0, 0] [1, 2, 3, 4] [0, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 6, 7, 5, 8, 2, 0] [0, 1, 3] [2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a24, a46, a57, hw3, a78, hw4, by simp⟩) (by decide)
        · simp [N] at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 6, 7, 5, 8, 4, 0] [0, 1, 3] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a46, a57, hw3, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 5, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 5, 8, 6, 0] [0, 1, 3] [5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, hw3, a78, hw4, by simp⟩) (by decide)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7, 0, 8, 7, 0] [0, 1, 3] [5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a01, a13, a30, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a57, a78, hw4, by simp⟩) (by decide)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 3, 4, 2, 1, 0, 0, 0, 0, 0] [5, 0, 0, 0, 0, 7, 0, 8, 9, 0] [1, 2, 3, 4] [0, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a13, a24, a32, a41, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a05, a57, a78, hw4, a90, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 7, 3, 0, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 7] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a73, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 8, 0, 3, 0] [1, 9, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 8] [0, 1, 5, 9] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a83, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, a19, a51, a90, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 2, 6, 0, 9, 0, 0, 3] [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [2, 3, 4, 6, 9] [0, 1, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a24, a32, a46, hw3, a93, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨a01, hw2, a51, by simp⟩) (by decide)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 4, 0, 1, 1, 0, 0, 0, 0] [0, 3, 9] [1, 2, 4, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a90, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a24, a41, a51, by simp⟩) (by decide)
    · simp [N] at hwN
    · clear hwN hne hlt
      exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 4, 0, 0, 1, 1, 0, 0, 0, 0] [0, 3, 9] [1, 4, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a90, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a41, a51, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 5, 0, 0, 0, 1, 0, 0, 0, 0] [0, 3, 9] [1, 5] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a90, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 6, 0, 0, 0, 1, 1, 0, 0, 0] [0, 3, 9] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a90, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a61, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 7, 0, 0, 0, 1, 0, 8, 1, 0] [0, 3, 9] [1, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a90, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a78, a81, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 1, 0, 0, 1, 0] [0, 3, 9] [1, 5, 8] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a30, a90, by simp⟩) (by simp only [List.forall_mem_cons, List.forall_mem_nil]; exact ⟨hw2, a51, a81, by simp⟩) (by decide)
    · simp [N] at hwN
