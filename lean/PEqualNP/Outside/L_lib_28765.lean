import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28765_aux

def N : List (List ℕ) := [[1, 7], [3, 5], [0, 6], [5, 9], [0, 1], [0, 2], [0, 4], [1, 8], [1, 3], [5, 10], [2, 5]]

theorem keep (M : List (List ℕ)) (A B : List ℕ) (hA : 2 ∈ A) (hB : 4 ∈ B) (hd : ∀ x ∈ A, x ∉ B)
    (sA : ∀ v ∈ A, ∃ y ∈ M.getD v [], y ∈ A) (sB : ∀ v ∈ B, ∃ y ∈ M.getD v [], y ∈ B) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  let f : ℕ → ℕ := fun v => if h : v ∈ A then Classical.choose (sA v h)
    else if h2 : v ∈ B then Classical.choose (sB v h2) else v
  have fA : ∀ v ∈ A, f v ∈ M.getD v [] ∧ f v ∈ A := by
    intro v hv
    have e : f v = Classical.choose (sA v hv) := by simp only [f, dif_pos hv]
    rw [e]; exact Classical.choose_spec (sA v hv)
  have fB : ∀ v ∈ B, f v ∈ M.getD v [] ∧ f v ∈ B := by
    intro v hv
    have hnA : v ∉ A := fun h => hd v h hv
    have e : f v = Classical.choose (sB v hv) := by simp only [f, dif_neg hnA, dif_pos hv]
    rw [e]; exact Classical.choose_spec (sB v hv)
  have iA : ∀ i, f^[i] 2 ∈ A := by
    intro i; induction i with
    | zero => exact hA
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fA _ ih).2
  have iB : ∀ i, f^[i] 4 ∈ B := by
    intro i; induction i with
    | zero => exact hB
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fB _ ih).2
  refine ⟨fun i => f^[i] 2, fun i => f^[i] 4, rfl, rfl, fun i => ?_, fun i j h => ?_⟩
  · show f^[i + 1] 2 ∈ M.getD (f^[i] 2) [] ∧ f^[i + 1] 4 ∈ M.getD (f^[i] 4) []
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(fA _ (iA i)).1, (fB _ (iB i)).1⟩
  · have h' : f^[i] 2 = f^[j] 4 := h
    exact hd _ (iA i) (h' ▸ iB j)

theorem extra (M : List (List ℕ)) (v : ℕ) (hv : v < 11)
    (h : (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w, w ∈ M.getD v [] ∧ w < 11 ∧ w ≠ v ∧ w ∉ N.getD v [] := by
  by_contra hc
  have hsub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra hn
    exact hc ⟨w, hw, (h.2.1 w hw).1, (h.2.1 w hw).2, hn⟩
  have h2 : (N.getD v []).toFinset.card ≤ 2 := by
    interval_cases v <;> decide
  have := Finset.card_le_card hsub
  omega

set_option maxHeartbeats 0 in
theorem main : ∀ M : List (List ℕ), M.length = 11 →
    (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  have hN : ∀ v < 11, ∀ w ∈ N.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  obtain ⟨e6, he6, hl6, hn6, hx6⟩ := extra M 6 (by norm_num) (hM 6 (by norm_num))
  interval_cases e6
  · exact absurd (by decide) hx6
  · skip
    obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
    interval_cases e10
    · skip
      refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨1, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
        · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨0, he10, by decide⟩
    · skip
      obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by norm_num) (hM 2 (by norm_num))
      interval_cases e2
      · exact absurd (by decide) hx2
      · skip
        obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by norm_num) (hM 8 (by norm_num))
        interval_cases e8
        · skip
          refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨0, he8, by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨1, he10, by decide⟩
        · exact absurd (by decide) hx8
        · skip
          refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨2, he8, by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨1, he10, by decide⟩
        · exact absurd (by decide) hx8
        · skip
          refine keep M [1, 2, 3, 5] [0, 4, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨1, he2, by decide⟩
            · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨4, he8, by decide⟩
        · skip
          refine keep M [1, 2, 3, 6, 9, 10] [0, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨1, he6, by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨5, he8, by decide⟩
        · skip
          refine keep M [1, 2, 3, 5, 9] [0, 4, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨1, he2, by decide⟩
            · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
            · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨6, he8, by decide⟩
        · skip
          refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨7, he8, by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨1, he10, by decide⟩
        · exact absurd rfl hn8
        · skip
          obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
          interval_cases e3
          · skip
            refine keep M [1, 2, 5] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨1, he2, by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, he3, by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · skip
            refine keep M [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨9, he8, by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨1, he3, by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨1, he10, by decide⟩
          · skip
            refine keep M [1, 2, 3, 6] [0, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨2, he3, by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨9, he8, by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · exact absurd rfl hn3
          · skip
            refine keep M [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨9, he8, by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨4, he3, by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨1, he10, by decide⟩
          · exact absurd (by decide) hx3
          · skip
            refine keep M [0, 2, 5, 7, 8, 9, 10] [1, 3, 4, 6] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨9, he8, by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨6, he3, by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
          · skip
            refine keep M [1, 2, 5] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨1, he2, by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨7, he3, by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · skip
            refine keep M [1, 2, 5] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨1, he2, by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨8, he3, by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · exact absurd (by decide) hx3
          · skip
            refine keep M [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨10, he3, by decide⟩
              · exact ⟨1, he6, by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨9, he8, by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
        · skip
          obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by norm_num) (hM 9 (by norm_num))
          interval_cases e9
          · skip
            refine keep M [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨1, he2, by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨0, he9, by decide⟩
          · skip
            refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨10, he8, by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨1, he9, by decide⟩
          · skip
            refine keep M [1, 2, 3, 6, 9] [0, 4, 5, 7, 8, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
              · exact ⟨2, he9, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨10, he8, by decide⟩
              · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · skip
            refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨10, he8, by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨3, he9, by decide⟩
          · skip
            refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨10, he8, by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨4, he9, by decide⟩
          · exact absurd (by decide) hx9
          · skip
            refine keep M [1, 2, 3, 6, 9] [0, 4, 5, 7, 8, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
              · exact ⟨6, he9, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨10, he8, by decide⟩
              · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · skip
            refine keep M [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨1, he2, by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨7, he9, by decide⟩
          · skip
            refine keep M [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨1, he2, by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨8, he9, by decide⟩
          · exact absurd rfl hn9
          · exact absurd (by decide) hx9
      · exact absurd rfl hn2
      · skip
        refine keep M [2, 3, 9, 10] [0, 1, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨3, he2, by decide⟩
          · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
      · skip
        obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by norm_num) (hM 8 (by norm_num))
        interval_cases e8
        · skip
          refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨0, he8, by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨1, he10, by decide⟩
        · exact absurd (by decide) hx8
        · skip
          refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨2, he8, by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨1, he10, by decide⟩
        · exact absurd (by decide) hx8
        · skip
          refine keep M [1, 2, 3, 6, 9, 10] [0, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨1, he6, by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨4, he8, by decide⟩
        · skip
          refine keep M [0, 2, 5, 6, 7, 8] [1, 3, 4, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨5, he8, by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨1, he10, by decide⟩
        · skip
          refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨6, he8, by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨1, he10, by decide⟩
        · skip
          refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨7, he8, by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨1, he10, by decide⟩
        · exact absurd rfl hn8
        · skip
          obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
          interval_cases e3
          · skip
            refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, he3, by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · skip
            refine keep M [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨9, he8, by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨1, he3, by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨1, he10, by decide⟩
          · skip
            refine keep M [1, 2, 3, 6] [0, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨2, he3, by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨9, he8, by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · exact absurd rfl hn3
          · skip
            refine keep M [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨9, he8, by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨4, he3, by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨1, he10, by decide⟩
          · exact absurd (by decide) hx3
          · skip
            refine keep M [0, 2, 5, 7, 8, 9, 10] [1, 3, 4, 6] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨9, he8, by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨6, he3, by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
          · skip
            refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨7, he3, by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · skip
            refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨8, he3, by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · exact absurd (by decide) hx3
          · skip
            refine keep M [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨10, he3, by decide⟩
              · exact ⟨1, he6, by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨9, he8, by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
        · skip
          obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by norm_num) (hM 9 (by norm_num))
          interval_cases e9
          · skip
            refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨0, he9, by decide⟩
          · skip
            refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨10, he8, by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨1, he9, by decide⟩
          · skip
            refine keep M [1, 2, 3, 6, 9] [0, 4, 5, 7, 8, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
              · exact ⟨2, he9, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨10, he8, by decide⟩
              · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · skip
            refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨10, he8, by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨3, he9, by decide⟩
          · skip
            refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨10, he8, by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨4, he9, by decide⟩
          · exact absurd (by decide) hx9
          · skip
            refine keep M [1, 2, 3, 6, 9] [0, 4, 5, 7, 8, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
              · exact ⟨6, he9, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨10, he8, by decide⟩
              · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · skip
            refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨7, he9, by decide⟩
          · skip
            refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨8, he9, by decide⟩
          · exact absurd rfl hn9
          · exact absurd (by decide) hx9
      · skip
        refine keep M [2, 5] [0, 1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨5, he2, by decide⟩
          · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨1, he10, by decide⟩
      · exact absurd (by decide) hx2
      · skip
        refine keep M [2, 3, 7, 8, 9, 10] [0, 1, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨7, he2, by decide⟩
          · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
          · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
          · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
      · skip
        refine keep M [2, 3, 8, 9, 10] [0, 1, 4, 5, 6, 7] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨8, he2, by decide⟩
          · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
          · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
      · skip
        refine keep M [2, 9, 10] [0, 1, 3, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨9, he2, by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
      · skip
        refine keep M [2, 10] [0, 1, 3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨10, he2, by decide⟩
          · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
    · exact absurd (by decide) hx10
    · skip
      refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨1, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
        · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨3, he10, by decide⟩
    · skip
      refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨1, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
        · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨4, he10, by decide⟩
    · exact absurd (by decide) hx10
    · skip
      obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by norm_num) (hM 2 (by norm_num))
      interval_cases e2
      · exact absurd (by decide) hx2
      · skip
        refine keep M [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨1, he2, by decide⟩
          · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
          · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
          · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨6, he10, by decide⟩
      · exact absurd rfl hn2
      · skip
        refine keep M [2, 3, 9, 10] [0, 1, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨3, he2, by decide⟩
          · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
      · skip
        obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
        interval_cases e4
        · exact absurd (by decide) hx4
        · exact absurd (by decide) hx4
        · skip
          obtain ⟨e1, he1, hl1, hn1, hx1⟩ := extra M 1 (by norm_num) (hM 1 (by norm_num))
          interval_cases e1
          · skip
            obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by norm_num) (hM 8 (by norm_num))
            interval_cases e8
            · skip
              refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                · exact ⟨0, he8, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨6, he10, by decide⟩
            · exact absurd (by decide) hx8
            · skip
              refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                · exact ⟨2, he8, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨6, he10, by decide⟩
            · exact absurd (by decide) hx8
            · skip
              refine keep M [1, 2, 3, 5, 6, 9] [0, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨1, he6, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                · exact ⟨4, he8, by decide⟩
            · skip
              refine keep M [1, 2, 3, 6, 9, 10] [0, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨1, he6, by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                · exact ⟨5, he8, by decide⟩
            · skip
              obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
              interval_cases e5
              · exact absurd (by decide) hx5
              · skip
                refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                  · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨1, he5, by decide⟩
              · exact absurd (by decide) hx5
              · skip
                refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨6, he8, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨3, he5, by decide⟩
                  · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
              · skip
                refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                  · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨4, he5, by decide⟩
              · exact absurd rfl hn5
              · skip
                refine keep M [0, 2, 3, 7, 8, 9, 10] [1, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                  · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨6, he5, by decide⟩
                  · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
              · skip
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · skip
                  refine keep M [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl
                    · exact ⟨2, he0, by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨7, he5, by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 3, 6, 9, 10] [1, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, he0, by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨7, he5, by decide⟩
                    · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · skip
                  refine keep M [1, 2, 3, 5, 6, 9] [0, 4] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                    · exact ⟨1, he6, by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl
                    · exact ⟨4, he0, by decide⟩
                    · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · skip
                  refine keep M [1, 2, 3, 6, 9, 10] [0, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨1, he6, by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨5, he0, by decide⟩
                    · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 6] [1, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨6, he0, by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨7, he5, by decide⟩
                    · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                · exact absurd (by decide) hx0
                · skip
                  refine keep M [0, 2, 3, 6, 8, 9, 10] [1, 4, 5, 7] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨8, he0, by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨7, he5, by decide⟩
                    · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 6, 9, 10] [1, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨9, he0, by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨7, he5, by decide⟩
                    · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨10, he0, by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨7, he5, by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · skip
                obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
                interval_cases e7
                · skip
                  refine keep M [1, 2, 3, 5, 6, 9] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                    · exact ⟨1, he6, by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, he7, by decide⟩
                · exact absurd (by decide) hx7
                · skip
                  refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨2, he7, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨8, he5, by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 3, 7, 9, 10] [1, 4, 5, 6, 8] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨3, he7, by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨8, he5, by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · skip
                  refine keep M [1, 2, 3, 5, 6, 9] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                    · exact ⟨1, he6, by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨4, he7, by decide⟩
                · skip
                  refine keep M [0, 2, 5, 7] [1, 3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨5, he7, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
                · skip
                  refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨6, he7, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨8, he5, by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                · exact absurd rfl hn7
                · exact absurd (by decide) hx7
                · skip
                  refine keep M [0, 2, 6, 7, 9, 10] [1, 3, 4, 5, 8] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨9, he7, by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨8, he5, by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 6, 7, 10] [1, 3, 4, 5, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨10, he7, by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨8, he5, by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · skip
                refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨6, he8, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨9, he5, by decide⟩
                  · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
              · skip
                refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨6, he8, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨10, he5, by decide⟩
                  · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                · exact ⟨7, he8, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨6, he10, by decide⟩
            · exact absurd rfl hn8
            · skip
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · skip
                refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨1, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, he3, by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · skip
                refine keep M [0, 2, 5, 6, 7, 8, 9] [1, 3, 4] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨9, he8, by decide⟩
                  · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨1, he3, by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · skip
                refine keep M [1, 2, 3, 6] [0, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, he3, by decide⟩
                  · exact ⟨1, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨9, he8, by decide⟩
                  · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
              · exact absurd rfl hn3
              · skip
                refine keep M [0, 2, 5, 6, 7, 8, 9] [1, 3, 4] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨9, he8, by decide⟩
                  · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨4, he3, by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
              · exact absurd (by decide) hx3
              · skip
                refine keep M [0, 2, 5, 7, 8, 9, 10] [1, 3, 4, 6] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨9, he8, by decide⟩
                  · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨6, he3, by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
              · skip
                refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨1, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨7, he3, by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · skip
                refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨1, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨8, he3, by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact absurd (by decide) hx3
              · skip
                refine keep M [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨10, he3, by decide⟩
                  · exact ⟨1, he6, by decide⟩
                  · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨9, he8, by decide⟩
                  · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
            · skip
              obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by norm_num) (hM 9 (by norm_num))
              interval_cases e9
              · skip
                refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨1, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨0, he9, by decide⟩
              · skip
                refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨10, he8, by decide⟩
                  · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨1, he9, by decide⟩
              · skip
                refine keep M [1, 2, 3, 6, 9] [0, 4, 5, 7, 8, 10] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨1, he6, by decide⟩
                  · exact ⟨2, he9, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨10, he8, by decide⟩
                  · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
              · skip
                refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨10, he8, by decide⟩
                  · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨3, he9, by decide⟩
              · skip
                refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨10, he8, by decide⟩
                  · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨4, he9, by decide⟩
              · exact absurd (by decide) hx9
              · skip
                refine keep M [1, 2, 3, 6, 9] [0, 4, 5, 7, 8, 10] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨1, he6, by decide⟩
                  · exact ⟨6, he9, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨10, he8, by decide⟩
                  · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
              · skip
                refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨1, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨7, he9, by decide⟩
              · skip
                refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨1, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨8, he9, by decide⟩
              · exact absurd rfl hn9
              · exact absurd (by decide) hx9
          · exact absurd rfl hn1
          · skip
            refine keep M [1, 2, 6] [0, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨2, he1, by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · exact absurd (by decide) hx1
          · skip
            refine keep M [0, 2, 3, 5, 6, 7, 8, 9, 10] [1, 4] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨4, he1, by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
          · exact absurd (by decide) hx1
          · skip
            refine keep M [1, 2, 6] [0, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨6, he1, by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · skip
            obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
            interval_cases e0
            · exact absurd rfl hn0
            · exact absurd (by decide) hx0
            · skip
              refine keep M [0, 2] [1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨2, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨6, he10, by decide⟩
            · skip
              refine keep M [0, 2, 3, 6, 9, 10] [1, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [1, 2, 3, 5, 6, 9] [0, 4] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨1, he6, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨4, he0, by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 5, 6] [1, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨5, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 6] [1, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · exact absurd (by decide) hx0
            · skip
              refine keep M [0, 2, 3, 6, 8, 9, 10] [1, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 5, 6, 9, 10] [1, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨9, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 10] [1, 4, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨10, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
          · skip
            obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
            interval_cases e7
            · skip
              refine keep M [1, 2, 3, 5, 6, 9] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨1, he6, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, he7, by decide⟩
            · exact absurd (by decide) hx7
            · skip
              refine keep M [0, 2, 6, 7] [1, 4, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨2, he7, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨8, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 3, 5, 7] [1, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨3, he7, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨6, he10, by decide⟩
            · skip
              refine keep M [1, 2, 3, 5, 6, 9] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨1, he6, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨4, he7, by decide⟩
            · skip
              refine keep M [0, 2, 5, 7] [1, 3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨5, he7, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨6, he10, by decide⟩
            · skip
              refine keep M [0, 2, 6, 7] [1, 4, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨6, he7, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨8, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · exact absurd rfl hn7
            · exact absurd (by decide) hx7
            · skip
              refine keep M [0, 2, 6, 7, 9, 10] [1, 4, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, he7, by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨8, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 6, 7, 10] [1, 4, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨10, he7, by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨8, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
          · skip
            refine keep M [1, 2, 6, 9, 10] [0, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨9, he1, by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
              · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · skip
            refine keep M [1, 2, 6, 10] [0, 3, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨10, he1, by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
        · skip
          refine keep M [0, 1, 2, 5, 7] [3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨3, he4, by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨6, he10, by decide⟩
        · exact absurd rfl hn4
        · skip
          obtain ⟨e1, he1, hl1, hn1, hx1⟩ := extra M 1 (by norm_num) (hM 1 (by norm_num))
          interval_cases e1
          · skip
            obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
            interval_cases e5
            · exact absurd (by decide) hx5
            · skip
              refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, he5, by decide⟩
            · exact absurd (by decide) hx5
            · skip
              refine keep M [0, 1, 2, 6, 7, 8] [3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨0, he1, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, he4, by decide⟩
                · exact ⟨3, he5, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
            · skip
              refine keep M [0, 1, 2, 3, 9, 10] [4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨5, he4, by decide⟩
                · exact ⟨4, he5, by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact absurd rfl hn5
            · skip
              refine keep M [0, 1, 2, 3, 9, 10] [4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨5, he4, by decide⟩
                · exact ⟨6, he5, by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · skip
              refine keep M [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨0, he1, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, he4, by decide⟩
                · exact ⟨7, he5, by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
            · skip
              refine keep M [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨0, he1, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, he4, by decide⟩
                · exact ⟨8, he5, by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
            · skip
              refine keep M [0, 1, 2, 6, 7, 8] [3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨0, he1, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, he4, by decide⟩
                · exact ⟨9, he5, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
            · skip
              refine keep M [0, 1, 2, 6, 7, 8] [3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨0, he1, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, he4, by decide⟩
                · exact ⟨10, he5, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · exact absurd rfl hn1
          · skip
            refine keep M [1, 2, 6] [0, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨2, he1, by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · exact absurd (by decide) hx1
          · skip
            refine keep M [0, 2, 3, 5, 6, 7, 8, 9, 10] [1, 4] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨4, he1, by decide⟩
              · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
          · exact absurd (by decide) hx1
          · skip
            refine keep M [1, 2, 6] [0, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨6, he1, by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · skip
            obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
            interval_cases e0
            · exact absurd rfl hn0
            · exact absurd (by decide) hx0
            · skip
              refine keep M [0, 2] [1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨2, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨6, he10, by decide⟩
            · skip
              refine keep M [0, 2, 3, 6, 9, 10] [1, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [1, 2, 3, 5, 6, 9] [0, 4] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨1, he6, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨4, he0, by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 5, 6] [1, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨5, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 6] [1, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · exact absurd (by decide) hx0
            · skip
              refine keep M [0, 2, 3, 6, 8, 9, 10] [1, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 5, 6, 9, 10] [1, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨9, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 10] [1, 4, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨10, he0, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨7, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
          · skip
            obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
            interval_cases e7
            · skip
              refine keep M [1, 2, 3, 5, 6, 9] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨1, he6, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, he7, by decide⟩
            · exact absurd (by decide) hx7
            · skip
              refine keep M [0, 2, 6, 7] [1, 4, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨2, he7, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨8, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 3, 5, 7] [1, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨3, he7, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨6, he10, by decide⟩
            · skip
              refine keep M [1, 2, 3, 5, 6, 9] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨1, he6, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨4, he7, by decide⟩
            · skip
              refine keep M [0, 2, 5, 7] [1, 3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨5, he7, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨6, he10, by decide⟩
            · skip
              refine keep M [0, 2, 6, 7] [1, 4, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨6, he7, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨8, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · exact absurd rfl hn7
            · exact absurd (by decide) hx7
            · skip
              refine keep M [0, 2, 6, 7, 9, 10] [1, 4, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, he7, by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨8, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · skip
              refine keep M [0, 2, 6, 7, 10] [1, 4, 8] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨10, he7, by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨8, he1, by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
          · skip
            refine keep M [1, 2, 6, 9, 10] [0, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨9, he1, by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
              · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · skip
            refine keep M [1, 2, 6, 10] [0, 3, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨10, he1, by decide⟩
              · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
              · exact ⟨1, he6, by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
        · skip
          refine keep M [0, 1, 2, 3, 9, 10] [4, 6] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨6, he4, by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
        · skip
          refine keep M [0, 1, 2, 5] [3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨7, he4, by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨6, he10, by decide⟩
        · skip
          refine keep M [0, 1, 2, 5, 7] [3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨8, he4, by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨6, he10, by decide⟩
        · skip
          refine keep M [0, 1, 2, 3, 5, 7, 8] [4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨9, he4, by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨6, he10, by decide⟩
        · skip
          refine keep M [0, 1, 2, 3, 5, 7, 8] [4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨10, he4, by decide⟩
            · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨6, he10, by decide⟩
      · skip
        refine keep M [2, 5] [0, 1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨5, he2, by decide⟩
          · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨6, he10, by decide⟩
      · exact absurd (by decide) hx2
      · skip
        refine keep M [2, 3, 7, 8, 9, 10] [0, 1, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨7, he2, by decide⟩
          · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
          · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
          · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
      · skip
        refine keep M [2, 3, 8, 9, 10] [0, 1, 4, 5, 6, 7] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨8, he2, by decide⟩
          · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
          · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
      · skip
        refine keep M [2, 9, 10] [0, 1, 3, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨9, he2, by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
      · skip
        refine keep M [2, 10] [0, 1, 3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨10, he2, by decide⟩
          · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
    · skip
      refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨1, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
        · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨7, he10, by decide⟩
    · skip
      refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨1, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
        · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨8, he10, by decide⟩
    · skip
      refine keep M [1, 2, 5, 6] [0, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨1, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
        · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨9, he10, by decide⟩
    · exact absurd rfl hn10
  · skip
    refine keep M [2, 6] [0, 1, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
      · exact ⟨2, he6, by decide⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
      · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
  · skip
    refine keep M [2, 3, 6, 9, 10] [0, 1, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
      · exact ⟨3, he6, by decide⟩
      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
      · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
  · exact absurd (by decide) hx6
  · skip
    obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
    interval_cases e10
    · skip
      refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨5, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨0, he10, by decide⟩
    · skip
      refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨5, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨1, he10, by decide⟩
    · exact absurd (by decide) hx10
    · skip
      refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨5, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨3, he10, by decide⟩
    · skip
      refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨5, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨4, he10, by decide⟩
    · exact absurd (by decide) hx10
    · skip
      obtain ⟨e1, he1, hl1, hn1, hx1⟩ := extra M 1 (by norm_num) (hM 1 (by norm_num))
      interval_cases e1
      · skip
        refine keep M [2, 5, 6] [0, 1, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
          · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
          · exact ⟨5, he6, by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨0, he1, by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
      · exact absurd rfl hn1
      · skip
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by norm_num) (hM 2 (by norm_num))
        interval_cases e2
        · exact absurd (by decide) hx2
        · skip
          refine keep M [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨1, he2, by decide⟩
            · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨6, he10, by decide⟩
        · exact absurd rfl hn2
        · skip
          refine keep M [2, 3, 9, 10] [0, 1, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨3, he2, by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
        · skip
          obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
          interval_cases e4
          · exact absurd (by decide) hx4
          · exact absurd (by decide) hx4
          · skip
            obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by norm_num) (hM 9 (by norm_num))
            interval_cases e9
            · skip
              refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨5, he6, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨0, he9, by decide⟩
            · skip
              refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨5, he6, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, he9, by decide⟩
            · skip
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · skip
                refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨5, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨0, he3, by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
              · skip
                refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨5, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨1, he3, by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
              · skip
                obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                interval_cases e5
                · exact absurd (by decide) hx5
                · skip
                  refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨1, he5, by decide⟩
                · exact absurd (by decide) hx5
                · skip
                  obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by norm_num) (hM 8 (by norm_num))
                  interval_cases e8
                  · skip
                    refine keep M [2, 3, 5, 6] [0, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                      · exact ⟨5, he6, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨0, he8, by decide⟩
                  · exact absurd (by decide) hx8
                  · skip
                    refine keep M [0, 2, 7, 8] [1, 3, 4, 5, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨2, he8, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨3, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · exact absurd (by decide) hx8
                  · skip
                    refine keep M [2, 3, 5, 6] [0, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                      · exact ⟨5, he6, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨4, he8, by decide⟩
                  · skip
                    refine keep M [0, 2, 5, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨5, he8, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨6, he10, by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨6, he8, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨3, he5, by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [2, 3, 5, 6] [0, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                      · exact ⟨5, he6, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨7, he8, by decide⟩
                  · exact absurd rfl hn8
                  · skip
                    refine keep M [0, 2, 6, 7, 8, 9, 10] [1, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨9, he8, by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨3, he5, by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 5, 9] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨10, he8, by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨3, he5, by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, he5, by decide⟩
                · exact absurd rfl hn5
                · skip
                  refine keep M [0, 2, 3, 7, 8, 9, 10] [1, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨6, he5, by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · skip
                  obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                  interval_cases e0
                  · exact absurd rfl hn0
                  · exact absurd (by decide) hx0
                  · skip
                    refine keep M [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl
                      · exact ⟨2, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 3, 6, 9, 10] [1, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                  · skip
                    refine keep M [1, 2, 3, 5, 6, 7, 8, 9] [0, 4] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                      · exact ⟨5, he6, by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl
                      · exact ⟨4, he0, by decide⟩
                      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 5] [1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨5, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨6, he10, by decide⟩
                  · skip
                    refine keep M [0, 2, 6] [1, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨6, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · exact absurd (by decide) hx0
                  · skip
                    refine keep M [0, 2, 3, 8, 9] [1, 4, 5, 6, 7, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨8, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨2, he9, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 9, 10] [1, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨9, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨10, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
                  interval_cases e7
                  · skip
                    refine keep M [1, 2, 3, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                      · exact ⟨5, he6, by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, he7, by decide⟩
                  · exact absurd (by decide) hx7
                  · skip
                    refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨2, he7, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨8, he5, by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 3, 6, 7] [1, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨2, he3, by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨3, he7, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨8, he5, by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [1, 2, 3, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                      · exact ⟨5, he6, by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨4, he7, by decide⟩
                  · skip
                    refine keep M [0, 2, 5, 7] [1, 3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨5, he7, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨6, he10, by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨6, he7, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨8, he5, by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · exact absurd rfl hn7
                  · exact absurd (by decide) hx7
                  · skip
                    refine keep M [0, 2, 6, 7, 9, 10] [1, 3, 4, 5, 8] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, he7, by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨8, he5, by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7, 10] [1, 3, 4, 5, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨10, he7, by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨8, he5, by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 3, 7, 8] [1, 4, 5, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨2, he3, by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨9, he5, by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 3, 6, 7, 8, 9] [1, 4, 5, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨2, he9, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨10, he5, by decide⟩
                    · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
              · exact absurd rfl hn3
              · skip
                refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨5, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨4, he3, by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
              · exact absurd (by decide) hx3
              · skip
                obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by norm_num) (hM 8 (by norm_num))
                interval_cases e8
                · skip
                  refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨0, he8, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
                · exact absurd (by decide) hx8
                · skip
                  refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨2, he8, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
                · exact absurd (by decide) hx8
                · skip
                  refine keep M [2, 5, 6] [0, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                    · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                    · exact ⟨5, he6, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨4, he8, by decide⟩
                · skip
                  refine keep M [0, 2, 5, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨5, he8, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
                · skip
                  obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                  interval_cases e5
                  · exact absurd (by decide) hx5
                  · skip
                    refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, he5, by decide⟩
                  · exact absurd (by decide) hx5
                  · skip
                    refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨6, he8, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨3, he5, by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨4, he5, by decide⟩
                  · exact absurd rfl hn5
                  · skip
                    refine keep M [0, 2, 3, 7, 8, 9, 10] [1, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨6, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                  · skip
                    obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                    interval_cases e0
                    · exact absurd rfl hn0
                    · exact absurd (by decide) hx0
                    · skip
                      refine keep M [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl
                        · exact ⟨2, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 3, 6, 9, 10] [1, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · skip
                      refine keep M [1, 2, 3, 5, 6, 7, 8, 9] [0, 4] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl
                        · exact ⟨4, he0, by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 5] [1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨5, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨6, he10, by decide⟩
                    · skip
                      refine keep M [0, 2, 6] [1, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨6, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · exact absurd (by decide) hx0
                    · skip
                      refine keep M [0, 2, 3, 8, 9] [1, 4, 5, 6, 7, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨8, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨2, he9, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 5, 9] [1, 3, 4, 6, 7, 8, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨9, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨6, he3, by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨6, he10, by decide⟩
                    · skip
                      refine keep M [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨10, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
                    interval_cases e7
                    · skip
                      refine keep M [2, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨6, he8, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, he7, by decide⟩
                    · exact absurd (by decide) hx7
                    · skip
                      refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨2, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 3, 6, 7] [1, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨6, he3, by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨3, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [2, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨6, he8, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨4, he7, by decide⟩
                    · skip
                      refine keep M [0, 2, 5, 7] [1, 3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨5, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨6, he10, by decide⟩
                    · skip
                      refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨6, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · exact absurd rfl hn7
                    · exact absurd (by decide) hx7
                    · skip
                      refine keep M [0, 2, 6, 7, 9, 10] [1, 3, 4, 5, 8] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨9, he7, by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 6, 7, 10] [1, 3, 4, 5, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨10, he7, by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨6, he8, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨9, he5, by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨6, he8, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨10, he5, by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨7, he8, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
                · exact absurd rfl hn8
                · skip
                  refine keep M [0, 2, 7, 8, 9] [1, 3, 4, 6, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨9, he8, by decide⟩
                    · exact ⟨2, he9, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨6, he3, by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
                · skip
                  refine keep M [0, 2, 7, 8, 10] [1, 3, 4, 6] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨10, he8, by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨6, he3, by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
              · skip
                refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨5, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨7, he3, by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
              · skip
                refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨5, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨8, he3, by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
              · exact absurd (by decide) hx3
              · skip
                obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by norm_num) (hM 8 (by norm_num))
                interval_cases e8
                · skip
                  refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨0, he8, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
                · exact absurd (by decide) hx8
                · skip
                  refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨2, he8, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
                · exact absurd (by decide) hx8
                · skip
                  refine keep M [2, 5, 6] [0, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                    · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                    · exact ⟨5, he6, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨4, he8, by decide⟩
                · skip
                  refine keep M [0, 2, 5, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨5, he8, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
                · skip
                  obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                  interval_cases e5
                  · exact absurd (by decide) hx5
                  · skip
                    refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, he5, by decide⟩
                  · exact absurd (by decide) hx5
                  · skip
                    refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨6, he8, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨3, he5, by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨4, he5, by decide⟩
                  · exact absurd rfl hn5
                  · skip
                    refine keep M [0, 2, 3, 7, 8, 9, 10] [1, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨6, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                  · skip
                    obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                    interval_cases e0
                    · exact absurd rfl hn0
                    · exact absurd (by decide) hx0
                    · skip
                      refine keep M [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl
                        · exact ⟨2, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 3, 6, 9, 10] [1, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · skip
                      refine keep M [1, 2, 3, 5, 6, 7, 8, 10] [0, 4] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl
                        · exact ⟨4, he0, by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 5] [1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨5, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨6, he10, by decide⟩
                    · skip
                      refine keep M [0, 2, 6] [1, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨6, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · exact absurd (by decide) hx0
                    · skip
                      refine keep M [0, 2, 3, 8, 9] [1, 4, 5, 6, 7, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨8, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨2, he9, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 5, 9] [1, 3, 4, 6, 7, 8, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨9, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨10, he3, by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨6, he10, by decide⟩
                    · skip
                      refine keep M [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨10, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
                    interval_cases e7
                    · skip
                      refine keep M [2, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨6, he8, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, he7, by decide⟩
                    · exact absurd (by decide) hx7
                    · skip
                      refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨2, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 3, 6, 7, 10] [1, 4, 5, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨10, he3, by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨3, he7, by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [2, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨6, he8, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨4, he7, by decide⟩
                    · skip
                      refine keep M [0, 2, 5, 7] [1, 3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨5, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨6, he10, by decide⟩
                    · skip
                      refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨6, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · exact absurd rfl hn7
                    · exact absurd (by decide) hx7
                    · skip
                      refine keep M [0, 2, 6, 7, 9, 10] [1, 3, 4, 5, 8] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨9, he7, by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 6, 7, 10] [1, 3, 4, 5, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨10, he7, by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨6, he8, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨9, he5, by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨6, he8, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨10, he5, by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨7, he8, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
                · exact absurd rfl hn8
                · skip
                  refine keep M [0, 2, 7, 8, 9] [1, 3, 4, 6, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨9, he8, by decide⟩
                    · exact ⟨2, he9, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨10, he3, by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
                · skip
                  obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                  interval_cases e5
                  · exact absurd (by decide) hx5
                  · skip
                    refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, he5, by decide⟩
                  · exact absurd (by decide) hx5
                  · skip
                    refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 5, 9] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨10, he8, by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨3, he5, by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨4, he5, by decide⟩
                  · exact absurd rfl hn5
                  · skip
                    refine keep M [0, 2, 3, 7, 8, 9, 10] [1, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨6, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                  · skip
                    obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                    interval_cases e0
                    · exact absurd rfl hn0
                    · exact absurd (by decide) hx0
                    · skip
                      refine keep M [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl
                        · exact ⟨2, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 3, 6, 9, 10] [1, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · skip
                      refine keep M [1, 2, 3, 5, 6, 7, 8, 10] [0, 4] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl
                        · exact ⟨4, he0, by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 5] [1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨5, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨6, he10, by decide⟩
                    · skip
                      refine keep M [0, 2, 6] [1, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨6, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · exact absurd (by decide) hx0
                    · skip
                      refine keep M [0, 2, 3, 8, 9] [1, 4, 5, 6, 7, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨8, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨2, he9, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 5, 9] [1, 3, 4, 6, 7, 8, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨9, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨10, he3, by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨6, he10, by decide⟩
                    · skip
                      refine keep M [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨10, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
                    interval_cases e7
                    · skip
                      refine keep M [1, 2, 3, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, he7, by decide⟩
                    · exact absurd (by decide) hx7
                    · skip
                      refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨2, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 3, 6, 7, 10] [1, 4, 5, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨10, he3, by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨3, he7, by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [1, 2, 3, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨4, he7, by decide⟩
                    · skip
                      refine keep M [0, 2, 5, 7] [1, 3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨5, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨6, he10, by decide⟩
                    · skip
                      refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨6, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · exact absurd rfl hn7
                    · exact absurd (by decide) hx7
                    · skip
                      refine keep M [0, 2, 6, 7, 9, 10] [1, 3, 4, 5, 8] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨9, he7, by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 6, 7, 10] [1, 3, 4, 5, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨10, he7, by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7, 8, 10] [1, 3, 4, 5, 9] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨10, he8, by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨9, he5, by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 3, 6, 7, 8, 9] [1, 4, 5, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨2, he9, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨10, he5, by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
            · skip
              refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨5, he6, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨3, he9, by decide⟩
            · skip
              refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨5, he6, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨4, he9, by decide⟩
            · exact absurd (by decide) hx9
            · skip
              obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by norm_num) (hM 8 (by norm_num))
              interval_cases e8
              · skip
                refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨0, he8, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                  · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                  · exact ⟨6, he10, by decide⟩
              · exact absurd (by decide) hx8
              · skip
                refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨2, he8, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                  · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                  · exact ⟨6, he10, by decide⟩
              · exact absurd (by decide) hx8
              · skip
                refine keep M [2, 5, 6] [0, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                  · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                  · exact ⟨5, he6, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨4, he8, by decide⟩
              · skip
                refine keep M [0, 2, 5, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨5, he8, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                  · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                  · exact ⟨6, he10, by decide⟩
              · skip
                obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                interval_cases e5
                · exact absurd (by decide) hx5
                · skip
                  refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨1, he5, by decide⟩
                · exact absurd (by decide) hx5
                · skip
                  refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨6, he8, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨3, he5, by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, he5, by decide⟩
                · exact absurd rfl hn5
                · skip
                  refine keep M [0, 2, 3, 7, 8, 9, 10] [1, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨6, he5, by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · skip
                  obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                  interval_cases e0
                  · exact absurd rfl hn0
                  · exact absurd (by decide) hx0
                  · skip
                    refine keep M [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl
                      · exact ⟨2, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 3, 6, 9, 10] [1, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                  · skip
                    refine keep M [1, 2, 3, 5, 6, 7, 8, 9] [0, 4] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                      · exact ⟨5, he6, by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl
                      · exact ⟨4, he0, by decide⟩
                      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 5] [1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨5, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨6, he10, by decide⟩
                  · skip
                    refine keep M [0, 2, 6] [1, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨6, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · exact absurd (by decide) hx0
                  · skip
                    refine keep M [0, 2, 3, 6, 8, 9, 10] [1, 4, 5, 7] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨8, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 9, 10] [1, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨9, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨10, he0, by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨7, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
                  interval_cases e7
                  · skip
                    refine keep M [2, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                      · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                      · exact ⟨5, he6, by decide⟩
                      · exact ⟨6, he8, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, he7, by decide⟩
                  · exact absurd (by decide) hx7
                  · skip
                    refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨2, he7, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨8, he5, by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 3, 7, 9, 10] [1, 4, 5, 6, 8] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨3, he7, by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨8, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                  · skip
                    refine keep M [2, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                      · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                      · exact ⟨5, he6, by decide⟩
                      · exact ⟨6, he8, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨4, he7, by decide⟩
                  · skip
                    refine keep M [0, 2, 5, 7] [1, 3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨5, he7, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨6, he10, by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨6, he7, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨8, he5, by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · exact absurd rfl hn7
                  · exact absurd (by decide) hx7
                  · skip
                    refine keep M [0, 2, 6, 7, 9, 10] [1, 3, 4, 5, 8] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨9, he7, by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨8, he5, by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7, 10] [1, 3, 4, 5, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨10, he7, by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨8, he5, by decide⟩
                      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨6, he8, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨9, he5, by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 6, 7, 8] [1, 3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨6, he8, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨10, he5, by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
              · skip
                refine keep M [0, 2, 7, 8] [1, 3, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨7, he8, by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                  · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                  · exact ⟨6, he10, by decide⟩
              · exact absurd rfl hn8
              · skip
                obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                interval_cases e3
                · skip
                  refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                    · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                    · exact ⟨5, he6, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨0, he3, by decide⟩
                    · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · skip
                  refine keep M [0, 2, 5, 6, 7, 8, 9] [1, 3, 4] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨9, he8, by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨1, he3, by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · skip
                  obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                  interval_cases e5
                  · exact absurd (by decide) hx5
                  · skip
                    refine keep M [0, 2, 6, 7, 8, 9, 10] [1, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨9, he8, by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨1, he5, by decide⟩
                  · exact absurd (by decide) hx5
                  · skip
                    refine keep M [0, 2, 6, 7, 8, 9, 10] [1, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨9, he8, by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨3, he5, by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7, 8, 9, 10] [1, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨9, he8, by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨4, he5, by decide⟩
                  · exact absurd rfl hn5
                  · skip
                    refine keep M [0, 2, 7, 8, 9, 10] [1, 3, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨9, he8, by decide⟩
                      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨6, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                  · skip
                    obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                    interval_cases e0
                    · exact absurd rfl hn0
                    · exact absurd (by decide) hx0
                    · skip
                      refine keep M [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl
                        · exact ⟨2, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 3, 6, 9, 10] [1, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · skip
                      refine keep M [1, 2, 3, 5, 6, 7, 8, 9] [0, 4] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl
                        · exact ⟨4, he0, by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 5] [1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨5, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨6, he10, by decide⟩
                    · skip
                      refine keep M [0, 2, 6] [1, 3, 4, 5, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨6, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · exact absurd (by decide) hx0
                    · skip
                      refine keep M [0, 2, 3, 6, 8] [1, 4, 5, 7, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨8, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨2, he3, by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 6, 9, 10] [1, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨9, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨10, he0, by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨7, he5, by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
                    interval_cases e7
                    · skip
                      refine keep M [1, 2, 3, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, he7, by decide⟩
                    · exact absurd (by decide) hx7
                    · skip
                      refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨2, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 3, 6, 7] [1, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨2, he3, by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨3, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · skip
                      refine keep M [1, 2, 3, 5, 6, 8] [0, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                        · exact ⟨5, he6, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨4, he7, by decide⟩
                    · skip
                      refine keep M [0, 2, 5, 7] [1, 3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨5, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨6, he10, by decide⟩
                    · skip
                      refine keep M [0, 2, 6, 7] [1, 3, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨6, he7, by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                    · exact absurd rfl hn7
                    · exact absurd (by decide) hx7
                    · skip
                      refine keep M [0, 2, 6, 7, 9, 10] [1, 3, 4, 5, 8] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨9, he7, by decide⟩
                        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                    · skip
                      refine keep M [0, 2, 6, 7, 10] [1, 3, 4, 5, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl
                        · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                        · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                        · exact ⟨10, he7, by decide⟩
                        · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                      · intro v hv
                        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                        · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                        · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨8, he5, by decide⟩
                        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                        · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 3, 7, 8] [1, 4, 5, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨2, he3, by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨9, he5, by decide⟩
                      · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                  · skip
                    refine keep M [0, 2, 6, 7, 8, 9] [1, 3, 4, 5, 10] (by decide) (by decide) (by decide) ?_ ?_
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                      · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                      · exact ⟨9, he8, by decide⟩
                      · exact ⟨6, he9, by decide⟩
                    · intro v hv
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                      · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                      · exact ⟨10, he5, by decide⟩
                      · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
                · exact absurd rfl hn3
                · skip
                  refine keep M [0, 2, 5, 6, 7, 8, 9] [1, 3, 4] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨9, he8, by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨4, he3, by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact absurd (by decide) hx3
                · skip
                  refine keep M [0, 2, 5, 7, 8, 9, 10] [1, 3, 4, 6] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨9, he8, by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                    · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨6, he3, by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · skip
                  refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                    · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                    · exact ⟨5, he6, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨7, he3, by decide⟩
                    · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · skip
                  refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                    · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                    · exact ⟨5, he6, by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨8, he3, by decide⟩
                    · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact absurd (by decide) hx3
                · skip
                  refine keep M [0, 2, 5, 7, 8, 9] [1, 3, 4, 6, 10] (by decide) (by decide) (by decide) ?_ ?_
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                    · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
                    · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                    · exact ⟨9, he8, by decide⟩
                    · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                  · intro v hv
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                    · exact ⟨10, he3, by decide⟩
                    · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                    · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                    · exact ⟨6, he10, by decide⟩
              · skip
                refine keep M [0, 2, 7, 8, 10] [1, 3, 4, 6, 9] (by decide) (by decide) (by decide) ?_ ?_
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                  · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                  · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                  · exact ⟨10, he8, by decide⟩
                  · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
                · intro v hv
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                  · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                  · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                  · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                  · exact ⟨6, he9, by decide⟩
            · skip
              refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨5, he6, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨7, he9, by decide⟩
            · skip
              refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
                · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
                · exact ⟨5, he6, by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨8, he9, by decide⟩
            · exact absurd rfl hn9
            · exact absurd (by decide) hx9
          · skip
            refine keep M [0, 1, 2, 5, 7] [3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨3, he4, by decide⟩
              · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
              · exact ⟨6, he10, by decide⟩
          · exact absurd rfl hn4
          · skip
            obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
            interval_cases e5
            · exact absurd (by decide) hx5
            · skip
              refine keep M [0, 2, 3, 6, 7, 8, 9, 10] [1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, he5, by decide⟩
            · exact absurd (by decide) hx5
            · skip
              refine keep M [0, 1, 2, 6, 7, 8] [3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨2, he1, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, he4, by decide⟩
                · exact ⟨3, he5, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
            · skip
              refine keep M [0, 1, 2, 3, 9, 10] [4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨5, he4, by decide⟩
                · exact ⟨4, he5, by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · exact absurd rfl hn5
            · skip
              refine keep M [0, 1, 2, 3, 9, 10] [4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
                · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
                · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨5, he4, by decide⟩
                · exact ⟨6, he5, by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
            · skip
              refine keep M [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨2, he1, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, he4, by decide⟩
                · exact ⟨7, he5, by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
            · skip
              refine keep M [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨2, he1, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, he4, by decide⟩
                · exact ⟨8, he5, by decide⟩
                · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
                · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
                · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
            · skip
              refine keep M [0, 1, 2, 6, 7, 8] [3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨2, he1, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, he4, by decide⟩
                · exact ⟨9, he5, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
            · skip
              refine keep M [0, 1, 2, 6, 7, 8] [3, 4, 5, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨2, he1, by decide⟩
                · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
                · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
                · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
              · intro v hv
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, he4, by decide⟩
                · exact ⟨10, he5, by decide⟩
                · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
                · exact ⟨5, hN 10 (by norm_num) 5 (by decide), by decide⟩
          · skip
            refine keep M [0, 1, 2, 3, 9, 10] [4, 6] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
              · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨6, he4, by decide⟩
              · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
          · skip
            refine keep M [0, 1, 2] [3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨2, he1, by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨7, he4, by decide⟩
              · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
              · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
              · exact ⟨6, he10, by decide⟩
          · skip
            refine keep M [0, 1, 2, 5, 7] [3, 4, 6, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
              · exact ⟨8, he4, by decide⟩
              · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
              · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
              · exact ⟨6, he10, by decide⟩
          · skip
            refine keep M [0, 1, 2, 3, 5, 7, 8] [4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨9, he4, by decide⟩
              · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
              · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
              · exact ⟨6, he10, by decide⟩
          · skip
            refine keep M [0, 1, 2, 3, 5, 7, 8] [4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
              · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
              · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
              · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
              · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨10, he4, by decide⟩
              · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
              · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
              · exact ⟨6, he10, by decide⟩
        · skip
          refine keep M [2, 5] [0, 1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨5, he2, by decide⟩
            · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨6, he10, by decide⟩
        · exact absurd (by decide) hx2
        · skip
          refine keep M [2, 3, 7, 8, 9, 10] [0, 1, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨7, he2, by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
            · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
        · skip
          refine keep M [2, 3, 8, 9, 10] [0, 1, 4, 5, 6, 7] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, he2, by decide⟩
            · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
            · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
        · skip
          refine keep M [2, 9, 10] [0, 1, 3, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨9, he2, by decide⟩
            · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
            · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
        · skip
          refine keep M [2, 10] [0, 1, 3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨10, he2, by decide⟩
            · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
            · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
            · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
            · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
            · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
      · exact absurd (by decide) hx1
      · skip
        refine keep M [0, 2, 3, 5, 6, 7, 8, 9, 10] [1, 4] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
          · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨0, hN 6 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
          · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨4, he1, by decide⟩
          · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
      · exact absurd (by decide) hx1
      · skip
        refine keep M [0, 2, 3, 5, 7, 8, 9] [1, 4, 6, 10] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
          · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
          · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨6, he1, by decide⟩
          · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
          · exact ⟨6, he10, by decide⟩
      · skip
        refine keep M [2, 5, 6] [0, 1, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
          · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
          · exact ⟨5, he6, by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨7, he1, by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
      · skip
        refine keep M [2, 5, 6] [0, 1, 4, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
          · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
          · exact ⟨5, he6, by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨8, he1, by decide⟩
          · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
      · skip
        refine keep M [0, 2, 3, 5, 7, 8] [1, 4, 6, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
          · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
          · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨9, he1, by decide⟩
          · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
          · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
          · exact ⟨6, he10, by decide⟩
      · skip
        refine keep M [0, 2, 3, 5, 7, 8, 9] [1, 4, 6, 10] (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨7, hN 0 (by norm_num) 7 (by decide), by decide⟩
          · exact ⟨0, hN 2 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
          · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
          · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
          · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
          · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨10, he1, by decide⟩
          · exact ⟨1, hN 4 (by norm_num) 1 (by decide), by decide⟩
          · exact ⟨4, hN 6 (by norm_num) 4 (by decide), by decide⟩
          · exact ⟨6, he10, by decide⟩
    · skip
      refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨5, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨7, he10, by decide⟩
    · skip
      refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨5, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨8, he10, by decide⟩
    · skip
      refine keep M [2, 5, 6] [0, 1, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
        · exact ⟨2, hN 5 (by norm_num) 2 (by decide), by decide⟩
        · exact ⟨5, he6, by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
        · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
        · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
        · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
        · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
        · exact ⟨9, he10, by decide⟩
    · exact absurd rfl hn10
  · exact absurd rfl hn6
  · skip
    refine keep M [2, 3, 6, 7, 8, 9, 10] [0, 1, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
      · exact ⟨7, he6, by decide⟩
      · exact ⟨8, hN 7 (by norm_num) 8 (by decide), by decide⟩
      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
      · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
  · skip
    refine keep M [2, 3, 6, 8, 9, 10] [0, 1, 4, 5, 7] (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
      · exact ⟨9, hN 3 (by norm_num) 9 (by decide), by decide⟩
      · exact ⟨8, he6, by decide⟩
      · exact ⟨3, hN 8 (by norm_num) 3 (by decide), by decide⟩
      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨5, hN 1 (by norm_num) 5 (by decide), by decide⟩
      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
      · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
  · skip
    refine keep M [2, 6, 9, 10] [0, 1, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
      · exact ⟨9, he6, by decide⟩
      · exact ⟨10, hN 9 (by norm_num) 10 (by decide), by decide⟩
      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
      · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
  · skip
    refine keep M [2, 6, 10] [0, 1, 3, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨6, hN 2 (by norm_num) 6 (by decide), by decide⟩
      · exact ⟨10, he6, by decide⟩
      · exact ⟨2, hN 10 (by norm_num) 2 (by decide), by decide⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, hN 0 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨3, hN 1 (by norm_num) 3 (by decide), by decide⟩
      · exact ⟨5, hN 3 (by norm_num) 5 (by decide), by decide⟩
      · exact ⟨0, hN 4 (by norm_num) 0 (by decide), by decide⟩
      · exact ⟨0, hN 5 (by norm_num) 0 (by decide), by decide⟩
      · exact ⟨1, hN 7 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨1, hN 8 (by norm_num) 1 (by decide), by decide⟩
      · exact ⟨5, hN 9 (by norm_num) 5 (by decide), by decide⟩

end PEqualNP.Outside.L_lib_28765_aux

theorem PEqualNP.Outside.L_lib_28765 : (
  let N : List (List ℕ) := [[1, 7], [3, 5], [0, 6], [5, 9], [0, 1], [0, 2], [0, 4], [1, 8], [1, 3], [5, 10], [2, 5]]
  ∀ M : List (List ℕ), M.length = 11 →
    (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  exact PEqualNP.Outside.L_lib_28765_aux.main
