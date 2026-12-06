import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30761_aux

def N : List (List ℕ) := [[1, 2], [11, 12], [3, 13], [4, 5], [5, 14], [6, 15], [16, 17], [8, 18], [9, 10], [0, 10], [0, 19], [2, 3, 12], [2, 3], [3, 4], [5, 6], [6, 7], [7, 8, 17], [7, 8], [8, 9], [0, 1]]

theorem keep (M : List (List ℕ)) (A B : List ℕ) (hA : 7 ∈ A) (hB : 19 ∈ B) (hd : ∀ x ∈ A, x ∉ B)
    (sA : ∀ v ∈ A, ∃ y ∈ M.getD v [], y ∈ A) (sB : ∀ v ∈ B, ∃ y ∈ M.getD v [], y ∈ B) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 19 ∧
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
  have iA : ∀ i, f^[i] 7 ∈ A := by
    intro i; induction i with
    | zero => exact hA
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fA _ ih).2
  have iB : ∀ i, f^[i] 19 ∈ B := by
    intro i; induction i with
    | zero => exact hB
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fB _ ih).2
  refine ⟨fun i => f^[i] 7, fun i => f^[i] 19, rfl, rfl, fun i => ?_, fun i j h => ?_⟩
  · show f^[i + 1] 7 ∈ M.getD (f^[i] 7) [] ∧ f^[i + 1] 19 ∈ M.getD (f^[i] 19) []
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(fA _ (iA i)).1, (fB _ (iB i)).1⟩
  · have h' : f^[i] 7 = f^[j] 19 := h
    exact hd _ (iA i) (h' ▸ iB j)

theorem consX {M : List (List ℕ)} {X : List (ℕ × ℕ)} {v w : ℕ} (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 [])
    (h : w ∈ M.getD v []) : ∀ e ∈ (v, w) :: X, e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hX e he

theorem keep2 {M : List (List ℕ)} {X : List (ℕ × ℕ)} (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 [])
    (hN : ∀ v < 20, ∀ w ∈ N.getD v [], w ∈ M.getD v []) (A B : List ℕ)
    (hA : 7 ∈ A) (hB : 19 ∈ B) (hd : ∀ x ∈ A, x ∉ B)
    (cA : ∀ v ∈ A, v < 20 ∧ ∃ y ∈ A, y ∈ N.getD v [] ∨ (v, y) ∈ X)
    (cB : ∀ v ∈ B, v < 20 ∧ ∃ y ∈ B, y ∈ N.getD v [] ∨ (v, y) ∈ X) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 19 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  refine keep M A B hA hB hd (fun v hv => ?_) (fun v hv => ?_)
  · obtain ⟨hvn, y, hy, h⟩ := cA v hv
    exact ⟨y, h.elim (hN v hvn y) (hX (v, y)), hy⟩
  · obtain ⟨hvn, y, hy, h⟩ := cB v hv
    exact ⟨y, h.elim (hN v hvn y) (hX (v, y)), hy⟩

theorem extra (M : List (List ℕ)) (v : ℕ) (h2 : (N.getD v []).toFinset.card ≤ 2)
    (h : (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w, w ∈ M.getD v [] ∧ w < 20 ∧ w ≠ v ∧ w ∉ N.getD v [] := by
  by_contra hc
  have hsub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra hn
    exact hc ⟨w, hw, (h.2.1 w hw).1, (h.2.1 w hw).2, hn⟩
  have := Finset.card_le_card hsub
  omega

set_option maxHeartbeats 0 in
theorem main : ∀ M : List (List ℕ), M.length = 20 →
    (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 19 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  have hN : ∀ v < 20, ∀ w ∈ N.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hX : ∀ e ∈ ([] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 [] := by simp
  obtain ⟨e14, he14, hl14, hn14, hx14⟩ := extra M 14 (by decide) (hM 14 (by norm_num))
  interval_cases e14
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 13, 14, 18] [1, 3, 5, 6, 8, 10, 11, 12, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he14
    obtain ⟨e13, he13, hl13, hn13, hx13⟩ := extra M 13 (by decide) (hM 13 (by norm_num))
    interval_cases e13
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 6, 7, 8, 9, 13, 16] [1, 2, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 10] [1, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 11] [1, 3, 4, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 12] [1, 3, 4, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 15] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 17] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 18] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 14, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 13, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 14, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd (by decide) hx13
    · exact absurd (by decide) hx13
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 6, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 10, 13] [1, 3, 4, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 11, 13] [1, 3, 4, 10, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 12, 13] [1, 3, 4, 10, 11, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd rfl hn13
    · have hX := consX hX he13
      obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by decide) (hM 4 (by norm_num))
      interval_cases e4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd rfl hn4
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 7, 9, 13, 14, 15, 18] [1, 3, 4, 6, 8, 10, 11, 12, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 9, 13, 14, 16, 18] [1, 3, 4, 8, 10, 11, 12, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 15, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 16, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 17, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 15] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 17] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 18] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 6, 7, 8, 9, 13, 16] [1, 2, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 10] [1, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 11] [1, 3, 4, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 12] [1, 3, 4, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 15] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 17] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 18] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 14, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 13, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 14, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 13, 14, 18] [1, 3, 5, 6, 8, 10, 11, 12, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he14
    obtain ⟨e13, he13, hl13, hn13, hx13⟩ := extra M 13 (by decide) (hM 13 (by norm_num))
    interval_cases e13
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 7, 9, 13, 15, 18] [1, 2, 4, 6, 8, 10, 11, 12, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 10] [1, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 11] [1, 3, 4, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 12] [1, 3, 4, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 7, 9, 13, 15, 18] [1, 2, 6, 8, 10, 11, 12, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 15] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 17] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 18] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 14, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 13, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 14, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd (by decide) hx13
    · exact absurd (by decide) hx13
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 6, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 10, 13] [1, 3, 4, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 11, 13] [1, 3, 4, 10, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 12, 13] [1, 3, 4, 10, 11, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd rfl hn13
    · have hX := consX hX he13
      obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by decide) (hM 4 (by norm_num))
      interval_cases e4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd rfl hn4
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 7, 9, 13, 14, 15, 18] [1, 3, 4, 6, 8, 10, 11, 12, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 9, 13, 14, 16, 18] [1, 3, 4, 8, 10, 11, 12, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 15, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 16, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 17, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 15] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 17] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 18] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 7, 9, 13, 15, 18] [1, 2, 4, 6, 8, 10, 11, 12, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 10] [1, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 11] [1, 3, 4, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 12] [1, 3, 4, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 7, 9, 13, 15, 18] [1, 2, 6, 8, 10, 11, 12, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 15] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 17] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 18] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 14, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 13, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 14, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 13, 14, 18] [1, 3, 5, 6, 8, 10, 11, 12, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact absurd (by decide) hx14
  · exact absurd (by decide) hx14
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 13, 14, 18] [1, 3, 5, 6, 8, 10, 11, 12, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he14
    obtain ⟨e13, he13, hl13, hn13, hx13⟩ := extra M 13 (by decide) (hM 13 (by norm_num))
    interval_cases e13
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 9, 13, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 6, 7, 9, 13, 16, 18] [1, 2, 4, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 13, 16, 18] [1, 2, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 13, 16, 18] [1, 2, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 15, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 16, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 17, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 14] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 13, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 9, 13, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd (by decide) hx13
    · exact absurd (by decide) hx13
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 5, 6, 7, 9, 13, 16, 18] [1, 3, 4, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 6, 7, 9, 13, 16, 18] [1, 3, 4, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 9, 13, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by decide) (hM 4 (by norm_num))
      interval_cases e4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd rfl hn4
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
        interval_cases e0
        · exact absurd rfl hn0
        · exact absurd (by decide) hx0
        · exact absurd (by decide) hx0
        · have hX := consX hX he0
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 16, 18] [1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 4, 5, 6, 7, 9, 16, 18] [1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 5, 6, 7, 9, 16, 18] [1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 6, 7, 9, 16, 18] [1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
          interval_cases e2
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn2
          · exact absurd (by decide) hx2
          · have hX := consX hX he2
            obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by decide) (hM 9 (by norm_num))
            interval_cases e9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 9, 11, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [3, 4, 5, 6, 7, 9, 16, 18] [0, 1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [4, 5, 6, 7, 9, 16, 18] [0, 1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [5, 6, 7, 9, 16, 18] [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [6, 7, 9, 16, 18] [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
              interval_cases e15
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx15
              · exact absurd (by decide) hx15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                obtain ⟨e18, he18, hl18, hn18, hx18⟩ := extra M 18 (by decide) (hM 18 (by norm_num))
                interval_cases e18
                · have hX := consX hX he18
                  exact keep2 hX hN [0, 2, 4, 6, 7, 13, 14, 16, 18] [1, 3, 5, 8, 9, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 11, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [3, 4, 5, 6, 7, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [4, 5, 6, 7, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [5, 6, 7, 16, 18] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [6, 7, 16, 18] [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx18
                · exact absurd (by decide) hx18
                · have hX := consX hX he18
                  exact keep2 hX hN [0, 2, 4, 6, 7, 10, 13, 14, 16, 18] [1, 3, 5, 8, 9, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 11, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 12, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [3, 4, 5, 6, 7, 13, 16, 18] [0, 8, 9, 10, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [5, 6, 7, 14, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn18
                · have hX := consX hX he18
                  obtain ⟨e17, he17, hl17, hn17, hx17⟩ := extra M 17 (by decide) (hM 17 (by norm_num))
                  interval_cases e17
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx17
                  · exact absurd (by decide) hx17
                  · have hX := consX hX he17
                    obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by decide) (hM 8 (by norm_num))
                    interval_cases e8
                    · have hX := consX hX he8
                      exact keep2 hX hN [0, 7, 8] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [1, 3, 5, 7, 8, 11, 15] [0, 2, 4, 6, 9, 10, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8, 13] [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [3, 5, 7, 8, 15] [0, 1, 2, 4, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [4, 7, 8, 14] [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [5, 7, 8, 15] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [6, 7, 8, 16] [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · exact absurd rfl hn8
                    · exact absurd (by decide) hx8
                    · exact absurd (by decide) hx8
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8, 11, 13] [0, 1, 3, 4, 5, 6, 9, 10, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8, 12, 13] [0, 1, 3, 4, 5, 6, 9, 10, 11, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 13] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 14] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 15] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 16] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 17] [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 18] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
                      interval_cases e10
                      · exact absurd (by decide) hx10
                      · have hX := consX hX he10
                        exact keep2 hX hN [1, 3, 5, 7, 8, 10, 11, 15] [0, 2, 4, 6, 9, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10, 13] [0, 1, 3, 4, 5, 6, 9, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [3, 5, 7, 8, 10, 15] [0, 1, 2, 4, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [4, 7, 8, 10, 14] [0, 1, 2, 3, 5, 6, 9, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [5, 7, 8, 10, 15] [0, 1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [6, 7, 8, 10, 16] [0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 9, 10, 18] [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact absurd rfl hn10
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10, 11, 13] [0, 1, 3, 4, 5, 6, 9, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10, 12, 13] [0, 1, 3, 4, 5, 6, 9, 11, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 13] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 14] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 15] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 16] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 17] [0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 18] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact absurd (by decide) hx10
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn17
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                obtain ⟨e18, he18, hl18, hn18, hx18⟩ := extra M 18 (by decide) (hM 18 (by norm_num))
                interval_cases e18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [6, 7, 16, 18] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx18
                · exact absurd (by decide) hx18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 11, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 12, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [3, 4, 5, 6, 7, 9, 13, 16, 18] [0, 8, 10, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [5, 6, 7, 9, 14, 16, 18] [0, 1, 2, 8, 10, 11, 12, 13, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
              interval_cases e15
              · have hX := consX hX he15
                obtain ⟨e17, he17, hl17, hn17, hx17⟩ := extra M 17 (by decide) (hM 17 (by norm_num))
                interval_cases e17
                · have hX := consX hX he17
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
                  interval_cases e10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [1, 3, 5, 7, 8, 9, 10, 11, 15] [0, 2, 4, 6, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10, 13] [0, 1, 3, 4, 5, 6, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [3, 5, 7, 8, 9, 10, 15] [0, 1, 2, 4, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [4, 7, 8, 9, 10, 14] [0, 1, 2, 3, 5, 6, 11, 12, 13, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [5, 7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10, 11, 13] [0, 1, 3, 4, 5, 6, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10, 12, 13] [0, 1, 3, 4, 5, 6, 11, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 13] [0, 1, 2, 3, 4, 5, 6, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx17
                · exact absurd (by decide) hx17
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn17
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx15
              · exact absurd (by decide) hx15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 5, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by decide) (hM 9 (by norm_num))
            interval_cases e9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 9, 11, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [3, 4, 5, 6, 7, 9, 16, 18] [0, 1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [4, 5, 6, 7, 9, 16, 18] [0, 1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [5, 6, 7, 9, 16, 18] [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [6, 7, 9, 16, 18] [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
              interval_cases e15
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx15
              · exact absurd (by decide) hx15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                obtain ⟨e18, he18, hl18, hn18, hx18⟩ := extra M 18 (by decide) (hM 18 (by norm_num))
                interval_cases e18
                · have hX := consX hX he18
                  exact keep2 hX hN [0, 2, 4, 6, 7, 13, 14, 16, 18] [1, 3, 5, 8, 9, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 11, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [3, 4, 5, 6, 7, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [4, 5, 6, 7, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [5, 6, 7, 16, 18] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [6, 7, 16, 18] [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx18
                · exact absurd (by decide) hx18
                · have hX := consX hX he18
                  exact keep2 hX hN [0, 2, 4, 6, 7, 10, 13, 14, 16, 18] [1, 3, 5, 8, 9, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 11, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 12, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [3, 4, 5, 6, 7, 13, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [5, 6, 7, 14, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn18
                · have hX := consX hX he18
                  obtain ⟨e17, he17, hl17, hn17, hx17⟩ := extra M 17 (by decide) (hM 17 (by norm_num))
                  interval_cases e17
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx17
                  · exact absurd (by decide) hx17
                  · have hX := consX hX he17
                    obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by decide) (hM 8 (by norm_num))
                    interval_cases e8
                    · have hX := consX hX he8
                      exact keep2 hX hN [0, 7, 8] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [1, 3, 5, 7, 8, 11, 15] [0, 2, 4, 6, 9, 10, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8] [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [3, 5, 7, 8, 15] [0, 1, 2, 4, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [4, 7, 8, 14] [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [5, 7, 8, 15] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [6, 7, 8, 16] [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · exact absurd rfl hn8
                    · exact absurd (by decide) hx8
                    · exact absurd (by decide) hx8
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8, 11] [0, 1, 3, 4, 5, 6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8, 12] [0, 1, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 13] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 14] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 15] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 16] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 17] [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 18] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
                      interval_cases e10
                      · exact absurd (by decide) hx10
                      · have hX := consX hX he10
                        exact keep2 hX hN [1, 3, 5, 7, 8, 10, 11, 15] [0, 2, 4, 6, 9, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10] [0, 1, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [3, 5, 7, 8, 10, 15] [0, 1, 2, 4, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [4, 7, 8, 10, 14] [0, 1, 2, 3, 5, 6, 9, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [5, 7, 8, 10, 15] [0, 1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [6, 7, 8, 10, 16] [0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 9, 10, 18] [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact absurd rfl hn10
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10, 11] [0, 1, 3, 4, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10, 12] [0, 1, 3, 4, 5, 6, 9, 11, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 13] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 14] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 15] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 16] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 17] [0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 18] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact absurd (by decide) hx10
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn17
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                obtain ⟨e18, he18, hl18, hn18, hx18⟩ := extra M 18 (by decide) (hM 18 (by norm_num))
                interval_cases e18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [6, 7, 16, 18] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx18
                · exact absurd (by decide) hx18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 11, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 12, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [3, 4, 5, 6, 7, 9, 13, 16, 18] [0, 1, 2, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [5, 6, 7, 9, 14, 16, 18] [0, 1, 2, 8, 10, 11, 12, 13, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
              interval_cases e15
              · have hX := consX hX he15
                obtain ⟨e17, he17, hl17, hn17, hx17⟩ := extra M 17 (by decide) (hM 17 (by norm_num))
                interval_cases e17
                · have hX := consX hX he17
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
                  interval_cases e10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [1, 3, 5, 7, 8, 9, 10, 11, 15] [0, 2, 4, 6, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10] [0, 1, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [3, 5, 7, 8, 9, 10, 15] [0, 1, 2, 4, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [4, 7, 8, 9, 10, 14] [0, 1, 2, 3, 5, 6, 11, 12, 13, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [5, 7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10, 11] [0, 1, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10, 12] [0, 1, 3, 4, 5, 6, 11, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 13] [0, 1, 2, 3, 4, 5, 6, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx17
                · exact absurd (by decide) hx17
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn17
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx15
              · exact absurd (by decide) hx15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx2
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 5, 7, 9, 14, 15, 18] [1, 3, 4, 6, 8, 10, 11, 12, 13, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 15, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 16, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 17, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by decide) (hM 8 (by norm_num))
          interval_cases e8
          · have hX := consX hX he8
            obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by decide) (hM 9 (by norm_num))
            interval_cases e9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [4, 5, 6, 7, 8, 9, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [5, 6, 7, 8, 9, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [6, 7, 8, 9, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 11, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 12, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 13] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 14] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 15] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 17] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 18] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
              interval_cases e15
              · have hX := consX hX he15
                obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
                interval_cases e10
                · exact absurd (by decide) hx10
                · have hX := consX hX he10
                  exact keep2 hX hN [1, 3, 4, 5, 6, 7, 9, 10, 11, 16, 18] [0, 2, 8, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [2, 7, 8, 9, 10, 13] [0, 1, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [3, 4, 5, 6, 7, 9, 10, 16, 18] [0, 1, 2, 8, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [4, 7, 8, 9, 10, 14] [0, 1, 2, 3, 5, 11, 12, 13, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [5, 6, 7, 9, 10, 16, 18] [0, 1, 2, 3, 4, 8, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn10
                · have hX := consX hX he10
                  exact keep2 hX hN [2, 7, 8, 9, 10, 11, 13] [0, 1, 3, 4, 5, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [2, 7, 8, 9, 10, 12, 13] [0, 1, 3, 4, 5, 11, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10, 13] [0, 1, 2, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 3, 4, 5, 11, 12, 13, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 9, 10, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx10
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx15
              · exact absurd (by decide) hx15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 11, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [3, 4, 5, 6, 7, 8, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [4, 5, 6, 7, 8, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [5, 6, 7, 8, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [6, 7, 8, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn8
          · exact absurd (by decide) hx8
          · exact absurd (by decide) hx8
          · have hX := consX hX he8
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 11, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 12, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 13] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 14] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 15] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 17] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 18] [0, 9, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 7, 9, 10, 18] [1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 11, 16, 18] [1, 2, 8, 10, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 12, 16, 18] [1, 2, 8, 10, 11, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
          interval_cases e2
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9, 13] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn2
          · exact absurd (by decide) hx2
          · have hX := consX hX he2
            exact keep2 hX hN [0, 3, 5, 6, 7, 9, 13, 16, 18] [1, 2, 4, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 5, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 13, 16, 18] [1, 2, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9, 13] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9, 13] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9, 13] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx2
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 5, 7, 9, 14, 15, 18] [1, 3, 4, 6, 8, 10, 11, 12, 13, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 15, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 16, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 17, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9, 13] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 5, 6, 7, 9, 14, 16, 18] [1, 2, 8, 10, 11, 12, 13, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 15, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 16, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 17, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
          interval_cases e10
          · exact absurd (by decide) hx10
          · have hX := consX hX he10
            exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn10
          · have hX := consX hX he10
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 13] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 14] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 15] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 17] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 18] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx10
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
        interval_cases e0
        · exact absurd rfl hn0
        · exact absurd (by decide) hx0
        · exact absurd (by decide) hx0
        · have hX := consX hX he0
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 16, 18] [1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 4, 5, 6, 7, 9, 16, 18] [1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 5, 6, 7, 9, 16, 18] [1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 6, 7, 9, 16, 18] [1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
          interval_cases e2
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn2
          · exact absurd (by decide) hx2
          · have hX := consX hX he2
            obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by decide) (hM 9 (by norm_num))
            interval_cases e9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 9, 11, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [3, 4, 5, 6, 7, 9, 16, 18] [0, 1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [4, 5, 6, 7, 9, 16, 18] [0, 1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [5, 6, 7, 9, 16, 18] [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [6, 7, 9, 16, 18] [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
              interval_cases e15
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx15
              · exact absurd (by decide) hx15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                obtain ⟨e18, he18, hl18, hn18, hx18⟩ := extra M 18 (by decide) (hM 18 (by norm_num))
                interval_cases e18
                · have hX := consX hX he18
                  exact keep2 hX hN [0, 2, 4, 6, 7, 13, 14, 16, 18] [1, 3, 5, 8, 9, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 11, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [3, 4, 5, 6, 7, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [4, 5, 6, 7, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [5, 6, 7, 16, 18] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [6, 7, 16, 18] [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx18
                · exact absurd (by decide) hx18
                · have hX := consX hX he18
                  exact keep2 hX hN [0, 2, 4, 6, 7, 10, 13, 14, 16, 18] [1, 3, 5, 8, 9, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 11, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 12, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [3, 4, 5, 6, 7, 13, 16, 18] [0, 8, 9, 10, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [5, 6, 7, 14, 16, 18] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn18
                · have hX := consX hX he18
                  obtain ⟨e17, he17, hl17, hn17, hx17⟩ := extra M 17 (by decide) (hM 17 (by norm_num))
                  interval_cases e17
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx17
                  · exact absurd (by decide) hx17
                  · have hX := consX hX he17
                    obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by decide) (hM 8 (by norm_num))
                    interval_cases e8
                    · have hX := consX hX he8
                      exact keep2 hX hN [0, 7, 8] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [1, 3, 5, 7, 8, 11, 15] [0, 2, 4, 6, 9, 10, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8, 13] [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [3, 5, 7, 8, 15] [0, 1, 2, 4, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [4, 7, 8] [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [5, 7, 8, 15] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [6, 7, 8, 16] [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · exact absurd rfl hn8
                    · exact absurd (by decide) hx8
                    · exact absurd (by decide) hx8
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8, 11, 13] [0, 1, 3, 4, 5, 6, 9, 10, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8, 12, 13] [0, 1, 3, 4, 5, 6, 9, 10, 11, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 13] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 14] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 15] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 16] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 17] [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 18] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
                      interval_cases e10
                      · exact absurd (by decide) hx10
                      · have hX := consX hX he10
                        exact keep2 hX hN [1, 3, 5, 7, 8, 10, 11, 15] [0, 2, 4, 6, 9, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10, 13] [0, 1, 3, 4, 5, 6, 9, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [3, 5, 7, 8, 10, 15] [0, 1, 2, 4, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [4, 7, 8, 10] [0, 1, 2, 3, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [5, 7, 8, 10, 15] [0, 1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [6, 7, 8, 10, 16] [0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 9, 10, 18] [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact absurd rfl hn10
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10, 11, 13] [0, 1, 3, 4, 5, 6, 9, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10, 12, 13] [0, 1, 3, 4, 5, 6, 9, 11, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 13] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 14] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 15] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 16] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 17] [0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 18] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact absurd (by decide) hx10
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn17
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                obtain ⟨e18, he18, hl18, hn18, hx18⟩ := extra M 18 (by decide) (hM 18 (by norm_num))
                interval_cases e18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [6, 7, 16, 18] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx18
                · exact absurd (by decide) hx18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 11, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 12, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [3, 4, 5, 6, 7, 9, 13, 16, 18] [0, 8, 10, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [5, 6, 7, 9, 14, 16, 18] [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
              interval_cases e15
              · have hX := consX hX he15
                obtain ⟨e17, he17, hl17, hn17, hx17⟩ := extra M 17 (by decide) (hM 17 (by norm_num))
                interval_cases e17
                · have hX := consX hX he17
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
                  interval_cases e10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [1, 3, 5, 7, 8, 9, 10, 11, 15] [0, 2, 4, 6, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10, 13] [0, 1, 3, 4, 5, 6, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [3, 5, 7, 8, 9, 10, 15] [0, 1, 2, 4, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [4, 7, 8, 9, 10] [0, 1, 2, 3, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [5, 7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10, 11, 13] [0, 1, 3, 4, 5, 6, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10, 12, 13] [0, 1, 3, 4, 5, 6, 11, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 13] [0, 1, 2, 3, 4, 5, 6, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx17
                · exact absurd (by decide) hx17
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn17
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx15
              · exact absurd (by decide) hx15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 5, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by decide) (hM 9 (by norm_num))
            interval_cases e9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 9, 11, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [3, 4, 5, 6, 7, 9, 16, 18] [0, 1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [4, 5, 6, 7, 9, 16, 18] [0, 1, 2, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [5, 6, 7, 9, 16, 18] [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [6, 7, 9, 16, 18] [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
              interval_cases e15
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx15
              · exact absurd (by decide) hx15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                obtain ⟨e18, he18, hl18, hn18, hx18⟩ := extra M 18 (by decide) (hM 18 (by norm_num))
                interval_cases e18
                · have hX := consX hX he18
                  exact keep2 hX hN [0, 2, 4, 6, 7, 13, 14, 16, 18] [1, 3, 5, 8, 9, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 11, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [3, 4, 5, 6, 7, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [4, 5, 6, 7, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [5, 6, 7, 16, 18] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [6, 7, 16, 18] [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx18
                · exact absurd (by decide) hx18
                · have hX := consX hX he18
                  exact keep2 hX hN [0, 2, 4, 6, 7, 10, 13, 14, 16, 18] [1, 3, 5, 8, 9, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 11, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [2, 3, 4, 5, 6, 7, 12, 16, 18] [0, 8, 9, 10, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [3, 4, 5, 6, 7, 13, 16, 18] [0, 1, 2, 8, 9, 10, 11, 12, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [5, 6, 7, 14, 16, 18] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn18
                · have hX := consX hX he18
                  obtain ⟨e17, he17, hl17, hn17, hx17⟩ := extra M 17 (by decide) (hM 17 (by norm_num))
                  interval_cases e17
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx17
                  · exact absurd (by decide) hx17
                  · have hX := consX hX he17
                    obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by decide) (hM 8 (by norm_num))
                    interval_cases e8
                    · have hX := consX hX he8
                      exact keep2 hX hN [0, 7, 8] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [1, 3, 5, 7, 8, 11, 15] [0, 2, 4, 6, 9, 10, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8] [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [3, 5, 7, 8, 15] [0, 1, 2, 4, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [4, 7, 8] [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [5, 7, 8, 15] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [6, 7, 8, 16] [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · exact absurd rfl hn8
                    · exact absurd (by decide) hx8
                    · exact absurd (by decide) hx8
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8, 11] [0, 1, 3, 4, 5, 6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [2, 7, 8, 12] [0, 1, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 13] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 14] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 15] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 16] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 17] [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      exact keep2 hX hN [7, 8, 18] [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he8
                      obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
                      interval_cases e10
                      · exact absurd (by decide) hx10
                      · have hX := consX hX he10
                        exact keep2 hX hN [1, 3, 5, 7, 8, 10, 11, 15] [0, 2, 4, 6, 9, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10] [0, 1, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [3, 5, 7, 8, 10, 15] [0, 1, 2, 4, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [4, 7, 8, 10] [0, 1, 2, 3, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [5, 7, 8, 10, 15] [0, 1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [6, 7, 8, 10, 16] [0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 9, 10, 18] [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact absurd rfl hn10
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10, 11] [0, 1, 3, 4, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [2, 7, 8, 10, 12] [0, 1, 3, 4, 5, 6, 9, 11, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 13] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 14] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 15] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 16] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 17] [0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · have hX := consX hX he10
                        exact keep2 hX hN [7, 8, 10, 18] [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact absurd (by decide) hx10
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn17
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he17
                    exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                obtain ⟨e18, he18, hl18, hn18, hx18⟩ := extra M 18 (by decide) (hM 18 (by norm_num))
                interval_cases e18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [6, 7, 16, 18] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx18
                · exact absurd (by decide) hx18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn18
                · have hX := consX hX he18
                  exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 11, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 5, 6, 7, 9, 12, 16, 18] [0, 8, 10, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [3, 4, 5, 6, 7, 9, 13, 16, 18] [0, 1, 2, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [5, 6, 7, 9, 14, 16, 18] [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 16, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 17, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 9, 18] [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
              interval_cases e15
              · have hX := consX hX he15
                obtain ⟨e17, he17, hl17, hn17, hx17⟩ := extra M 17 (by decide) (hM 17 (by norm_num))
                interval_cases e17
                · have hX := consX hX he17
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
                  interval_cases e10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [1, 3, 5, 7, 8, 9, 10, 11, 15] [0, 2, 4, 6, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10] [0, 1, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [3, 5, 7, 8, 9, 10, 15] [0, 1, 2, 4, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [4, 7, 8, 9, 10] [0, 1, 2, 3, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [5, 7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10, 11] [0, 1, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 7, 8, 9, 10, 12] [0, 1, 3, 4, 5, 6, 11, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 13] [0, 1, 2, 3, 4, 5, 6, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx17
                · exact absurd (by decide) hx17
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn17
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he17
                  exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx15
              · exact absurd (by decide) hx15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx2
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 5, 6, 7, 9, 14, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 15, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 16, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 17, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by decide) (hM 8 (by norm_num))
          interval_cases e8
          · have hX := consX hX he8
            obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by decide) (hM 9 (by norm_num))
            interval_cases e9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [1, 2, 3, 4, 7, 8, 9, 11] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 7, 8, 9] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [3, 4, 7, 8, 9] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [4, 7, 8, 9] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [5, 6, 7, 8, 9, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [6, 7, 8, 9, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 7, 8, 9, 11] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [2, 3, 4, 7, 8, 9, 12] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 13] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 14] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 15] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 17] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [7, 8, 9, 18] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
              interval_cases e15
              · have hX := consX hX he15
                obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
                interval_cases e10
                · exact absurd (by decide) hx10
                · have hX := consX hX he10
                  exact keep2 hX hN [1, 3, 4, 5, 6, 7, 9, 10, 11, 16, 18] [0, 2, 8, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [2, 7, 8, 9, 10, 13] [0, 1, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [3, 4, 5, 6, 7, 9, 10, 16, 18] [0, 1, 2, 8, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [4, 7, 8, 9, 10] [0, 1, 2, 3, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [5, 6, 7, 9, 10, 16, 18] [0, 1, 2, 3, 4, 8, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn10
                · have hX := consX hX he10
                  exact keep2 hX hN [2, 7, 8, 9, 10, 11, 13] [0, 1, 3, 4, 5, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [2, 7, 8, 9, 10, 12, 13] [0, 1, 3, 4, 5, 11, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10, 13] [0, 1, 2, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 3, 4, 5, 11, 12, 13, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 9, 10, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he10
                  exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx10
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx15
              · exact absurd (by decide) hx15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn15
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he15
                exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 5, 10, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [1, 2, 3, 4, 7, 8, 11] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [2, 3, 4, 7, 8] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [3, 4, 7, 8] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [4, 7, 8] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [5, 6, 7, 8, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [6, 7, 8, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn8
          · exact absurd (by decide) hx8
          · exact absurd (by decide) hx8
          · have hX := consX hX he8
            exact keep2 hX hN [2, 3, 4, 7, 8, 11] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [2, 3, 4, 7, 8, 12] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 13] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 14] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 15] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 17] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [7, 8, 18] [0, 9, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 7, 9, 10, 18] [1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 11, 16, 18] [1, 2, 8, 10, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 12, 16, 18] [1, 2, 8, 10, 11, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
          interval_cases e2
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9, 13] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn2
          · exact absurd (by decide) hx2
          · have hX := consX hX he2
            exact keep2 hX hN [0, 3, 5, 6, 7, 9, 13, 16, 18] [1, 2, 4, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 5, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 13, 16, 18] [1, 2, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9, 13] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9, 13] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9, 13] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx2
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 5, 6, 7, 9, 14, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 15, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 16, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 17, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he2
            exact keep2 hX hN [0, 7, 8, 9, 13] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 5, 6, 7, 9, 14, 16, 18] [1, 2, 3, 4, 8, 10, 11, 12, 13, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 15, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 16, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 17, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 7, 9, 18] [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
          interval_cases e10
          · exact absurd (by decide) hx10
          · have hX := consX hX he10
            exact keep2 hX hN [1, 2, 3, 4, 7, 8, 9, 10, 11] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [2, 3, 4, 7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [3, 4, 7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [4, 7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn10
          · have hX := consX hX he10
            exact keep2 hX hN [2, 3, 4, 7, 8, 9, 10, 11] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [2, 3, 4, 7, 8, 9, 10, 12] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 13] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 14] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 15] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 17] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he10
            exact keep2 hX hN [7, 8, 9, 10, 18] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx10
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 15, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 16, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 17, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 9, 13, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by decide) (hM 8 (by norm_num))
        interval_cases e8
        · have hX := consX hX he8
          obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by decide) (hM 9 (by norm_num))
          interval_cases e9
          · exact absurd (by decide) hx9
          · have hX := consX hX he9
            exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16] [0, 10, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 16] [0, 10, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 16] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [4, 5, 6, 7, 8, 9, 16] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [5, 6, 7, 8, 9, 16] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [6, 7, 8, 9, 16] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn9
          · exact absurd (by decide) hx9
          · have hX := consX hX he9
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 11, 16] [0, 10, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 12, 16] [0, 10, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 13, 16] [0, 10, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9, 14] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9, 15] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9, 16] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9, 17] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9, 18] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
            interval_cases e15
            · have hX := consX hX he15
              obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
              interval_cases e10
              · exact absurd (by decide) hx10
              · have hX := consX hX he10
                exact keep2 hX hN [1, 3, 5, 6, 7, 9, 10, 11, 16, 18] [0, 2, 4, 8, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [2, 7, 8, 9, 10, 13] [0, 1, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [3, 5, 6, 7, 9, 10, 16, 18] [0, 1, 2, 4, 8, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [4, 7, 8, 9, 10, 14] [0, 1, 2, 3, 5, 11, 12, 13, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [5, 6, 7, 9, 10, 16, 18] [0, 1, 2, 3, 4, 8, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn10
              · have hX := consX hX he10
                exact keep2 hX hN [2, 7, 8, 9, 10, 11, 13] [0, 1, 3, 4, 5, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [2, 7, 8, 9, 10, 12, 13] [0, 1, 3, 4, 5, 11, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10, 13] [0, 1, 2, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 3, 4, 5, 11, 12, 13, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 9, 10, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx10
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 7, 8, 9, 13, 14] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 7, 8, 9, 13, 14] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 7, 8, 9, 10, 13] [1, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 7, 8, 9, 13, 14] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx15
            · exact absurd (by decide) hx15
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 7, 8, 9, 13, 14] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 7, 8, 9, 13, 14] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 7, 8, 9, 13, 14] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 7, 8, 9, 10, 13] [1, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn15
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 7, 8, 9, 13, 14] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 11, 16] [0, 9, 10, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 16] [0, 9, 10, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 16] [0, 1, 2, 9, 10, 11, 12, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [4, 5, 6, 7, 8, 16] [0, 1, 2, 9, 10, 11, 12, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [5, 6, 7, 8, 16] [0, 1, 2, 9, 10, 11, 12, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [6, 7, 8, 16] [0, 1, 2, 9, 10, 11, 12, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [7, 8] [0, 1, 2, 9, 10, 11, 12, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn8
        · exact absurd (by decide) hx8
        · exact absurd (by decide) hx8
        · have hX := consX hX he8
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 11, 16] [0, 9, 10, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 12, 16] [0, 9, 10, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 13, 16] [0, 9, 10, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [7, 8, 14] [0, 1, 2, 9, 10, 11, 12, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [7, 8, 15] [0, 1, 2, 9, 10, 11, 12, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [7, 8, 16] [0, 1, 2, 9, 10, 11, 12, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [7, 8, 17] [0, 1, 2, 9, 10, 11, 12, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [7, 8, 18] [0, 1, 2, 9, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [0, 2, 7, 9, 10, 13, 18] [1, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 6, 7, 9, 13, 16, 18] [1, 2, 4, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 13, 16, 18] [1, 2, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 13, 16, 18] [1, 2, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 15, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 16, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 17, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 14] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 13] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 14] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 9, 11, 13, 18] [1, 3, 4, 5, 6, 8, 10, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 9, 12, 13, 18] [1, 3, 4, 5, 6, 8, 10, 11, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd rfl hn13
    · have hX := consX hX he13
      obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by decide) (hM 4 (by norm_num))
      interval_cases e4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13, 14] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13, 14] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd rfl hn4
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 7, 9, 13, 14, 15, 18] [1, 3, 4, 6, 8, 10, 11, 12, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 9, 13, 14, 16, 18] [1, 3, 4, 8, 10, 11, 12, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13, 14] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13, 14] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13, 14] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 15, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 16, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 17, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 7, 8, 9, 13, 14] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 9, 13, 15, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 9, 13, 16, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 9, 13, 17, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 9, 13, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 6, 7, 9, 13, 16, 18] [1, 2, 4, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 9, 16, 18] [1, 3, 4, 8, 10, 11, 12, 13, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 13, 16, 18] [1, 2, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 9, 13, 16, 18] [1, 2, 8, 10, 11, 12, 14, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 15, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 16, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 17, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 9, 18] [1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 14] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 13, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 13, 14, 18] [1, 3, 5, 6, 8, 10, 11, 12, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he14
    obtain ⟨e13, he13, hl13, hn13, hx13⟩ := extra M 13 (by decide) (hM 13 (by norm_num))
    interval_cases e13
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 6, 7, 8, 9, 13, 16] [1, 2, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 11] [1, 3, 4, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 12] [1, 3, 4, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 15] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 17] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 18] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 14, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 13, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd (by decide) hx13
    · exact absurd (by decide) hx13
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 6, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by decide) (hM 8 (by norm_num))
        interval_cases e8
        · have hX := consX hX he8
          obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by decide) (hM 9 (by norm_num))
          interval_cases e9
          · exact absurd (by decide) hx9
          · have hX := consX hX he9
            exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16] [0, 10, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 16] [0, 10, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 16] [0, 1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [4, 5, 6, 7, 8, 9, 16] [0, 1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [5, 6, 7, 8, 9, 16] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [6, 7, 8, 9, 16] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn9
          · exact absurd (by decide) hx9
          · have hX := consX hX he9
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 11, 16] [0, 10, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 12, 16] [0, 10, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 13, 16] [0, 10, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [5, 6, 7, 8, 9, 14, 16] [0, 1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9, 15] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9, 16] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9, 17] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            exact keep2 hX hN [7, 8, 9, 18] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he9
            obtain ⟨e15, he15, hl15, hn15, hx15⟩ := extra M 15 (by decide) (hM 15 (by norm_num))
            interval_cases e15
            · have hX := consX hX he15
              obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
              interval_cases e10
              · exact absurd (by decide) hx10
              · have hX := consX hX he10
                exact keep2 hX hN [1, 3, 5, 7, 9, 10, 11, 15, 18] [0, 2, 4, 6, 8, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [2, 7, 8, 9, 10, 13] [0, 1, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [3, 5, 7, 9, 10, 15, 18] [0, 1, 2, 4, 6, 8, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [4, 7, 8, 9, 10, 14] [0, 1, 2, 3, 5, 11, 12, 13, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [5, 7, 9, 10, 15, 18] [0, 1, 2, 3, 4, 6, 8, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn10
              · have hX := consX hX he10
                exact keep2 hX hN [2, 7, 8, 9, 10, 11, 13] [0, 1, 3, 4, 5, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [2, 7, 8, 9, 10, 12, 13] [0, 1, 3, 4, 5, 11, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10, 13] [0, 1, 2, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 3, 4, 5, 11, 12, 13, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 9, 10, 15, 18] [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx10
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 8, 9, 13, 14, 16] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 8, 9, 13, 14, 16] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 7, 8, 9, 10, 13] [1, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 8, 9, 13, 14, 16] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx15
            · exact absurd (by decide) hx15
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 8, 9, 13, 14, 16] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 8, 9, 13, 14, 16] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 8, 9, 13, 14, 16] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 7, 8, 9, 10, 13] [1, 3, 4, 5, 11, 12, 14, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn15
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 17, 18] [1, 3, 5, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 9, 13, 14, 16, 18] [1, 3, 5, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 7, 8, 10] [1, 2, 3, 4, 5, 9, 11, 12, 13, 14, 15, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he15
              exact keep2 hX hN [0, 2, 4, 6, 7, 8, 9, 13, 14, 16] [1, 3, 5, 10, 11, 12, 15, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 11, 16] [0, 9, 10, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 16] [0, 9, 10, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 16] [0, 1, 2, 9, 10, 11, 12, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [4, 5, 6, 7, 8, 16] [0, 1, 2, 9, 10, 11, 12, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [7, 8] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn8
        · exact absurd (by decide) hx8
        · exact absurd (by decide) hx8
        · have hX := consX hX he8
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 11, 16] [0, 9, 10, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 12, 16] [0, 9, 10, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 13, 16] [0, 9, 10, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [5, 6, 7, 8, 14, 16] [0, 1, 2, 9, 10, 11, 12, 13, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [7, 8, 15] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [7, 8, 17] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 18, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [7, 8, 18] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [0, 2, 4, 7, 9, 10, 13, 14, 18] [1, 3, 5, 6, 8, 11, 12, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 6, 7, 8, 9, 13, 16] [1, 2, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 11] [1, 3, 4, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 12] [1, 3, 4, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 15] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 17] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 18] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 14, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 13] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 14] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 11, 13] [1, 3, 4, 10, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 12, 13] [1, 3, 4, 10, 11, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd rfl hn13
    · have hX := consX hX he13
      obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by decide) (hM 4 (by norm_num))
      interval_cases e4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd rfl hn4
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 7, 9, 13, 14, 15, 18] [1, 3, 4, 6, 8, 10, 11, 12, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 9, 13, 14, 16, 18] [1, 3, 4, 8, 10, 11, 12, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 15, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 16, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 17, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 15] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 17] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 18] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 6, 7, 8, 9, 13, 16] [1, 2, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 11] [1, 3, 4, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 12] [1, 3, 4, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 15] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 17] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 18] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 14, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 13, 16] [0, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 14] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 11, 13, 14, 18] [1, 3, 5, 6, 8, 10, 12, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 12, 13, 14, 18] [1, 3, 5, 6, 8, 10, 11, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 13, 14, 18] [1, 3, 5, 6, 8, 10, 11, 12, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact absurd rfl hn14
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 13, 14, 15, 18] [1, 3, 5, 6, 8, 10, 11, 12, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 13, 14, 16, 18] [1, 3, 5, 6, 8, 10, 11, 12, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 13, 14, 17, 18] [1, 3, 5, 6, 8, 10, 11, 12, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he14
    exact keep2 hX hN [0, 2, 4, 7, 9, 13, 14, 18] [1, 3, 5, 6, 8, 10, 11, 12, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he14
    obtain ⟨e13, he13, hl13, hn13, hx13⟩ := extra M 13 (by decide) (hM 13 (by norm_num))
    interval_cases e13
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 6, 7, 8, 9, 13, 16] [1, 2, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 10] [1, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 11] [1, 3, 4, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 12] [1, 3, 4, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 15] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 17] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 18] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 14, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 13, 16] [0, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 14, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd (by decide) hx13
    · exact absurd (by decide) hx13
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 6, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 10, 13] [1, 3, 4, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 11, 13] [1, 3, 4, 10, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 12, 13] [1, 3, 4, 10, 11, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd rfl hn13
    · have hX := consX hX he13
      obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by decide) (hM 4 (by norm_num))
      interval_cases e4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd rfl hn4
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 7, 9, 13, 14, 15, 18] [1, 3, 4, 6, 8, 10, 11, 12, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 9, 13, 14, 16, 18] [1, 3, 4, 8, 10, 11, 12, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide) hx4
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 15, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 16, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 17, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 4, 7, 9, 13, 18] [1, 3, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he4
        exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 13, 14, 16] [1, 3, 4, 10, 11, 12, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 15] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 16] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 17] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      exact keep2 hX hN [0, 2, 7, 8, 9, 13, 18] [1, 3, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he13
      obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
      interval_cases e0
      · exact absurd rfl hn0
      · exact absurd (by decide) hx0
      · exact absurd (by decide) hx0
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 4, 5, 6, 7, 8, 9, 16] [1, 2, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 6, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 10] [1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 11, 16] [1, 2, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 12, 16] [1, 2, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
        interval_cases e2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 5, 6, 7, 8, 9, 13, 16] [1, 2, 4, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 5, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 6, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 10] [1, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 11] [1, 3, 4, 10, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 12] [1, 3, 4, 10, 11, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 15] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 16] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 17] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 2, 7, 8, 9, 18] [1, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [0, 3, 4, 5, 6, 7, 8, 9, 13, 16] [1, 2, 10, 11, 12, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 5, 6, 7, 8, 9, 14, 16] [1, 2, 10, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 15] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 16] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 17] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        exact keep2 hX hN [0, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he0
        obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by decide) (hM 10 (by norm_num))
        interval_cases e10
        · exact absurd (by decide) hx10
        · have hX := consX hX he10
          exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [4, 5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [6, 7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn10
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] [0, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] [0, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [3, 4, 5, 6, 7, 8, 9, 10, 13, 16] [0, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [5, 6, 7, 8, 9, 10, 14, 16] [0, 1, 2, 11, 12, 13, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 15] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 16] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 17] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he10
          exact keep2 hX hN [7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 11, 12, 13, 14, 19] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx10

end PEqualNP.Outside.L_lib_30761_aux

theorem PEqualNP.Outside.L_lib_30761 : (
  let N : List (List ℕ) := [[1, 2], [11, 12], [3, 13], [4, 5], [5, 14], [6, 15], [16, 17], [8, 18], [9, 10], [0, 10], [0, 19], [2, 3, 12], [2, 3], [3, 4], [5, 6], [6, 7], [7, 8, 17], [7, 8], [8, 9], [0, 1]]
  ∀ M : List (List ℕ), M.length = 20 →
    (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 19 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  exact PEqualNP.Outside.L_lib_30761_aux.main
