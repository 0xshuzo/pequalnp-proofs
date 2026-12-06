import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28965_aux

def N : List (List ℕ) := [[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]]

theorem keep (M : List (List ℕ)) (A B : List ℕ) (hA : 5 ∈ A) (hB : 8 ∈ B) (hd : ∀ x ∈ A, x ∉ B)
    (sA : ∀ v ∈ A, ∃ y ∈ M.getD v [], y ∈ A) (sB : ∀ v ∈ B, ∃ y ∈ M.getD v [], y ∈ B) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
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
  have iA : ∀ i, f^[i] 5 ∈ A := by
    intro i; induction i with
    | zero => exact hA
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fA _ ih).2
  have iB : ∀ i, f^[i] 8 ∈ B := by
    intro i; induction i with
    | zero => exact hB
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fB _ ih).2
  refine ⟨fun i => f^[i] 5, fun i => f^[i] 8, rfl, rfl, fun i => ?_, fun i j h => ?_⟩
  · show f^[i + 1] 5 ∈ M.getD (f^[i] 5) [] ∧ f^[i + 1] 8 ∈ M.getD (f^[i] 8) []
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(fA _ (iA i)).1, (fB _ (iB i)).1⟩
  · have h' : f^[i] 5 = f^[j] 8 := h
    exact hd _ (iA i) (h' ▸ iB j)

theorem consX {M : List (List ℕ)} {X : List (ℕ × ℕ)} {v w : ℕ} (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 [])
    (h : w ∈ M.getD v []) : ∀ e ∈ (v, w) :: X, e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hX e he

theorem keep2 {M : List (List ℕ)} {X : List (ℕ × ℕ)} (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 [])
    (hN : ∀ v < 10, ∀ w ∈ N.getD v [], w ∈ M.getD v []) (A B : List ℕ)
    (hA : 5 ∈ A) (hB : 8 ∈ B) (hd : ∀ x ∈ A, x ∉ B)
    (cA : ∀ v ∈ A, v < 10 ∧ ∃ y ∈ A, y ∈ N.getD v [] ∨ (v, y) ∈ X)
    (cB : ∀ v ∈ B, v < 10 ∧ ∃ y ∈ B, y ∈ N.getD v [] ∨ (v, y) ∈ X) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  refine keep M A B hA hB hd (fun v hv => ?_) (fun v hv => ?_)
  · obtain ⟨hvn, y, hy, h⟩ := cA v hv
    exact ⟨y, h.elim (hN v hvn y) (hX (v, y)), hy⟩
  · obtain ⟨hvn, y, hy, h⟩ := cB v hv
    exact ⟨y, h.elim (hN v hvn y) (hX (v, y)), hy⟩

theorem extra (M : List (List ℕ)) (v : ℕ) (h2 : (N.getD v []).toFinset.card ≤ 2)
    (h : (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w, w ∈ M.getD v [] ∧ w < 10 ∧ w ≠ v ∧ w ∉ N.getD v [] := by
  by_contra hc
  have hsub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra hn
    exact hc ⟨w, hw, (h.2.1 w hw).1, (h.2.1 w hw).2, hn⟩
  have := Finset.card_le_card hsub
  omega

set_option maxHeartbeats 0 in
theorem main : ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  have hN : ∀ v < 10, ∀ w ∈ N.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hX : ∀ e ∈ ([] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 [] := by simp
  obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by decide) (hM 7 (by norm_num))
  interval_cases e7
  · have hX := consX hX he7
    exact keep2 hX hN [1, 3, 4, 5, 9] [0, 2, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he7
    obtain ⟨e6, he6, hl6, hn6, hx6⟩ := extra M 6 (by decide) (hM 6 (by norm_num))
    interval_cases e6
    · have hX := consX hX he6
      exact keep2 hX hN [0, 5, 6] [1, 2, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd (by decide) hx6
    · exact absurd (by decide) hx6
    · have hX := consX hX he6
      exact keep2 hX hN [1, 2, 4, 5, 7, 9] [0, 3, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he6
      exact keep2 hX hN [1, 2, 5, 7] [0, 3, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he6
      exact keep2 hX hN [5, 6] [1, 2, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd rfl hn6
    · have hX := consX hX he6
      obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
      interval_cases e2
      · have hX := consX hX he2
        exact keep2 hX hN [0, 2, 5, 6] [1, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he2
        exact keep2 hX hN [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd rfl hn2
      · exact absurd (by decide) hx2
      · have hX := consX hX he2
        exact keep2 hX hN [1, 2, 4, 5, 9] [0, 3, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he2
        exact keep2 hX hN [2, 5] [0, 1, 3, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he2
        exact keep2 hX hN [1, 3, 4, 5, 9] [0, 2, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide) hx2
      · have hX := consX hX he2
        exact keep2 hX hN [1, 3, 4, 5, 9] [0, 2, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he2
        exact keep2 hX hN [1, 2, 5, 9] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he6
      exact keep2 hX hN [1, 3, 4, 5, 9] [0, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he6
      exact keep2 hX hN [1, 2, 5, 7] [0, 3, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he7
    exact keep2 hX hN [1, 3, 4, 5, 9] [0, 2, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact absurd (by decide) hx7
  · exact absurd (by decide) hx7
  · have hX := consX hX he7
    exact keep2 hX hN [2, 5, 6, 7] [1, 3, 4, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he7
    exact keep2 hX hN [1, 3, 4, 5, 9] [0, 2, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact absurd rfl hn7
  · have hX := consX hX he7
    exact keep2 hX hN [1, 3, 4, 5, 9] [0, 2, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he7
    obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by decide) (hM 4 (by norm_num))
    interval_cases e4
    · exact absurd (by decide) hx4
    · have hX := consX hX he4
      exact keep2 hX hN [0, 2, 5, 7, 9] [1, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he4
      exact keep2 hX hN [2, 4, 5, 7] [0, 1, 3, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he4
      exact keep2 hX hN [0, 1, 2, 5, 7, 9] [3, 4, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd rfl hn4
    · have hX := consX hX he4
      exact keep2 hX hN [2, 4, 5, 7] [0, 1, 3, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he4
      exact keep2 hX hN [0, 2, 5, 7, 9] [1, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he4
      exact keep2 hX hN [2, 4, 5, 7] [0, 1, 3, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he4
      exact keep2 hX hN [0, 1, 2, 5, 7, 9] [3, 4, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd (by decide) hx4

end PEqualNP.Outside.L_lib_28965_aux

theorem PEqualNP.Outside.L_lib_28965 : (
  let N : List (List ℕ) := [[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  exact PEqualNP.Outside.L_lib_28965_aux.main
