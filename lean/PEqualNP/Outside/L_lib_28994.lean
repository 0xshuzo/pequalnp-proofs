import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28994_aux

def N : List (List ℕ) := [[4, 6], [2, 7], [3, 5], [0, 9], [1, 2, 6], [3, 8], [1, 2], [2, 5], [0, 3], [0, 1]]

theorem keep (M : List (List ℕ)) (A B : List ℕ) (hA : 3 ∈ A) (hB : 4 ∈ B) (hd : ∀ x ∈ A, x ∉ B)
    (sA : ∀ v ∈ A, ∃ y ∈ M.getD v [], y ∈ A) (sB : ∀ v ∈ B, ∃ y ∈ M.getD v [], y ∈ B) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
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
  have iA : ∀ i, f^[i] 3 ∈ A := by
    intro i; induction i with
    | zero => exact hA
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fA _ ih).2
  have iB : ∀ i, f^[i] 4 ∈ B := by
    intro i; induction i with
    | zero => exact hB
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fB _ ih).2
  refine ⟨fun i => f^[i] 3, fun i => f^[i] 4, rfl, rfl, fun i => ?_, fun i j h => ?_⟩
  · show f^[i + 1] 3 ∈ M.getD (f^[i] 3) [] ∧ f^[i + 1] 4 ∈ M.getD (f^[i] 4) []
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(fA _ (iA i)).1, (fB _ (iB i)).1⟩
  · have h' : f^[i] 3 = f^[j] 4 := h
    exact hd _ (iA i) (h' ▸ iB j)

theorem consX {M : List (List ℕ)} {X : List (ℕ × ℕ)} {v w : ℕ} (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 [])
    (h : w ∈ M.getD v []) : ∀ e ∈ (v, w) :: X, e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hX e he

theorem keep2 {M : List (List ℕ)} {X : List (ℕ × ℕ)} (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 [])
    (hN : ∀ v < 10, ∀ w ∈ N.getD v [], w ∈ M.getD v []) (A B : List ℕ)
    (hA : 3 ∈ A) (hB : 4 ∈ B) (hd : ∀ x ∈ A, x ∉ B)
    (cA : ∀ v ∈ A, v < 10 ∧ ∃ y ∈ A, y ∈ N.getD v [] ∨ (v, y) ∈ X)
    (cB : ∀ v ∈ B, v < 10 ∧ ∃ y ∈ B, y ∈ N.getD v [] ∨ (v, y) ∈ X) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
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
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  have hN : ∀ v < 10, ∀ w ∈ N.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hX : ∀ e ∈ ([] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 [] := by simp
  obtain ⟨e6, he6, hl6, hn6, hx6⟩ := extra M 6 (by decide) (hM 6 (by norm_num))
  interval_cases e6
  · have hX := consX hX he6
    exact keep2 hX hN [1, 3, 5, 7, 8, 9] [0, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact absurd (by decide) hx6
  · exact absurd (by decide) hx6
  · have hX := consX hX he6
    obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
    interval_cases e2
    · have hX := consX hX he2
      exact keep2 hX hN [1, 3, 5, 7, 8, 9] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he2
      exact keep2 hX hN [0, 3, 6] [1, 2, 4, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd rfl hn2
    · exact absurd (by decide) hx2
    · have hX := consX hX he2
      exact keep2 hX hN [0, 1, 3, 5, 6, 7, 9] [2, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd (by decide) hx2
    · have hX := consX hX he2
      exact keep2 hX hN [1, 3, 5, 7, 8, 9] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he2
      exact keep2 hX hN [0, 3, 6] [1, 2, 4, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he2
      exact keep2 hX hN [1, 3, 5, 7, 9] [0, 2, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he2
      exact keep2 hX hN [0, 3, 6] [1, 2, 4, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he6
    exact keep2 hX hN [1, 2, 3, 7, 9] [0, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he6
    exact keep2 hX hN [1, 2, 3, 7, 9] [0, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact absurd rfl hn6
  · have hX := consX hX he6
    exact keep2 hX hN [1, 2, 3, 9] [0, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he6
    exact keep2 hX hN [1, 2, 3, 5, 9] [0, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he6
    obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by decide) (hM 2 (by norm_num))
    interval_cases e2
    · have hX := consX hX he2
      exact keep2 hX hN [1, 3, 5, 7, 8, 9] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he2
      exact keep2 hX hN [0, 3, 6, 9] [1, 2, 4, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd rfl hn2
    · exact absurd (by decide) hx2
    · have hX := consX hX he2
      exact keep2 hX hN [0, 1, 3, 5, 6, 7, 9] [2, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd (by decide) hx2
    · have hX := consX hX he2
      exact keep2 hX hN [1, 3, 5, 7, 8, 9] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he2
      exact keep2 hX hN [0, 3, 6, 9] [1, 2, 4, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he2
      exact keep2 hX hN [1, 3, 5, 7, 9] [0, 2, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he2
      obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by decide) (hM 3 (by norm_num))
      interval_cases e3
      · exact absurd (by decide) hx3
      · have hX := consX hX he3
        exact keep2 hX hN [1, 3, 5, 7, 8] [0, 2, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he3
        exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd rfl hn3
      · have hX := consX hX he3
        obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by decide) (hM 8 (by norm_num))
        interval_cases e8
        · exact absurd (by decide) hx8
        · have hX := consX hX he8
          exact keep2 hX hN [0, 2, 3, 6, 9] [1, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [0, 3, 6, 9] [1, 2, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx8
        · have hX := consX hX he8
          exact keep2 hX hN [0, 2, 3, 6, 9] [1, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [0, 2, 3, 6, 9] [1, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by decide) (hM 0 (by norm_num))
          interval_cases e0
          · exact absurd rfl hn0
          · have hX := consX hX he0
            obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by decide) (hM 9 (by norm_num))
            interval_cases e9
            · exact absurd (by decide) hx9
            · exact absurd (by decide) hx9
            · have hX := consX hX he9
              exact keep2 hX hN [0, 1, 3, 5, 7, 8] [2, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [3, 9] [0, 1, 2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [0, 1, 2, 3, 7] [4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [0, 1, 2, 3, 7] [4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [0, 1, 2, 3, 7] [4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [0, 1, 2, 3] [4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he9
              exact keep2 hX hN [0, 1, 2, 3, 7] [4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn9
          · have hX := consX hX he0
            exact keep2 hX hN [0, 2, 3, 9] [1, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he0
            exact keep2 hX hN [0, 3] [1, 2, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx0
          · have hX := consX hX he0
            exact keep2 hX hN [0, 3, 5] [1, 2, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx0
          · have hX := consX hX he0
            exact keep2 hX hN [0, 3, 5, 7] [1, 2, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he0
            exact keep2 hX hN [0, 3, 8] [1, 2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he0
            exact keep2 hX hN [0, 3, 9] [1, 2, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he8
          exact keep2 hX hN [0, 2, 3, 6, 9] [1, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn8
        · have hX := consX hX he8
          exact keep2 hX hN [0, 2, 3, 6] [1, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he3
        exact keep2 hX hN [3, 5, 8] [0, 1, 2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he3
        exact keep2 hX hN [1, 3, 5, 6, 7, 8] [0, 2, 4, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he3
        exact keep2 hX hN [3, 5, 7, 8] [0, 1, 2, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he3
        exact keep2 hX hN [3, 8] [0, 1, 2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide) hx3

end PEqualNP.Outside.L_lib_28994_aux

theorem PEqualNP.Outside.L_lib_28994 : (
  let N : List (List ℕ) := [[4, 6], [2, 7], [3, 5], [0, 9], [1, 2, 6], [3, 8], [1, 2], [2, 5], [0, 3], [0, 1]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  exact PEqualNP.Outside.L_lib_28994_aux.main
