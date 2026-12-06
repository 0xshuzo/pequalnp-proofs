import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28857_aux

def N : List (List ℕ) := [[1, 4], [3, 10], [0, 3], [0, 8], [1, 5], [3, 6], [1, 7], [3, 9], [0, 11], [1, 3], [2, 3], [0, 1]]

theorem keep (M : List (List ℕ)) (A B : List ℕ) (hA : 2 ∈ A) (hB : 8 ∈ B) (hd : ∀ x ∈ A, x ∉ B)
    (sA : ∀ v ∈ A, ∃ y ∈ M.getD v [], y ∈ A) (sB : ∀ v ∈ B, ∃ y ∈ M.getD v [], y ∈ B) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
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
  have iB : ∀ i, f^[i] 8 ∈ B := by
    intro i; induction i with
    | zero => exact hB
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fB _ ih).2
  refine ⟨fun i => f^[i] 2, fun i => f^[i] 8, rfl, rfl, fun i => ?_, fun i j h => ?_⟩
  · show f^[i + 1] 2 ∈ M.getD (f^[i] 2) [] ∧ f^[i + 1] 8 ∈ M.getD (f^[i] 8) []
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(fA _ (iA i)).1, (fB _ (iB i)).1⟩
  · have h' : f^[i] 2 = f^[j] 8 := h
    exact hd _ (iA i) (h' ▸ iB j)

theorem consX {M : List (List ℕ)} {X : List (ℕ × ℕ)} {v w : ℕ} (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 [])
    (h : w ∈ M.getD v []) : ∀ e ∈ (v, w) :: X, e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hX e he

theorem keep2 {M : List (List ℕ)} {X : List (ℕ × ℕ)} (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 [])
    (hN : ∀ v < 12, ∀ w ∈ N.getD v [], w ∈ M.getD v []) (A B : List ℕ)
    (hA : 2 ∈ A) (hB : 8 ∈ B) (hd : ∀ x ∈ A, x ∉ B)
    (cA : ∀ v ∈ A, v < 12 ∧ ∃ y ∈ A, y ∈ N.getD v [] ∨ (v, y) ∈ X)
    (cB : ∀ v ∈ B, v < 12 ∧ ∃ y ∈ B, y ∈ N.getD v [] ∨ (v, y) ∈ X) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  refine keep M A B hA hB hd (fun v hv => ?_) (fun v hv => ?_)
  · obtain ⟨hvn, y, hy, h⟩ := cA v hv
    exact ⟨y, h.elim (hN v hvn y) (hX (v, y)), hy⟩
  · obtain ⟨hvn, y, hy, h⟩ := cB v hv
    exact ⟨y, h.elim (hN v hvn y) (hX (v, y)), hy⟩

theorem extra (M : List (List ℕ)) (v : ℕ) (hv : v < 12)
    (h : (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w, w ∈ M.getD v [] ∧ w < 12 ∧ w ≠ v ∧ w ∉ N.getD v [] := by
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
theorem main : ∀ M : List (List ℕ), M.length = 12 →
    (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  have hN : ∀ v < 12, ∀ w ∈ N.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hX : ∀ e ∈ ([] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 [] := by simp
  obtain ⟨e9, he9, hl9, hn9, hx9⟩ := extra M 9 (by norm_num) (hM 9 (by norm_num))
  interval_cases e9
  · have hX := consX hX he9
    exact keep2 hX hN [0, 2, 4, 5, 6, 7, 9] [1, 3, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact absurd (by decide) hx9
  · have hX := consX hX he9
    exact keep2 hX hN [0, 2, 4, 5, 6, 7, 9] [1, 3, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact absurd (by decide) hx9
  · have hX := consX hX he9
    exact keep2 hX hN [0, 2, 4, 5, 6, 7, 9] [1, 3, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he9
    exact keep2 hX hN [0, 2, 4, 5, 6, 7, 9] [1, 3, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he9
    exact keep2 hX hN [0, 2, 4, 5, 6, 7, 9] [1, 3, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he9
    exact keep2 hX hN [0, 2, 4, 5, 6, 7, 9] [1, 3, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he9
    obtain ⟨e11, he11, hl11, hn11, hx11⟩ := extra M 11 (by norm_num) (hM 11 (by norm_num))
    interval_cases e11
    · exact absurd (by decide) hx11
    · exact absurd (by decide) hx11
    · have hX := consX hX he11
      obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by norm_num) (hM 2 (by norm_num))
      interval_cases e2
      · exact absurd (by decide) hx2
      · have hX := consX hX he2
        exact keep2 hX hN [1, 2, 10] [0, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd rfl hn2
      · exact absurd (by decide) hx2
      · have hX := consX hX he2
        obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
        interval_cases e0
        · exact absurd rfl hn0
        · exact absurd (by decide) hx0
        · have hX := consX hX he0
          exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [1, 2, 4, 10] [0, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx0
        · have hX := consX hX he0
          exact keep2 hX hN [1, 2, 4, 10] [0, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [1, 2, 4, 10] [0, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [1, 2, 4, 10] [0, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [1, 2, 4, 10] [0, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [1, 2, 4, 10] [0, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he0
          exact keep2 hX hN [1, 2, 4, 10] [0, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he2
        obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
        interval_cases e4
        · have hX := consX hX he4
          exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx4
        · have hX := consX hX he4
          exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he4
          exact keep2 hX hN [1, 2, 5, 6, 10] [0, 3, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn4
        · exact absurd (by decide) hx4
        · have hX := consX hX he4
          obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
          interval_cases e0
          · exact absurd rfl hn0
          · exact absurd (by decide) hx0
          · have hX := consX hX he0
            exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he0
            exact keep2 hX hN [1, 2, 5, 6, 10] [0, 3, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx0
          · have hX := consX hX he0
            obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
            interval_cases e5
            · have hX := consX hX he5
              exact keep2 hX hN [0, 2, 5] [1, 3, 4, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              exact keep2 hX hN [1, 2, 5, 10] [0, 3, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              exact keep2 hX hN [2, 5] [0, 1, 3, 4, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx5
            · have hX := consX hX he5
              exact keep2 hX hN [2, 4, 5] [0, 1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn5
            · exact absurd (by decide) hx5
            · have hX := consX hX he5
              obtain ⟨e6, he6, hl6, hn6, hx6⟩ := extra M 6 (by norm_num) (hM 6 (by norm_num))
              interval_cases e6
              · have hX := consX hX he6
                exact keep2 hX hN [0, 2, 5, 6] [1, 3, 4, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx6
              · have hX := consX hX he6
                exact keep2 hX hN [0, 2, 5, 6] [1, 3, 4, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                exact keep2 hX hN [1, 2, 5, 7, 9, 10] [0, 3, 4, 6, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                exact keep2 hX hN [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                exact keep2 hX hN [0, 2, 5, 6] [1, 3, 4, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn6
              · exact absurd (by decide) hx6
              · have hX := consX hX he6
                exact keep2 hX hN [1, 2, 5, 7, 9, 10] [0, 3, 4, 6, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                interval_cases e3
                · exact absurd (by decide) hx3
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn3
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 4, 6, 10] [0, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 7] [0, 4, 5, 6, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx3
                · have hX := consX hX he3
                  obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
                  interval_cases e7
                  · have hX := consX hX he7
                    exact keep2 hX hN [0, 2, 5, 7] [1, 3, 4, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he7
                    exact keep2 hX hN [1, 2, 5, 7, 10] [0, 3, 4, 6, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he7
                    exact keep2 hX hN [2, 5, 6, 7] [0, 1, 3, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx7
                  · have hX := consX hX he7
                    exact keep2 hX hN [1, 2, 3, 5, 9] [0, 4, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he7
                    exact keep2 hX hN [2, 5, 6, 7] [0, 1, 3, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he7
                    exact keep2 hX hN [2, 5, 6, 7] [0, 1, 3, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn7
                  · have hX := consX hX he7
                    exact keep2 hX hN [1, 2, 3, 5, 9] [0, 4, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx7
                  · have hX := consX hX he7
                    exact keep2 hX hN [0, 2, 5, 6, 7, 10] [1, 3, 4, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he7
                    exact keep2 hX hN [1, 2, 3, 5, 9] [0, 4, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 5, 10] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                exact keep2 hX hN [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                exact keep2 hX hN [2, 5, 6, 11] [0, 1, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 4, 6, 7, 9] [0, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 7, 9, 10] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 10] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 5, 11] [0, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              exact keep2 hX hN [1, 2, 5, 9, 10] [0, 3, 4, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              exact keep2 hX hN [2, 5, 10] [0, 1, 3, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              exact keep2 hX hN [2, 5, 11] [0, 1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he0
            obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
            interval_cases e5
            · have hX := consX hX he5
              exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              exact keep2 hX hN [1, 2, 5, 10] [0, 3, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              exact keep2 hX hN [2, 5] [0, 1, 3, 4, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx5
            · have hX := consX hX he5
              exact keep2 hX hN [1, 2, 4, 5, 10] [0, 3, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn5
            · exact absurd (by decide) hx5
            · have hX := consX hX he5
              obtain ⟨e6, he6, hl6, hn6, hx6⟩ := extra M 6 (by norm_num) (hM 6 (by norm_num))
              interval_cases e6
              · have hX := consX hX he6
                exact keep2 hX hN [0, 2, 5, 6] [1, 3, 4, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx6
              · have hX := consX hX he6
                exact keep2 hX hN [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                exact keep2 hX hN [1, 2, 5, 7, 9, 10] [0, 3, 4, 6, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                exact keep2 hX hN [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                exact keep2 hX hN [0, 2, 5, 6] [1, 3, 4, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn6
              · exact absurd (by decide) hx6
              · have hX := consX hX he6
                exact keep2 hX hN [1, 2, 5, 7, 9, 10] [0, 3, 4, 6, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                interval_cases e3
                · exact absurd (by decide) hx3
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn3
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 7] [0, 4, 5, 6, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx3
                · have hX := consX hX he3
                  obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
                  interval_cases e7
                  · have hX := consX hX he7
                    exact keep2 hX hN [1, 2, 3, 5, 9] [0, 4, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he7
                    exact keep2 hX hN [1, 2, 5, 7, 10] [0, 3, 4, 6, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he7
                    exact keep2 hX hN [2, 5, 6, 7] [0, 1, 3, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx7
                  · have hX := consX hX he7
                    exact keep2 hX hN [1, 2, 3, 5, 9] [0, 4, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he7
                    exact keep2 hX hN [2, 5, 6, 7] [0, 1, 3, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he7
                    exact keep2 hX hN [2, 5, 6, 7] [0, 1, 3, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn7
                  · have hX := consX hX he7
                    exact keep2 hX hN [1, 2, 3, 5, 9] [0, 4, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx7
                  · have hX := consX hX he7
                    exact keep2 hX hN [2, 5, 6, 7, 10] [0, 1, 3, 4, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he7
                    exact keep2 hX hN [1, 2, 3, 5, 9] [0, 4, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 5, 10] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                exact keep2 hX hN [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he6
                exact keep2 hX hN [2, 5, 6, 11] [0, 1, 3, 4, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 7, 9, 10] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 10] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 5, 11] [0, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              exact keep2 hX hN [1, 2, 5, 9, 10] [0, 3, 4, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              exact keep2 hX hN [2, 5, 10] [0, 1, 3, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he5
              exact keep2 hX hN [2, 5, 11] [0, 1, 3, 4, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he0
            exact keep2 hX hN [1, 2, 5, 6, 10] [0, 3, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he0
            exact keep2 hX hN [1, 2, 5, 6, 10] [0, 3, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he0
            exact keep2 hX hN [1, 2, 5, 6, 10] [0, 3, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he0
            exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he0
            exact keep2 hX hN [1, 2, 5, 6, 10] [0, 3, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he4
          exact keep2 hX hN [1, 2, 5, 6, 10] [0, 3, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he4
          exact keep2 hX hN [1, 2, 5, 6, 10] [0, 3, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he4
          exact keep2 hX hN [1, 2, 5, 6, 10] [0, 3, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he4
          exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he4
          exact keep2 hX hN [1, 2, 5, 6, 10] [0, 3, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he2
        exact keep2 hX hN [1, 2, 6, 10] [0, 3, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he2
        exact keep2 hX hN [1, 2, 7, 9, 10] [0, 3, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he2
        obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
        interval_cases e7
        · have hX := consX hX he7
          exact keep2 hX hN [0, 2, 4, 5, 6, 7] [1, 3, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he7
          obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by norm_num) (hM 8 (by norm_num))
          interval_cases e8
          · exact absurd (by decide) hx8
          · have hX := consX hX he8
            obtain ⟨e6, he6, hl6, hn6, hx6⟩ := extra M 6 (by norm_num) (hM 6 (by norm_num))
            interval_cases e6
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx6
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
              interval_cases e10
              · have hX := consX hX he10
                obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                interval_cases e3
                · exact absurd (by decide) hx3
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn3
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 5, 6] [0, 1, 4, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 6] [0, 1, 4, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx3
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6] [1, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx10
              · exact absurd (by decide) hx10
              · have hX := consX hX he10
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 5, 6, 7, 9] [1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 6, 7] [1, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 7, 9] [1, 4, 5, 6, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                  interval_cases e3
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 10] [0, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3, 5, 6] [0, 1, 4, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 6, 10] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 7, 10] [0, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 9, 10] [0, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3, 4, 5, 10] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 6, 10, 11] [0, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 9] [1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 11] [1, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                  interval_cases e5
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx5
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn5
                  · exact absurd (by decide) hx5
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6] [1, 5, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4, 7, 9] [1, 5, 6, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                  interval_cases e3
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9, 10] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn3
                  · have hX := consX hX he3
                    obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                    interval_cases e0
                    · exact absurd rfl hn0
                    · exact absurd (by decide) hx0
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · exact absurd (by decide) hx0
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2, 11] [1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3, 5, 6] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 7, 10] [0, 4, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9, 10] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3, 5, 6, 7, 10] [0, 4, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 7, 10, 11] [0, 4, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4, 9] [1, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6] [1, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6] [1, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn10
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn6
            · exact absurd (by decide) hx6
            · have hX := consX hX he6
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
                  interval_cases e10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
                  interval_cases e10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                interval_cases e5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
                  interval_cases e10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn5
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5, 10] [1, 3, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 7, 10] [0, 4, 5, 6, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 4, 5, 6, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
              interval_cases e10
              · have hX := consX hX he10
                obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                interval_cases e3
                · exact absurd (by decide) hx3
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn3
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 7, 10] [0, 4, 5, 6, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx3
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx10
              · exact absurd (by decide) hx10
              · have hX := consX hX he10
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 5, 6, 9] [1, 4, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 6, 7] [1, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 7, 9] [1, 4, 5, 6, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                  interval_cases e3
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 10] [0, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 9] [0, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 6, 10] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 7, 10] [0, 5, 6, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 9, 10] [0, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3, 4, 5, 10] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 6, 10, 11] [0, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 9] [1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 11] [1, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                  interval_cases e5
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx5
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn5
                  · exact absurd (by decide) hx5
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 9] [1, 5, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4, 7, 9] [1, 5, 6, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                  interval_cases e3
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9, 10] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn3
                  · have hX := consX hX he3
                    obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                    interval_cases e0
                    · exact absurd rfl hn0
                    · exact absurd (by decide) hx0
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · exact absurd (by decide) hx0
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2, 11] [1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 7, 10] [0, 4, 5, 6, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9, 10] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3, 5, 6, 7, 10] [0, 4, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 7, 10, 11] [0, 4, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4, 9] [1, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn10
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6, 10] [1, 3, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6, 11] [1, 3, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
            interval_cases e10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx10
            · exact absurd (by decide) hx10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 5, 6, 7, 9] [1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 6, 7] [1, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                interval_cases e5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn5
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn10
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 3, 4] [5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 3, 4] [5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 3, 4] [5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn8
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 3, 4, 5, 6, 7, 10] [8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            obtain ⟨e1, he1, hl1, hn1, hx1⟩ := extra M 1 (by norm_num) (hM 1 (by norm_num))
            interval_cases e1
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn1
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx1
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 6, 7, 9] [3, 5, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he1
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he1
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he1
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx1
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 5, 6, 7, 9, 11] [3, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx8
        · have hX := consX hX he7
          exact keep2 hX hN [0, 2, 4, 5, 6, 7] [1, 3, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx7
        · have hX := consX hX he7
          exact keep2 hX hN [0, 2, 4, 5, 6, 7] [1, 3, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he7
          exact keep2 hX hN [0, 2, 4, 5, 6, 7] [1, 3, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he7
          exact keep2 hX hN [0, 2, 4, 5, 6, 7] [1, 3, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn7
        · have hX := consX hX he7
          obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by norm_num) (hM 8 (by norm_num))
          interval_cases e8
          · exact absurd (by decide) hx8
          · have hX := consX hX he8
            obtain ⟨e6, he6, hl6, hn6, hx6⟩ := extra M 6 (by norm_num) (hM 6 (by norm_num))
            interval_cases e6
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx6
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
              interval_cases e10
              · have hX := consX hX he10
                obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                interval_cases e3
                · exact absurd (by decide) hx3
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn3
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 5, 6] [0, 1, 4, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 6] [0, 1, 4, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx3
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he3
                  exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6] [1, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx10
              · exact absurd (by decide) hx10
              · have hX := consX hX he10
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 5, 6, 7, 9] [1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 6, 7] [1, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 7, 9] [1, 4, 5, 6, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                  interval_cases e3
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 6, 7, 10] [0, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3, 5, 6] [0, 1, 4, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 6, 10] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 7, 9, 10] [0, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 9, 10] [0, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3, 4, 5, 10] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 4, 5, 6, 10, 11] [0, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 9] [1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 11] [1, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                  interval_cases e5
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx5
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn5
                  · exact absurd (by decide) hx5
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6] [1, 5, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he5
                    exact keep2 hX hN [0, 2, 3, 4, 6, 7] [1, 5, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4, 7, 9] [1, 5, 6, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
                  interval_cases e3
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9, 10] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn3
                  · have hX := consX hX he3
                    obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                    interval_cases e0
                    · exact absurd rfl hn0
                    · exact absurd (by decide) hx0
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · exact absurd (by decide) hx0
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                    · have hX := consX hX he0
                      exact keep2 hX hN [0, 2, 11] [1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3, 5, 6] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9, 10] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx3
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9, 10] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [2, 3, 5, 6, 7, 10] [0, 4, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he3
                    exact keep2 hX hN [1, 2, 3, 5, 6, 7, 10, 11] [0, 4, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4, 9] [1, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6] [1, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6] [1, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn10
              · have hX := consX hX he10
                exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn6
            · exact absurd (by decide) hx6
            · have hX := consX hX he6
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
                  interval_cases e10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
                  interval_cases e10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                interval_cases e5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
                  interval_cases e10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn5
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5, 10] [1, 3, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 7, 9, 10] [0, 4, 5, 6, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 4, 5, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
                  interval_cases e10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
                  interval_cases e10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 9] [0, 4, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 9] [0, 4, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 9] [0, 4, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                interval_cases e5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
                  interval_cases e10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd (by decide) hx10
                  · exact absurd (by decide) hx10
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                  · exact absurd rfl hn10
                  · have hX := consX hX he10
                    exact keep2 hX hN [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn5
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5, 10] [1, 3, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 4, 5, 6, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 4, 5, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6, 10] [1, 3, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he6
              exact keep2 hX hN [0, 2, 4, 5, 6, 11] [1, 3, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
            interval_cases e10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx10
            · exact absurd (by decide) hx10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 5, 6, 7, 9] [1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 6, 7] [1, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                interval_cases e5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn5
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn10
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 3, 4] [5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 3, 4] [5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 3, 4] [5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn8
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            obtain ⟨e1, he1, hl1, hn1, hx1⟩ := extra M 1 (by norm_num) (hM 1 (by norm_num))
            interval_cases e1
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn1
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx1
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 6, 7, 9] [3, 5, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he1
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he1
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he1
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx1
            · have hX := consX hX he1
              exact keep2 hX hN [0, 1, 2, 4, 5, 6, 7, 9, 11] [3, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx8
        · exact absurd (by decide) hx7
        · have hX := consX hX he7
          exact keep2 hX hN [0, 2, 4, 5, 6, 7, 10] [1, 3, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he7
          obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by norm_num) (hM 8 (by norm_num))
          interval_cases e8
          · exact absurd (by decide) hx8
          · have hX := consX hX he8
            exact keep2 hX hN [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
            interval_cases e10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 11] [0, 1, 4, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7, 11] [0, 1, 4, 5, 6, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx10
            · exact absurd (by decide) hx10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 5, 6, 7, 9] [1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 6, 7] [1, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 11] [0, 1, 4, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7, 11] [0, 1, 4, 5, 6, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 10, 11] [0, 4, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 10, 11] [0, 4, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                interval_cases e5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [2, 3, 6, 7, 11] [0, 1, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn5
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7, 11] [0, 1, 4, 5, 6, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn10
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 3, 4] [5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 3, 4] [5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 1, 2, 3, 4] [5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn8
          · have hX := consX hX he8
            exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7, 11] [8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he8
            exact keep2 hX hN [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx8
      · have hX := consX hX he2
        exact keep2 hX hN [1, 2, 9, 10] [0, 3, 4, 5, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he2
        exact keep2 hX hN [2, 10] [0, 1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he2
        exact keep2 hX hN [2, 11] [0, 1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he11
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he11
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he11
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he11
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he11
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he11
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he11
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he11
      obtain ⟨e1, he1, hl1, hn1, hx1⟩ := extra M 1 (by norm_num) (hM 1 (by norm_num))
      interval_cases e1
      · have hX := consX hX he1
        exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd rfl hn1
      · have hX := consX hX he1
        exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide) hx1
      · have hX := consX hX he1
        exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he1
        exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he1
        exact keep2 hX hN [0, 1, 2, 4, 6, 7, 9] [3, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he1
        exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he1
        exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he1
        exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide) hx1
      · have hX := consX hX he1
        exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd rfl hn11
  · exact absurd rfl hn9
  · have hX := consX hX he9
    exact keep2 hX hN [0, 2, 4, 5, 6, 7, 9, 10] [1, 3, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hX := consX hX he9
    obtain ⟨e8, he8, hl8, hn8, hx8⟩ := extra M 8 (by norm_num) (hM 8 (by norm_num))
    interval_cases e8
    · exact absurd (by decide) hx8
    · have hX := consX hX he8
      exact keep2 hX hN [0, 2, 4, 5, 6, 7, 9, 11] [1, 3, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he8
      obtain ⟨e11, he11, hl11, hn11, hx11⟩ := extra M 11 (by norm_num) (hM 11 (by norm_num))
      interval_cases e11
      · exact absurd (by decide) hx11
      · exact absurd (by decide) hx11
      · have hX := consX hX he11
        obtain ⟨e2, he2, hl2, hn2, hx2⟩ := extra M 2 (by norm_num) (hM 2 (by norm_num))
        interval_cases e2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [1, 2, 10] [0, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn2
        · exact absurd (by decide) hx2
        · have hX := consX hX he2
          exact keep2 hX hN [2, 4, 5, 6, 7, 9, 11] [0, 1, 3, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [2, 5, 6, 7, 9, 11] [0, 1, 3, 4, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [2, 6, 7, 9, 11] [0, 1, 3, 4, 5, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [1, 2, 7, 9, 10, 11] [0, 3, 4, 5, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          obtain ⟨e7, he7, hl7, hn7, hx7⟩ := extra M 7 (by norm_num) (hM 7 (by norm_num))
          interval_cases e7
          · have hX := consX hX he7
            exact keep2 hX hN [0, 2, 4, 5, 6, 7] [1, 3, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he7
            obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
            interval_cases e10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 9, 11] [0, 1, 4, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 11] [0, 1, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx10
            · exact absurd (by decide) hx10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 5, 6, 7, 9] [1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 6, 7] [1, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 9, 11] [0, 1, 4, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 11] [0, 1, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                interval_cases e5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [2, 3, 6, 7, 9, 11] [0, 1, 4, 5, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn5
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 11] [0, 1, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn10
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he7
            exact keep2 hX hN [0, 2, 4, 5, 6, 7] [1, 3, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx7
          · have hX := consX hX he7
            exact keep2 hX hN [0, 2, 4, 5, 6, 7] [1, 3, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he7
            exact keep2 hX hN [0, 2, 4, 5, 6, 7] [1, 3, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he7
            exact keep2 hX hN [0, 2, 4, 5, 6, 7] [1, 3, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd rfl hn7
          · have hX := consX hX he7
            obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
            interval_cases e10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 9, 11] [0, 1, 4, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 9, 11] [0, 4, 5, 6, 7, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx10
            · exact absurd (by decide) hx10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 5, 6, 7, 9] [1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 6, 7] [1, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 9, 11] [0, 1, 4, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 9, 11] [0, 4, 5, 6, 7, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                interval_cases e5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [2, 3, 6, 7, 9, 11] [0, 1, 4, 5, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn5
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7] [0, 1, 4, 5, 6, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 9, 11] [0, 4, 5, 6, 7, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn10
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · exact absurd (by decide) hx7
          · have hX := consX hX he7
            exact keep2 hX hN [0, 2, 4, 5, 6, 7, 10] [1, 3, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hX := consX hX he7
            obtain ⟨e10, he10, hl10, hn10, hx10⟩ := extra M 10 (by norm_num) (hM 10 (by norm_num))
            interval_cases e10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 11] [0, 1, 4, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7, 11] [0, 1, 4, 5, 6, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 11] [0, 1, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd (by decide) hx10
            · exact absurd (by decide) hx10
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 5, 6, 7, 9] [1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3, 6, 7] [1, 4, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 5, 6, 7, 9] [0, 1, 4, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 6, 7, 11] [0, 1, 4, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7, 11] [0, 1, 4, 5, 6, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 11] [0, 1, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              obtain ⟨e3, he3, hl3, hn3, hx3⟩ := extra M 3 (by norm_num) (hM 3 (by norm_num))
              interval_cases e3
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd rfl hn3
              · have hX := consX hX he3
                obtain ⟨e0, he0, hl0, hn0, hx0⟩ := extra M 0 (by norm_num) (hM 0 (by norm_num))
                interval_cases e0
                · exact absurd rfl hn0
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx0
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 10] [0, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [2, 3, 4, 5] [0, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he0
                  exact keep2 hX hN [1, 2, 3, 4, 5, 6] [0, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e4, he4, hl4, hn4, hx4⟩ := extra M 4 (by norm_num) (hM 4 (by norm_num))
                interval_cases e4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn4
                · exact absurd (by decide) hx4
                · have hX := consX hX he4
                  exact keep2 hX hN [2, 3, 5] [0, 4, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 10, 11] [0, 4, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 10] [0, 4, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he4
                  exact keep2 hX hN [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                obtain ⟨e5, he5, hl5, hn5, hx5⟩ := extra M 5 (by norm_num) (hM 5 (by norm_num))
                interval_cases e5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [2, 3, 6, 7, 11] [0, 1, 4, 5, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [0, 2, 4, 5] [1, 3, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact absurd rfl hn5
                · exact absurd (by decide) hx5
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 10] [0, 4, 5, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
                · have hX := consX hX he5
                  exact keep2 hX hN [1, 2, 3, 6, 7, 9] [0, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 7, 11] [0, 1, 4, 5, 6, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
              · exact absurd (by decide) hx3
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 9] [0, 1, 4, 5, 6, 7, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
              · have hX := consX hX he3
                exact keep2 hX hN [2, 3, 11] [0, 1, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
            · exact absurd rfl hn10
            · have hX := consX hX he10
              exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [1, 2, 9, 10] [0, 3, 4, 5, 6, 7, 8, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [2, 10] [0, 1, 3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he2
          exact keep2 hX hN [2, 11] [0, 1, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he11
        exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he11
        exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he11
        exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he11
        exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he11
        exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he11
        exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he11
        exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hX := consX hX he11
        obtain ⟨e1, he1, hl1, hn1, hx1⟩ := extra M 1 (by norm_num) (hM 1 (by norm_num))
        interval_cases e1
        · have hX := consX hX he1
          exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd rfl hn1
        · have hX := consX hX he1
          exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx1
        · have hX := consX hX he1
          exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he1
          exact keep2 hX hN [0, 1, 2, 4, 5, 6] [3, 7, 8, 9, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he1
          exact keep2 hX hN [0, 1, 2, 4, 6, 7, 9] [3, 5, 8, 10, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he1
          exact keep2 hX hN [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he1
          exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · have hX := consX hX he1
          exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact absurd (by decide) hx1
        · have hX := consX hX he1
          exact keep2 hX hN [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd rfl hn11
    · have hX := consX hX he8
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he8
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he8
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he8
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he8
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd rfl hn8
    · have hX := consX hX he8
      exact keep2 hX hN [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hX := consX hX he8
      exact keep2 hX hN [0, 2, 4, 5, 6, 7, 9, 11] [1, 3, 8, 10] (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd (by decide) hx8

end PEqualNP.Outside.L_lib_28857_aux

theorem PEqualNP.Outside.L_lib_28857 : (
  let N : List (List ℕ) := [[1, 4], [3, 10], [0, 3], [0, 8], [1, 5], [3, 6], [1, 7], [3, 9], [0, 11], [1, 3], [2, 3], [0, 1]]
  ∀ M : List (List ℕ), M.length = 12 →
    (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  exact PEqualNP.Outside.L_lib_28857_aux.main
