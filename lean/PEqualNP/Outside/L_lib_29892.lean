import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate

namespace PEqualNP.Outside.L_lib_29892

theorem extra (L : List ℕ) (n v : ℕ) (K : List ℕ) (d : ℕ) (hR : ∀ w ∈ L, w < n ∧ w ≠ v)
    (hd : K.length < d) (hC : d ≤ L.toFinset.card) : ∃ e ∈ L, e < n ∧ e ≠ v ∧ e ∉ K := by
  by_contra hc
  have hsub : L.toFinset ⊆ K.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    by_contra hxK
    exact hc ⟨x, hx, (hR x hx).1, (hR x hx).2, hxK⟩
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le K
  omega

theorem enil (M : List (List ℕ)) : ∀ e ∈ ([] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 [] := by
  intro e he
  cases he

theorem econs {M : List (List ℕ)} {v w : ℕ} {E : List (ℕ × ℕ)} (h : w ∈ M.getD v [])
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 []) : ∀ e ∈ (v, w) :: E, e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact h
  · exact hE e he

theorem leaf (n a b : ℕ) (N M : List (List ℕ)) (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 []) (s P Q : List ℕ)
    (hc : a ∈ P ∧ b ∈ Q ∧ (∀ v ∈ P ++ Q, v < n ∧ (s.getD v 0 ∈ N.getD v [] ∨ (v, s.getD v 0) ∈ E)) ∧
      (∀ v ∈ P, s.getD v 0 ∈ P) ∧ (∀ v ∈ Q, s.getD v 0 ∈ Q) ∧ (∀ v ∈ P, v ∉ Q)) :
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨hPa, hQb, hA, hPc, hQc, hPQ⟩ := hc
  have arc : ∀ v ∈ P ++ Q, s.getD v 0 ∈ M.getD v [] := by
    intro v hv
    obtain ⟨hv, h | h⟩ := hA v hv
    · exact hN v hv _ h
    · exact hE _ h
  have hp : ∀ i, (fun v => s.getD v 0)^[i] a ∈ P := by
    intro i
    induction i with
    | zero => exact hPa
    | succ i ih => rw [Function.iterate_succ_apply']; exact hPc _ ih
  have hq : ∀ i, (fun v => s.getD v 0)^[i] b ∈ Q := by
    intro i
    induction i with
    | zero => exact hQb
    | succ i ih => rw [Function.iterate_succ_apply']; exact hQc _ ih
  refine ⟨fun i => (fun v => s.getD v 0)^[i] a, fun i => (fun v => s.getD v 0)^[i] b, rfl, rfl,
    fun i => ⟨?_, ?_⟩, fun i j h => hPQ _ (hp i) ?_⟩
  · show (fun v => s.getD v 0)^[i + 1] a ∈ M.getD ((fun v => s.getD v 0)^[i] a) []
    rw [Function.iterate_succ_apply']
    exact arc _ (List.mem_append_left _ (hp i))
  · show (fun v => s.getD v 0)^[i + 1] b ∈ M.getD ((fun v => s.getD v 0)^[i] b) []
    rw [Function.iterate_succ_apply']
    exact arc _ (List.mem_append_right _ (hq i))
  · have h' : (fun v => s.getD v 0)^[i] a = (fun v => s.getD v 0)^[j] b := h
    rw [h']
    exact hq j

def N0 : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [4, 5], [6, 15], [0, 6]]

theorem wt2 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 2, 11, 12, 6, 14, 1, 8, 9, 0, 0, 3, 4, 5, 15, 0] [2, 11, 3, 12, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9] (by decide +kernel)

theorem wt3 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 2, 11, 12, 6, 14, 1, 8, 9, 3, 0, 4, 13, 5, 15, 0] [2, 11, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9, 3, 12] (by decide +kernel)

theorem wt5 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [1, 10, 11, 12, 6, 14, 2, 0, 0, 0, 3, 4, 13, 5, 15, 0] [2, 11, 4, 6] [13, 5, 14, 15, 0, 1, 10, 3, 12] (by decide +kernel)

theorem wt6 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 12, 0, 14, 1, 8, 2, 0, 3, 4, 13, 5, 6] [2, 11, 4, 0, 7, 8] [13, 5, 14, 6, 1, 10, 3, 12] (by decide +kernel)

theorem wt7 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 2 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 0, 12, 6, 0, 1, 8, 2, 0, 3, 0, 13, 4] [2, 0, 7, 8] [13, 4, 6, 1, 10, 3, 12] (by decide +kernel)

theorem wt8 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 12, 0, 14, 1, 8, 2, 0, 3, 0, 13, 5, 6] [2, 11, 0, 7, 8] [13, 5, 14, 6, 1, 10, 3, 12] (by decide +kernel)

theorem wt9 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 9 []) (h2 : 1 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 11, 0, 6, 0, 0, 8, 9, 4, 0, 1, 0, 4] [2, 11, 1] [13, 4, 6, 0, 7, 8, 9] (by decide +kernel)

theorem wt10 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 4, 6, 0, 0, 8, 9, 1, 3, 2, 0, 4] [2, 11] [13, 4, 6, 0, 7, 8, 9, 1, 10, 3] (by decide +kernel)

theorem wt11 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 4, 6, 14, 1, 8, 2, 0, 3, 5, 0, 4, 15, 0] [2, 11, 5, 14, 15, 0, 7, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt12 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 9 []) (h2 : 6 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 11, 0, 5, 14, 1, 8, 9, 4, 0, 6, 0, 5, 15, 0] [2, 11, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9, 4] (by decide +kernel)

theorem wt13 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [0, 10, 11, 4, 6, 0, 1, 8, 2, 0, 3, 7, 0, 4] [2, 11, 7, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt14 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [0, 10, 11, 4, 6, 0, 1, 0, 2, 0, 3, 8, 0, 4] [2, 11, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt15 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [0, 10, 11, 4, 6, 0, 1, 0, 0, 2, 3, 9, 0, 4] [2, 11, 9] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt16 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 9 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 0, 6, 0, 0, 8, 9, 4, 2, 10, 0, 4] [2, 11, 10] [13, 4, 6, 0, 7, 8, 9] (by decide +kernel)

theorem wt17 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 11 []) (h2 : 0 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 4, 6, 0, 1, 8, 2, 0, 3, 12, 0, 4] [2, 11, 12, 0, 7, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt18 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 2 []) (h2 : 4 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 1, 0, 6, 0, 0, 8, 9, 4, 0, 0, 0, 4] [2, 1] [13, 4, 6, 0, 7, 8, 9] (by decide +kernel)

theorem wt19 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 2, 11, 0, 6, 14, 1, 8, 9, 5, 0, 4, 0, 5, 15, 0] [2, 11, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9] (by decide +kernel)

theorem wt21 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 2, 11, 0, 6, 14, 1, 8, 9, 7, 0, 4, 0, 5, 15, 0] [2, 11, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9] (by decide +kernel)

theorem wt22 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 2, 11, 0, 6, 14, 1, 8, 9, 8, 0, 4, 0, 5, 15, 0] [2, 11, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9] (by decide +kernel)

theorem wt23 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 2, 11, 12, 6, 14, 1, 8, 9, 10, 3, 4, 13, 5, 15, 0] [2, 11, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9, 10, 3, 12] (by decide +kernel)

theorem wt24 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 2 []) (h2 : 11 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 1, 12, 0, 14, 0, 8, 9, 11, 0, 3, 13, 5, 15, 0] [2, 1] [13, 5, 14, 15, 0, 7, 8, 9, 11, 3, 12] (by decide +kernel)

theorem wt25 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 2, 11, 0, 6, 14, 1, 8, 9, 12, 0, 4, 13, 5, 15, 0] [2, 11, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9, 12] (by decide +kernel)

theorem wt26 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 2, 11, 0, 6, 14, 1, 8, 9, 13, 0, 4, 0, 5, 15, 0] [2, 11, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9] (by decide +kernel)

theorem wt27 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 2, 11, 0, 6, 14, 1, 8, 9, 14, 0, 4, 0, 5, 15, 0] [2, 11, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9] (by decide +kernel)

theorem wt28 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 2, 11, 0, 6, 14, 1, 8, 9, 15, 0, 4, 0, 5, 15, 0] [2, 11, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9] (by decide +kernel)

theorem wt34 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 4, 6, 0, 1, 8, 2, 0, 3, 15, 0, 4, 0, 0] [2, 11, 15, 0, 7, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt35 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 4, 6, 0, 1, 8, 2, 0, 3, 14, 0, 4, 15, 0] [2, 11, 14, 15, 0, 7, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt36 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 2 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 15, 4, 6, 0, 1, 8, 2, 0, 3, 0, 0, 4, 0, 0] [2, 15, 0, 7, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt37 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 2 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 14, 4, 6, 0, 1, 8, 2, 0, 3, 0, 0, 4, 15, 0] [2, 14, 15, 0, 7, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt38 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 12, 15, 14, 1, 8, 2, 0, 3, 4, 13, 5, 6, 0] [2, 11, 4, 15, 0, 7, 8] [13, 5, 14, 6, 1, 10, 3, 12] (by decide +kernel)

theorem wt39 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 12, 14, 6, 1, 8, 2, 0, 3, 4, 13, 5, 15, 0] [2, 11, 4, 14, 15, 0, 7, 8] [13, 5, 6, 1, 10, 3, 12] (by decide +kernel)

theorem wt52 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 4 []) (h2 : 15 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 3, 12, 13, 0, 1, 0, 0, 0, 0, 0, 15, 4, 0, 6] [2, 3, 12, 15, 6, 1] [13, 4] (by decide +kernel)

theorem wt56 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 9 []) (h2 : 13 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 3, 12, 6, 14, 1, 8, 9, 11, 3, 13, 4, 5, 15, 0] [2, 3, 12, 4, 6, 1, 10] [13, 5, 14, 15, 0, 7, 8, 9, 11] (by decide +kernel)

theorem wt57 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 11 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 4, 5, 6, 1, 8, 2, 0, 3, 12, 14, 5, 15, 0] [2, 11, 12, 14, 15, 0, 7, 8] [13, 5, 6, 1, 10, 3, 4] (by decide +kernel)

theorem wt58 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 11 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 4, 5, 14, 0, 1, 0, 0, 3, 12, 11, 5, 15, 0] [2, 11, 12] [13, 5, 14, 15, 0, 7, 1, 10, 3, 4] (by decide +kernel)

theorem wt60 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 11 []) (h2 : 9 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [1, 10, 11, 4, 5, 14, 0, 0, 0, 2, 3, 12, 9, 5, 15, 0] [2, 11, 12, 9] [13, 5, 14, 15, 0, 1, 10, 3, 4] (by decide +kernel)

theorem wt61 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 11 []) (h2 : 8 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [1, 10, 11, 4, 5, 14, 0, 0, 9, 2, 3, 12, 8, 5, 15, 0] [2, 11, 12, 8, 9] [13, 5, 14, 15, 0, 1, 10, 3, 4] (by decide +kernel)

theorem wt62 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 11 []) (h2 : 7 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [1, 10, 11, 4, 5, 14, 0, 8, 2, 0, 3, 12, 7, 5, 15, 0] [2, 11, 12, 7, 8] [13, 5, 14, 15, 0, 1, 10, 3, 4] (by decide +kernel)

theorem wt64 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 3 []) (h2 : 12 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [1, 10, 3, 15, 12, 0, 0, 0, 0, 0, 3, 0, 13, 4, 0, 0] [2, 3, 15, 0, 1, 10] [13, 4, 12] (by decide +kernel)

theorem wt65 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [0, 10, 11, 12, 11, 6, 1, 0, 0, 0, 3, 4, 13, 5] [2, 11, 4] [13, 5, 6, 1, 10, 3, 12] (by decide +kernel)

theorem wt66 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 11 []) (h2 : 15 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 4, 6, 6, 1, 8, 2, 0, 3, 12, 15, 5, 0, 0] [2, 11, 12, 15, 0, 7, 8] [13, 5, 6, 1, 10, 3, 4] (by decide +kernel)

theorem wt70 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 15, 3, 4, 10, 6, 0, 1, 0, 0, 3, 0, 0, 5, 0, 6] [2, 3, 4, 10] [13, 5, 6, 0, 7, 1, 15] (by decide +kernel)

theorem wt71 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [0, 10, 11, 12, 9, 6, 1, 0, 0, 2, 3, 4, 13, 5] [2, 11, 4, 9] [13, 5, 6, 1, 10, 3, 12] (by decide +kernel)

theorem wt72 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [0, 10, 11, 12, 8, 6, 1, 0, 2, 0, 3, 4, 13, 5] [2, 11, 4, 8] [13, 5, 6, 1, 10, 3, 12] (by decide +kernel)

theorem wt73 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [0, 10, 11, 12, 7, 6, 1, 8, 2, 0, 3, 4, 13, 5] [2, 11, 4, 7, 8] [13, 5, 6, 1, 10, 3, 12] (by decide +kernel)

theorem wt86 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 12, 6, 14, 11, 1, 0, 0, 3, 4, 13, 5, 15, 0] [2, 11, 4, 6] [13, 5, 14, 15, 0, 7, 1, 10, 3, 12] (by decide +kernel)

theorem wt87 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 15 ∈ M.getD 10 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 3, 4, 3, 14, 0, 8, 9, 1, 15, 0, 0, 5, 15, 6] [2, 3, 4] [13, 5, 14, 15, 6, 0, 7, 8, 9, 1, 10] (by decide +kernel)

theorem wt93 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 8 ∈ M.getD 10 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 3, 4, 3, 6, 1, 0, 9, 1, 8, 0, 0, 5] [2, 3, 4] [13, 5, 6, 1, 10, 8, 9] (by decide +kernel)

theorem wt94 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 7 ∈ M.getD 10 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 3, 4, 3, 14, 1, 8, 9, 1, 7, 0, 0, 5, 6] [2, 3, 4] [13, 5, 14, 6, 1, 10, 7, 8, 9] (by decide +kernel)

theorem wt99 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 0 ∈ M.getD 10 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 4, 3, 6, 1, 1, 0, 0, 0, 4, 0, 5] [2, 11, 4, 3] [13, 5, 6, 1, 10, 0, 7] (by decide +kernel)

theorem wt104 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 12, 6, 14, 4, 1, 0, 0, 3, 4, 13, 5, 15, 0] [2, 11, 4, 6] [13, 5, 14, 15, 0, 7, 1, 10, 3, 12] (by decide +kernel)

theorem wt105 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 5 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 3, 4, 1, 14, 5, 0, 0, 0, 0, 0, 0, 5, 6] [2, 3, 4, 1] [13, 5, 14, 6] (by decide +kernel)

theorem wt106 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [0, 10, 11, 12, 2, 6, 1, 0, 0, 0, 3, 4, 13, 5] [2, 11, 4] [13, 5, 6, 1, 10, 3, 12] (by decide +kernel)

theorem wt107 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 4 []) (h2 : 5 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 0, 3, 4, 10, 14, 5, 0, 0, 0, 2, 0, 0, 5, 6] [2, 3, 4, 10] [13, 5, 14, 6] (by decide +kernel)

theorem wt109 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 6 []) (h2 : 1 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 11, 0, 0, 6, 5, 0, 0, 0, 0, 1, 0, 5] [2, 11, 1] [13, 5, 6] (by decide +kernel)

theorem wt110 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [1, 10, 11, 12, 6, 14, 7, 8, 2, 0, 3, 4, 13, 5, 15, 0] [2, 11, 4, 6, 7, 8] [13, 5, 14, 15, 0, 1, 10, 3, 12] (by decide +kernel)

theorem wt111 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 12, 6, 14, 8, 1, 2, 0, 3, 4, 13, 5, 15, 0] [2, 11, 4, 6, 8] [13, 5, 14, 15, 0, 7, 1, 10, 3, 12] (by decide +kernel)

theorem wt112 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 11, 12, 6, 14, 9, 1, 0, 2, 3, 4, 13, 5, 15, 0] [2, 11, 4, 6, 9] [13, 5, 14, 15, 0, 7, 1, 10, 3, 12] (by decide +kernel)

theorem wt113 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 10 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 11, 12, 1, 14, 10, 0, 0, 0, 3, 4, 13, 5, 6] [2, 11, 4, 1] [13, 5, 14, 6, 10, 3, 12] (by decide +kernel)

theorem wt114 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 6 []) (h2 : 1 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 11, 12, 0, 6, 10, 0, 0, 0, 3, 1, 13, 5] [2, 11, 1] [13, 5, 6, 10, 3, 12] (by decide +kernel)

theorem wt116 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 13 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 3, 4, 1, 14, 13, 0, 0, 0, 0, 0, 0, 5, 6] [2, 3, 4, 1] [13, 5, 14, 6] (by decide +kernel)

theorem wt117 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 4 []) (h2 : 13 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 0, 3, 4, 10, 14, 13, 0, 0, 0, 2, 0, 0, 5, 6] [2, 3, 4, 10] [13, 5, 14, 6] (by decide +kernel)

theorem wt121 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 6 []) (h2 : 1 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 11, 0, 0, 14, 14, 0, 0, 0, 0, 1, 0, 5, 6] [2, 11, 1] [13, 5, 14, 6] (by decide +kernel)

theorem wt135 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 15, 11, 0, 6, 0, 1, 0, 0, 0, 2, 10, 0, 4, 0, 6] [2, 11, 10] [13, 4, 6, 1, 15] (by decide +kernel)

theorem wt136 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 14, 11, 0, 0, 14, 0, 8, 9, 1, 2, 10, 0, 5, 15, 0] [2, 11, 10] [13, 5, 14, 15, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt137 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 13, 11, 0, 6, 0, 1, 0, 0, 0, 2, 10, 0, 4] [2, 11, 10] [13, 4, 6, 1] (by decide +kernel)

theorem wt138 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 12, 11, 0, 6, 0, 1, 0, 0, 0, 2, 10, 13, 4] [2, 11, 10] [13, 4, 6, 1, 12] (by decide +kernel)

theorem wt139 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 4 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 3, 12, 13, 0, 0, 8, 9, 2, 0, 0, 14, 4, 15, 0] [2, 3, 12, 14, 15, 0, 7, 8, 9] [13, 4] (by decide +kernel)

theorem wt140 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 3 []) (h2 : 12 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 3, 14, 12, 0, 1, 0, 0, 0, 0, 0, 13, 4, 6] [2, 3, 14, 6, 1] [13, 4, 12] (by decide +kernel)

theorem wt141 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 1 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 11, 3, 12, 5, 6, 1, 8, 2, 0, 0, 4, 14, 5, 15, 0] [2, 3, 12, 14, 15, 0, 7, 8] [13, 5, 6, 1, 11, 4] (by decide +kernel)

theorem wt143 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 3 []) (h2 : 12 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 13, 12, 6, 1, 0, 0, 0, 3, 4, 4, 5] [2, 11, 4, 12] [13, 5, 6, 1, 10, 3] (by decide +kernel)

theorem wt146 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 8, 11, 0, 6, 0, 0, 8, 9, 1, 2, 10, 0, 4] [2, 11, 10] [13, 4, 6, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt147 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 7, 11, 0, 6, 0, 0, 8, 9, 1, 2, 10, 0, 4] [2, 11, 10] [13, 4, 6, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt148 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 6, 11, 0, 6, 0, 0, 8, 9, 1, 2, 10, 0, 4] [2, 11, 10] [13, 4, 6, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt149 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 5, 11, 0, 0, 6, 0, 8, 9, 1, 2, 10, 0, 5] [2, 11, 10] [13, 5, 6, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt150 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 4, 11, 0, 6, 0, 0, 8, 9, 1, 2, 10, 0, 4] [2, 11, 10] [13, 4, 6, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt151 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 3, 11, 4, 6, 0, 0, 8, 9, 1, 2, 10, 0, 4] [2, 11, 10] [13, 4, 6, 0, 7, 8, 9, 1, 3] (by decide +kernel)

theorem wt152 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 0, 6, 0, 0, 8, 9, 1, 2, 10, 0, 4] [2, 11, 10] [13, 4, 6, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt156 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 6 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 11, 4, 1, 6, 0, 8, 9, 6, 0, 3, 0, 5] [2, 11, 3, 4, 1] [13, 5, 6, 0, 7, 8, 9] (by decide +kernel)

theorem wt157 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 12 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 11, 0, 1, 14, 12, 0, 0, 0, 0, 4, 13, 5, 15, 6] [2, 11, 4, 1] [13, 5, 14, 15, 6, 12] (by decide +kernel)

theorem wt158 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 6 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 12, 1, 0, 0, 8, 2, 0, 3, 6, 4, 4] [2, 11, 6, 0, 7, 8] [13, 4, 1, 10, 3, 12] (by decide +kernel)

theorem wt159 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 14 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 3, 4, 1, 14, 14, 0, 0, 0, 0, 0, 0, 5, 15, 6] [2, 3, 4, 1] [13, 5, 14, 15, 6] (by decide +kernel)

theorem wt160 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 15 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 11, 0, 1, 14, 15, 0, 0, 0, 0, 4, 0, 5, 15, 6] [2, 11, 4, 1] [13, 5, 14, 15, 6] (by decide +kernel)

theorem wt162 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 4 []) (h2 : 6 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 11, 4, 10, 0, 1, 0, 0, 0, 3, 6, 0, 4] [2, 11, 6, 1] [13, 4, 10, 3] (by decide +kernel)

theorem wt163 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 9 []) (h2 : 1 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 3, 12, 6, 14, 0, 8, 9, 11, 0, 4, 1, 5, 15, 0] [2, 3, 12, 1] [13, 5, 14, 15, 0, 7, 8, 9, 11, 4, 6] (by decide +kernel)

theorem wt164 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 1 ∈ M.getD 10 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 3, 4, 3, 14, 1, 0, 0, 0, 1, 0, 0, 5, 15, 6] [2, 3, 4] [13, 5, 14, 15, 6, 1, 10] (by decide +kernel)

theorem wt166 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 0, 10, 6, 0, 1, 0, 0, 2, 4, 0, 5] [2, 11, 4, 10] [13, 5, 6, 0, 7, 1] (by decide +kernel)

theorem wt167 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 3, 11, 12, 10, 6, 0, 1, 0, 0, 2, 4, 13, 5] [2, 11, 4, 10] [13, 5, 6, 0, 7, 1, 3, 12] (by decide +kernel)

theorem wt169 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 4 []) (h2 : 12 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 0, 11, 0, 10, 6, 12, 0, 0, 0, 2, 4, 13, 5] [2, 11, 4, 10] [13, 5, 6, 12] (by decide +kernel)

theorem wt171 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 4 []) (h2 : 15 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 0, 3, 12, 10, 6, 15, 0, 0, 0, 3, 0, 4, 5, 0, 6] [2, 3, 12, 4, 10] [13, 5, 6, 15] (by decide +kernel)

theorem wt173 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 3 []) (h2 : 4 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 11, 1, 5, 14, 0, 8, 9, 4, 0, 3, 0, 5, 15, 0] [2, 11, 3, 1] [13, 5, 14, 15, 0, 7, 8, 9, 4] (by decide +kernel)

theorem wt174 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 3 []) (h2 : 4 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 2, 5, 14, 0, 8, 9, 4, 0, 3, 0, 5, 15, 0] [2, 11, 3] [13, 5, 14, 15, 0, 7, 8, 9, 4] (by decide +kernel)

theorem wt176 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 1 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 4, 3, 12, 5, 6, 1, 8, 9, 2, 0, 0, 14, 4, 15, 0] [2, 3, 12, 14, 15, 0, 7, 8, 9] [13, 4, 5, 6, 1] (by decide +kernel)

theorem wt177 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 5, 11, 0, 6, 14, 10, 8, 9, 1, 2, 4, 0, 5, 15, 0] [2, 11, 4, 6, 10] [13, 5, 14, 15, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt179 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 6, 11, 0, 10, 6, 1, 0, 0, 0, 2, 4, 0, 5] [2, 11, 4, 10] [13, 5, 6, 1] (by decide +kernel)

theorem wt180 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 7, 11, 0, 6, 14, 10, 8, 9, 1, 2, 4, 0, 5, 15, 0] [2, 11, 4, 6, 10] [13, 5, 14, 15, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt181 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 8, 11, 0, 6, 14, 10, 8, 9, 1, 2, 4, 0, 5, 15, 0] [2, 11, 4, 6, 10] [13, 5, 14, 15, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt182 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 12, 11, 0, 6, 14, 10, 8, 9, 1, 2, 4, 13, 5, 15, 0] [2, 11, 4, 6, 10] [13, 5, 14, 15, 0, 7, 8, 9, 1, 12] (by decide +kernel)

theorem wt183 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 13, 11, 0, 6, 14, 10, 8, 9, 1, 2, 4, 0, 5, 15, 0] [2, 11, 4, 6, 10] [13, 5, 14, 15, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt184 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 14, 11, 0, 6, 14, 10, 8, 9, 1, 2, 4, 0, 5, 15, 0] [2, 11, 4, 6, 10] [13, 5, 14, 15, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt190 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 9 []) (h2 : 1 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 3, 12, 6, 6, 0, 8, 9, 4, 0, 0, 1, 5] [2, 3, 12, 1] [13, 5, 6, 0, 7, 8, 9, 4] (by decide +kernel)

theorem wt191 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 9 []) (h2 : 1 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 11, 12, 0, 14, 0, 8, 9, 6, 0, 3, 1, 5, 15, 0] [2, 11, 3, 12, 1] [13, 5, 14, 15, 0, 7, 8, 9, 6] (by decide +kernel)

theorem wt195 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 10 []) (h2 : 2 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 3, 12, 6, 6, 1, 0, 0, 0, 4, 0, 2, 5] [2, 3, 12] [13, 5, 6, 1, 10, 4] (by decide +kernel)

theorem wt202 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 1 []) (h2 : 2 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 4, 3, 12, 6, 6, 1, 0, 0, 0, 0, 0, 2, 5] [2, 3, 12] [13, 5, 6, 1, 4] (by decide +kernel)

theorem wt204 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 1 []) (h2 : 2 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 11, 3, 12, 6, 6, 1, 0, 0, 0, 0, 4, 2, 5] [2, 3, 12] [13, 5, 6, 1, 11, 4] (by decide +kernel)

theorem wt209 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 9 []) (h2 : 2 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 12, 6, 0, 0, 8, 9, 4, 0, 3, 2, 4] [2, 11, 3, 12] [13, 4, 6, 0, 7, 8, 9] (by decide +kernel)

theorem wt210 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 9 []) (h2 : 2 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 12, 0, 14, 0, 8, 9, 6, 0, 3, 2, 5, 15, 0] [2, 11, 3, 12] [13, 5, 14, 15, 0, 7, 8, 9, 6] (by decide +kernel)

theorem wt219 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 6 []) (h2 : 1 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 12, 6, 0, 3, 0, 0, 0, 2, 1, 13, 4] [2, 11, 1, 10] [13, 4, 6, 3, 12] (by decide +kernel)

theorem wt226 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 2 []) (h2 : 11 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 4, 12, 6, 14, 1, 8, 9, 11, 0, 3, 13, 5, 15, 0] [2, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9, 11, 3, 12] (by decide +kernel)

theorem wt227 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 2 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [7, 10, 5, 4, 6, 14, 1, 8, 2, 0, 3, 0, 0, 4, 15, 0] [2, 5, 14, 15, 0, 7, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt228 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 2 []) (h2 : 11 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 6, 12, 0, 14, 1, 8, 9, 11, 0, 3, 13, 5, 15, 0] [2, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9, 11, 3, 12] (by decide +kernel)

theorem wt229 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 2 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [0, 10, 7, 4, 6, 0, 1, 8, 2, 0, 3, 0, 0, 4] [2, 7, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt230 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 2 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [0, 10, 8, 4, 6, 0, 1, 0, 2, 0, 3, 0, 0, 4] [2, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt231 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 2 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (enil M)) [0, 10, 9, 4, 6, 0, 1, 0, 0, 2, 3, 0, 0, 4] [2, 9] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt233 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 2 []) (h2 : 11 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 10, 0, 5, 14, 0, 8, 9, 11, 2, 4, 0, 5, 15, 0] [2, 10] [13, 5, 14, 15, 0, 7, 8, 9, 11, 4] (by decide +kernel)

theorem wt240 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 6 []) (h2 : 1 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 11, 0, 0, 6, 12, 0, 0, 0, 0, 1, 13, 5] [2, 11, 1] [13, 5, 6, 12] (by decide +kernel)

theorem wt242 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 3 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 11, 12, 1, 14, 3, 0, 0, 0, 0, 4, 13, 5, 6] [2, 11, 4, 1] [13, 5, 14, 6, 3, 12] (by decide +kernel)

theorem wt244 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 9 []) (h2 : 3 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 12, 5, 14, 0, 8, 9, 4, 0, 3, 3, 5, 15, 0] [2, 11, 3, 12] [13, 5, 14, 15, 0, 7, 8, 9, 4] (by decide +kernel)

theorem wt245 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 9 []) (h2 : 3 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 12, 0, 14, 0, 8, 9, 6, 0, 3, 3, 5, 15, 0] [2, 11, 3, 12] [13, 5, 14, 15, 0, 7, 8, 9, 6] (by decide +kernel)

theorem wt247 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 11 []) (h2 : 5 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 4, 6, 14, 1, 8, 2, 0, 3, 12, 5, 4, 15, 0] [2, 11, 12, 5, 14, 15, 0, 7, 8] [13, 4, 6, 1, 10, 3] (by decide +kernel)

theorem wt248 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 9 []) (h2 : 6 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 3, 12, 5, 14, 1, 8, 9, 11, 0, 4, 6, 5, 15, 0] [2, 3, 12, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9, 11, 4] (by decide +kernel)

theorem wt249 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 9 []) (h2 : 6 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 11, 12, 5, 14, 1, 8, 9, 4, 0, 3, 6, 5, 15, 0] [2, 11, 3, 12, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9, 4] (by decide +kernel)

theorem wt250 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 4 []) (h2 : 6 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 4, 10, 14, 0, 8, 9, 6, 3, 4, 0, 5, 15, 0] [2, 11, 4, 10, 3] [13, 5, 14, 15, 0, 7, 8, 9, 6] (by decide +kernel)

theorem wt251 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 9 []) (h2 : 10 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 3, 12, 5, 14, 0, 8, 9, 4, 2, 0, 10, 5, 15, 0] [2, 3, 12, 10] [13, 5, 14, 15, 0, 7, 8, 9, 4] (by decide +kernel)

theorem wt258 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 11, 3, 12, 5, 14, 0, 8, 9, 1, 3, 4, 10, 5, 15, 0] [2, 3, 12, 10] [13, 5, 14, 15, 0, 7, 8, 9, 1, 11, 4] (by decide +kernel)

theorem wt261 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 3 []) (h2 : 4 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 11, 6, 5, 14, 1, 8, 9, 4, 0, 3, 0, 4, 15, 0] [2, 11, 3, 6, 1] [13, 4, 5, 14, 15, 0, 7, 8, 9] (by decide +kernel)

theorem wt264 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 3 []) (h2 : 4 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 10, 5, 14, 0, 8, 9, 4, 2, 3, 0, 5, 15, 0] [2, 11, 3, 10] [13, 5, 14, 15, 0, 7, 8, 9, 4] (by decide +kernel)

theorem wt273 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 1 []) (h2 : 0 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 4, 11, 12, 6, 0, 1, 8, 2, 0, 0, 3, 0, 4] [2, 11, 3, 12, 0, 7, 8] [13, 4, 6, 1] (by decide +kernel)

theorem wt275 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 1 []) (h2 : 0 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 11, 3, 12, 6, 0, 1, 8, 2, 0, 0, 4, 0, 4] [2, 3, 12, 0, 7, 8] [13, 4, 6, 1, 11] (by decide +kernel)

theorem wt277 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 10 []) (h2 : 0 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 12, 5, 6, 1, 8, 2, 0, 4, 3, 0, 5] [2, 11, 3, 12, 0, 7, 8] [13, 5, 6, 1, 10, 4] (by decide +kernel)

theorem wt283 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 1 []) (h2 : 5 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 4, 11, 12, 6, 14, 1, 8, 2, 0, 0, 3, 5, 4, 15, 0] [2, 11, 3, 12, 5, 14, 15, 0, 7, 8] [13, 4, 6, 1] (by decide +kernel)

theorem wt284 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 1 []) (h2 : 7 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 4, 3, 12, 6, 0, 1, 8, 2, 0, 0, 0, 7, 4] [2, 3, 12, 7, 8] [13, 4, 6, 1] (by decide +kernel)

theorem wt286 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 10 []) (h2 : 8 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 12, 5, 14, 0, 1, 2, 0, 4, 3, 8, 5, 15, 0] [2, 11, 3, 12, 8] [13, 5, 14, 15, 0, 7, 1, 10, 4] (by decide +kernel)

theorem wt297 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 10 []) (h2 : 5 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 3, 12, 6, 14, 1, 8, 2, 0, 4, 0, 5, 4, 15, 0] [2, 3, 12, 5, 14, 15, 0, 7, 8] [13, 4, 6, 1, 10] (by decide +kernel)

theorem wt300 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 6 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 4, 3, 14, 0, 8, 9, 6, 0, 4, 0, 5, 6] [2, 11, 4, 3] [13, 5, 14, 6, 0, 7, 8, 9] (by decide +kernel)

theorem wt301 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 3 []) (h2 : 12 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 0, 12, 14, 0, 8, 9, 1, 3, 4, 4, 5, 15, 0] [2, 11, 4, 12] [13, 5, 14, 15, 0, 7, 8, 9, 1, 10, 3] (by decide +kernel)

theorem wt304 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 3 []) (h2 : 12 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 5, 12, 14, 0, 1, 0, 0, 3, 4, 4, 5, 15, 0] [2, 11, 4, 12] [13, 5, 14, 15, 0, 7, 1, 10, 3] (by decide +kernel)

theorem wt306 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 4 []) (h2 : 6 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 12, 12, 14, 0, 8, 9, 6, 0, 3, 4, 5, 6] [2, 11, 3, 12, 4] [13, 5, 14, 6, 0, 7, 8, 9] (by decide +kernel)

theorem wt311 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 4 []) (h2 : 6 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 0, 13, 0, 0, 8, 2, 0, 0, 6, 0, 4] [2, 11, 6, 0, 7, 8] [13, 4] (by decide +kernel)

theorem wt312 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 4 []) (h2 : 6 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 12, 13, 0, 0, 1, 0, 0, 3, 3, 6, 4] [2, 11, 3, 12, 6, 0, 7, 1, 10] [13, 4] (by decide +kernel)

theorem wt313 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 1 []) (h2 : 7 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [1, 11, 3, 12, 5, 14, 0, 8, 9, 2, 0, 4, 7, 5, 15, 0] [2, 3, 12, 7, 8, 9] [13, 5, 14, 15, 0, 1, 11, 4] (by decide +kernel)

theorem wt315 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 10 []) (h2 : 7 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [1, 10, 11, 12, 5, 14, 0, 8, 9, 2, 4, 3, 7, 5, 15, 0] [2, 11, 3, 12, 7, 8, 9] [13, 5, 14, 15, 0, 1, 10, 4] (by decide +kernel)

theorem wt318 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 10 []) (h2 : 9 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 12, 5, 14, 0, 1, 0, 2, 4, 3, 9, 5, 15, 0] [2, 11, 3, 12, 9] [13, 5, 14, 15, 0, 7, 1, 10, 4] (by decide +kernel)

theorem wt321 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 10 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 12, 6, 0, 1, 0, 0, 0, 4, 3, 11, 4] [2, 11, 3, 12] [13, 4, 6, 1, 10] (by decide +kernel)

theorem wt322 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 10 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 12, 6, 0, 1, 0, 0, 0, 6, 3, 11, 4] [2, 11, 3, 12] [13, 4, 6, 1, 10] (by decide +kernel)

theorem wt323 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 9 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 3, 12, 0, 14, 0, 8, 9, 6, 0, 3, 11, 5, 15, 0] [2, 3, 12, 11] [13, 5, 14, 15, 0, 7, 8, 9, 6] (by decide +kernel)

theorem wt324 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 9 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 12, 5, 14, 0, 8, 9, 4, 0, 3, 11, 5, 15, 0] [2, 11, 3, 12] [13, 5, 14, 15, 0, 7, 8, 9, 4] (by decide +kernel)

theorem wt328 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 6 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 12, 3, 0, 0, 8, 9, 2, 0, 6, 13, 4] [2, 11, 6, 0, 7, 8, 9] [13, 4, 3, 12] (by decide +kernel)

theorem wt333 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 4 []) (h2 : 6 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 6, 13, 4] [2, 11, 6, 0, 7, 8] [13, 4, 12] (by decide +kernel)

theorem wt334 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 3 []) (h2 : 4 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 11, 5, 14, 0, 8, 9, 4, 0, 3, 0, 5, 15, 0] [2, 11, 3] [13, 5, 14, 15, 0, 7, 8, 9, 4] (by decide +kernel)

theorem wt335 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 1 []) (h2 : 15 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 11, 3, 12, 5, 6, 1, 8, 2, 0, 0, 4, 15, 5, 0, 0] [2, 3, 12, 15, 0, 7, 8] [13, 5, 6, 1, 11, 4] (by decide +kernel)

theorem wt338 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 10 []) (h2 : 15 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 12, 6, 6, 1, 8, 2, 0, 4, 3, 15, 5, 0, 0] [2, 11, 3, 12, 15, 0, 7, 8] [13, 5, 6, 1, 10, 4] (by decide +kernel)

theorem wt342 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 10 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 12, 6, 0, 1, 8, 2, 0, 4, 3, 14, 4, 15, 0] [2, 11, 3, 12, 14, 15, 0, 7, 8] [13, 4, 6, 1, 10] (by decide +kernel)

theorem wt344 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 4 []) (h2 : 14 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 0, 11, 4, 10, 14, 14, 0, 0, 0, 2, 3, 0, 5, 15, 6] [2, 11, 3, 4, 10] [13, 5, 14, 15, 6] (by decide +kernel)

theorem wt345 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 5 ∈ M.getD 10 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 4, 3, 14, 1, 0, 0, 0, 5, 3, 0, 5, 15, 6] [2, 11, 3, 4] [13, 5, 14, 15, 6, 1, 10] (by decide +kernel)

theorem wt346 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 9 ∈ M.getD 10 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 4, 3, 14, 1, 0, 0, 1, 9, 3, 0, 5, 15, 6] [2, 11, 3, 4] [13, 5, 14, 15, 6, 1, 10, 9] (by decide +kernel)

theorem wt347 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 12 ∈ M.getD 10 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 4, 3, 14, 1, 0, 0, 0, 12, 3, 13, 5, 15, 6] [2, 11, 3, 4] [13, 5, 14, 15, 6, 1, 10, 12] (by decide +kernel)

theorem wt348 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 14 ∈ M.getD 10 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 4, 3, 14, 1, 0, 0, 0, 14, 3, 0, 5, 15, 6] [2, 11, 3, 4] [13, 5, 14, 15, 6, 1, 10] (by decide +kernel)

theorem wt349 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 3 []) (h2 : 12 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 7, 12, 14, 1, 8, 9, 1, 3, 4, 4, 5, 15, 6] [2, 11, 4, 12] [13, 5, 14, 15, 6, 1, 10, 3, 7, 8, 9] (by decide +kernel)

theorem wt362 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 3 []) (h2 : 12 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 8, 12, 14, 0, 8, 9, 1, 3, 4, 4, 5, 15, 0] [2, 11, 4, 12] [13, 5, 14, 15, 0, 7, 8, 9, 1, 10, 3] (by decide +kernel)

theorem wt363 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 3 []) (h2 : 12 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 11, 9, 12, 14, 0, 8, 9, 1, 3, 4, 4, 5, 15, 0] [2, 11, 4, 12] [13, 5, 14, 15, 0, 7, 8, 9, 1, 10, 3] (by decide +kernel)

theorem wt365 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 9 []) (h2 : 12 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 2, 3, 4, 6, 14, 1, 8, 9, 11, 0, 12, 13, 5, 15, 0] [2, 3, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9, 11, 12] (by decide +kernel)

theorem wt366 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 9 []) (h2 : 3 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 3, 12, 5, 14, 0, 8, 9, 11, 0, 4, 3, 5, 15, 0] [2, 3, 12] [13, 5, 14, 15, 0, 7, 8, 9, 11, 4] (by decide +kernel)

theorem wt392 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 9 []) (h2 : 10 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 12, 0, 14, 0, 8, 9, 6, 2, 3, 10, 5, 15, 0] [2, 11, 3, 12, 10] [13, 5, 14, 15, 0, 7, 8, 9, 6] (by decide +kernel)

theorem wt394 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 4 []) (h2 : 5 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 11, 12, 13, 14, 0, 8, 9, 2, 0, 3, 5, 4, 15, 0] [2, 11, 3, 12, 5, 14, 15, 0, 7, 8, 9] [13, 4] (by decide +kernel)

theorem wt396 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 1 []) (h2 : 5 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 11, 3, 12, 6, 14, 1, 8, 2, 0, 0, 4, 5, 4, 15, 0] [2, 3, 12, 5, 14, 15, 0, 7, 8] [13, 4, 6, 1, 11] (by decide +kernel)

theorem wt407 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 4 []) (h2 : 7 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 0, 3, 12, 13, 0, 0, 8, 9, 2, 0, 0, 7, 4] [2, 3, 12, 7, 8, 9] [13, 4] (by decide +kernel)

theorem wt410 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 1 []) (h2 : 9 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 4, 11, 12, 6, 0, 1, 0, 0, 2, 0, 3, 9, 4] [2, 11, 3, 12, 9] [13, 4, 6, 1] (by decide +kernel)

theorem wt413 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 1 []) (h2 : 15 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 4, 11, 12, 5, 6, 1, 8, 2, 0, 0, 3, 15, 4, 0, 0] [2, 11, 3, 12, 15, 0, 7, 8] [13, 4, 5, 6, 1] (by decide +kernel)

theorem wt414 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 9, 11, 0, 6, 14, 10, 8, 9, 1, 2, 4, 0, 5, 15, 0] [2, 11, 4, 6, 10] [13, 5, 14, 15, 0, 7, 8, 9, 1] (by decide +kernel)

theorem wt415 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 10 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 3, 12, 0, 14, 0, 8, 9, 1, 7, 3, 11, 5, 15, 0] [2, 3, 12, 11] [13, 5, 14, 15, 0, 7, 8, 9, 1, 10] (by decide +kernel)

theorem wt416 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 10 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 3, 12, 0, 14, 0, 8, 9, 1, 1, 3, 11, 5, 15, 0] [2, 3, 12, 11] [13, 5, 14, 15, 0, 7, 8, 9, 1, 10] (by decide +kernel)

theorem wt417 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 10 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 3, 12, 0, 14, 0, 8, 9, 1, 5, 3, 11, 5, 15, 0] [2, 3, 12, 11] [13, 5, 14, 15, 0, 7, 8, 9, 1, 10] (by decide +kernel)

theorem wt418 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 10 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 3, 12, 0, 14, 0, 8, 9, 1, 9, 3, 11, 5, 15, 0] [2, 3, 12, 11] [13, 5, 14, 15, 0, 7, 8, 9, 1, 10] (by decide +kernel)

theorem wt419 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 9 []) (h2 : 11 ∈ M.getD 10 []) (h3 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (econs h3 (enil M)))) [7, 2, 3, 12, 6, 14, 1, 8, 9, 11, 11, 10, 4, 5, 15, 0] [2, 3, 12, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9, 11, 10] (by decide +kernel)

theorem wt420 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 9 []) (h2 : 12 ∈ M.getD 10 []) (h3 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (econs h3 (enil M)))) [7, 2, 3, 4, 6, 14, 1, 8, 9, 11, 12, 10, 13, 5, 15, 0] [2, 3, 4, 6, 1] [13, 5, 14, 15, 0, 7, 8, 9, 11, 10, 12] (by decide +kernel)

theorem wt421 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 10 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 3, 12, 0, 14, 0, 8, 9, 1, 13, 3, 11, 5, 15, 0] [2, 3, 12, 11] [13, 5, 14, 15, 0, 7, 8, 9, 1, 10] (by decide +kernel)

theorem wt422 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 10 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 3, 12, 0, 14, 0, 8, 9, 1, 14, 3, 11, 5, 15, 0] [2, 3, 12, 11] [13, 5, 14, 15, 0, 7, 8, 9, 1, 10] (by decide +kernel)

theorem wt423 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 10 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 3, 12, 0, 14, 0, 8, 9, 1, 15, 3, 11, 5, 15, 0] [2, 3, 12, 11] [13, 5, 14, 15, 0, 7, 8, 9, 1, 10] (by decide +kernel)

theorem wt424 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 10 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [1, 10, 3, 12, 0, 14, 0, 0, 0, 0, 0, 3, 11, 5, 15, 0] [2, 3, 12, 11] [13, 5, 14, 15, 0, 1, 10] (by decide +kernel)

theorem wt425 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 10 []) (h2 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 3, 12, 0, 14, 0, 8, 9, 1, 8, 3, 11, 5, 15, 0] [2, 3, 12, 11] [13, 5, 14, 15, 0, 7, 8, 9, 1, 10] (by decide +kernel)

theorem wt428 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 1 []) (h2 : 8 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 11, 3, 12, 6, 0, 1, 0, 9, 2, 0, 4, 8, 4] [2, 3, 12, 8, 9] [13, 4, 6, 1, 11] (by decide +kernel)

theorem wt429 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 1 []) (h2 : 9 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 11, 3, 12, 6, 14, 1, 0, 0, 2, 0, 4, 9, 5, 15, 6] [2, 3, 12, 9] [13, 5, 14, 15, 6, 1, 11, 4] (by decide +kernel)

theorem wt436 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [1, 9, 11, 0, 0, 14, 0, 0, 0, 1, 2, 10, 0, 5, 15, 0] [2, 11, 10] [13, 5, 14, 15, 0, 1, 9] (by decide +kernel)

theorem wt440 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 4 []) (h2 : 8 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 0, 11, 12, 13, 0, 0, 0, 2, 0, 0, 3, 8, 4] [2, 11, 3, 12, 8] [13, 4] (by decide +kernel)

theorem wt441 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 1 []) (h2 : 8 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 4, 11, 12, 6, 14, 1, 0, 2, 0, 0, 3, 8, 5, 15, 6] [2, 11, 3, 12, 8] [13, 5, 14, 15, 6, 1, 4] (by decide +kernel)

theorem wt442 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 4 []) (h2 : 9 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 0, 11, 12, 13, 0, 0, 0, 0, 2, 0, 3, 9, 4] [2, 11, 3, 12, 9] [13, 4] (by decide +kernel)

theorem wt447 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 4 []) (h2 : 0 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 3, 12, 13, 0, 0, 8, 9, 2, 0, 0, 0, 4] [2, 3, 12, 0, 7, 8, 9] [13, 4] (by decide +kernel)

theorem wt449 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 13 ∈ M.getD 10 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 12, 3, 14, 1, 0, 0, 0, 13, 4, 4, 5, 6] [2, 11, 4, 3, 12] [13, 5, 14, 6, 1, 10] (by decide +kernel)

theorem wt453 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 6 ∈ M.getD 10 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 12, 3, 6, 1, 0, 0, 0, 6, 4, 4, 5] [2, 11, 4, 3, 12] [13, 5, 6, 1, 10] (by decide +kernel)

theorem wt454 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 11 ∈ M.getD 10 []) (h3 : 13 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (econs h3 (enil M)))) [0, 10, 3, 12, 3, 6, 1, 0, 0, 0, 11, 13, 4, 5] [2, 3, 12, 4] [13, 5, 6, 1, 10, 11] (by decide +kernel)

theorem wt455 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 4 []) (h2 : 3 ∈ M.getD 6 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 0, 11, 12, 10, 6, 3, 0, 0, 0, 2, 4, 13, 5] [2, 11, 4, 10] [13, 5, 6, 3, 12] (by decide +kernel)

theorem wt456 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 1 []) (h2 : 10 ∈ M.getD 6 []) (h3 : 13 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (econs h3 (enil M)))) [1, 11, 3, 4, 6, 14, 10, 0, 0, 0, 3, 13, 0, 5, 15, 0] [2, 3, 4, 6, 10] [13, 5, 14, 15, 0, 1, 11] (by decide +kernel)

theorem wt457 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 2 []) (h2 : 4 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 10, 6, 0, 5, 14, 1, 8, 9, 4, 2, 0, 0, 4, 15, 0] [2, 6, 1, 10] [13, 4, 5, 14, 15, 0, 7, 8, 9] (by decide +kernel)

theorem wt458 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 2 []) (h2 : 4 ∈ M.getD 9 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [7, 0, 10, 0, 6, 0, 0, 8, 9, 4, 2, 0, 0, 4] [2, 10] [13, 4, 6, 0, 7, 8, 9] (by decide +kernel)

theorem wt459 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 6 []) (h2 : 1 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 10, 11, 0, 0, 6, 13, 0, 0, 0, 2, 1, 0, 5] [2, 11, 1, 10] [13, 5, 6] (by decide +kernel)

theorem wt460 (M : List (List ℕ)) (hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 6 []) (h2 : 1 ∈ M.getD 11 []) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 16 2 13 N0 M hN _ (econs h1 (econs h2 (enil M))) [0, 2, 11, 0, 0, 14, 15, 0, 0, 0, 0, 1, 0, 5, 15, 6] [2, 11, 1] [13, 5, 14, 15, 6] (by decide +kernel)

end PEqualNP.Outside.L_lib_29892

open PEqualNP.Outside.L_lib_29892

theorem PEqualNP.Outside.L_lib_29892 : (
  let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [4, 5], [6, 15], [0, 6]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hN : ∀ v, v < 16 → ∀ w ∈ N0.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hR : ∀ v, v < 16 → ∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v := fun v hv => (hM v hv).2.1
  have hC : ∀ v, v < 16 → 3 ≤ (M.getD v []).toFinset.card := fun v hv => (hM v hv).2.2
  obtain ⟨e1, he1, hl1, hv1, hk1⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 9 [1, 2] 3 (hR 9 (by decide)) (by decide) (hC 9 (by decide))
  have c1 : ∀ x : ℕ, x < 16 → x ≠ 9 ∧ x ∉ [1, 2] → x ∈ [0, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15] := by decide
  have m1 := c1 e1 hl1 ⟨hv1, hk1⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at m1
  rcases m1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wt2 M hN he1
  · exact wt3 M hN he1
  · obtain ⟨e2, he2, hl2, hv2, hk2⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 11 [3, 4] 3 (hR 11 (by decide)) (by decide) (hC 11 (by decide))
    have c2 : ∀ x : ℕ, x < 16 → x ≠ 11 ∧ x ∉ [3, 4] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15] := by decide
    have m2 := c2 e2 hl2 ⟨hv2, hk2⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m2
    rcases m2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wt8 M hN he2
    · exact wt9 M hN he1 he2
    · exact wt10 M hN he2
    · exact wt11 M hN he2
    · exact wt12 M hN he1 he2
    · exact wt13 M hN he2
    · exact wt14 M hN he2
    · exact wt15 M hN he2
    · exact wt16 M hN he1 he2
    · obtain ⟨e3, he3, hl3, hv3, hk3⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
      have c3 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
      have m3 := c3 e3 hl3 ⟨hv3, hk3⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m3
      rcases m3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt17 M hN he2 he3
      · exact wt190 M hN he1 he3
      · exact wt209 M hN he1 he3
      · exact wt244 M hN he1 he3
      · exact wt247 M hN he2 he3
      · exact wt249 M hN he1 he3
      · exact wt62 M hN he2 he3
      · exact wt61 M hN he2 he3
      · exact wt60 M hN he2 he3
      · exact wt251 M hN he1 he3
      · exact wt58 M hN he2 he3
      · exact wt57 M hN he2 he3
      · exact wt66 M hN he2 he3
    · obtain ⟨e4, he4, hl4, hv4, hk4⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 2 [3, 11] 3 (hR 2 (by decide)) (by decide) (hC 2 (by decide))
      have c4 : ∀ x : ℕ, x < 16 → x ≠ 2 ∧ x ∉ [3, 11] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15] := by decide
      have m4 := c4 e4 hl4 ⟨hv4, hk4⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m4
      rcases m4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt7 M hN he4
      · exact wt18 M hN he4 he1
      · obtain ⟨e5, he5, hl5, hv5, hk5⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 4 [5, 6] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
        have c5 : ∀ x : ℕ, x < 16 → x ≠ 4 ∧ x ∉ [5, 6] → x ∈ [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
        have m5 := c5 e5 hl5 ⟨hv5, hk5⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m5
        rcases m5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt6 M hN he5
        · obtain ⟨e6, he6, hl6, hv6, hk6⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 6 [0, 1] 3 (hR 6 (by decide)) (by decide) (hC 6 (by decide))
          have c6 : ∀ x : ℕ, x < 16 → x ≠ 6 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
          have m6 := c6 e6 hl6 ⟨hv6, hk6⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m6
          rcases m6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt5 M hN he6
          · exact wt242 M hN he5 he6
          · exact wt104 M hN he6
          · exact wt105 M hN he5 he6
          · exact wt110 M hN he6
          · exact wt111 M hN he6
          · exact wt112 M hN he6
          · exact wt113 M hN he5 he6
          · exact wt86 M hN he6
          · exact wt157 M hN he5 he6
          · exact wt116 M hN he5 he6
          · exact wt159 M hN he5 he6
          · exact wt160 M hN he5 he6
        · exact wt106 M hN he5
        · obtain ⟨e7, he7, hl7, hv7, hk7⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 10 [2, 3] 3 (hR 10 (by decide)) (by decide) (hC 10 (by decide))
          have c7 : ∀ x : ℕ, x < 16 → x ≠ 10 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15] := by decide
          have m7 := c7 e7 hl7 ⟨hv7, hk7⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m7
          rcases m7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt99 M hN he5 he7
          · exact wt164 M hN he5 he7
          · obtain ⟨e8, he8, hl8, hv8, hk8⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
            have c8 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
            have m8 := c8 e8 hl8 ⟨hv8, hk8⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m8
            rcases m8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt277 M hN he7 he8
            · exact wt190 M hN he1 he8
            · exact wt195 M hN he7 he8
            · exact wt244 M hN he1 he8
            · exact wt297 M hN he7 he8
            · exact wt249 M hN he1 he8
            · exact wt315 M hN he7 he8
            · exact wt286 M hN he7 he8
            · exact wt318 M hN he7 he8
            · exact wt251 M hN he1 he8
            · exact wt321 M hN he7 he8
            · exact wt342 M hN he7 he8
            · exact wt338 M hN he7 he8
          · exact wt345 M hN he5 he7
          · exact wt453 M hN he5 he7
          · exact wt94 M hN he5 he7
          · exact wt93 M hN he5 he7
          · exact wt346 M hN he5 he7
          · exact wt454 M hN he5 he7 he2
          · exact wt347 M hN he5 he7
          · exact wt449 M hN he5 he7
          · exact wt348 M hN he5 he7
          · exact wt87 M hN he5 he7
        · exact wt73 M hN he5
        · exact wt72 M hN he5
        · exact wt71 M hN he5
        · obtain ⟨e9, he9, hl9, hv9, hk9⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 6 [0, 1] 3 (hR 6 (by decide)) (by decide) (hC 6 (by decide))
          have c9 : ∀ x : ℕ, x < 16 → x ≠ 6 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
          have m9 := c9 e9 hl9 ⟨hv9, hk9⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m9
          rcases m9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt5 M hN he9
          · exact wt455 M hN he5 he9
          · exact wt104 M hN he9
          · exact wt107 M hN he5 he9
          · exact wt110 M hN he9
          · exact wt111 M hN he9
          · exact wt112 M hN he9
          · obtain ⟨e10, he10, hl10, hv10, hk10⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 1 [2, 10] 3 (hR 1 (by decide)) (by decide) (hC 1 (by decide))
            have c10 : ∀ x : ℕ, x < 16 → x ≠ 1 ∧ x ∉ [2, 10] → x ∈ [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15] := by decide
            have m10 := c10 e10 hl10 ⟨hv10, hk10⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m10
            rcases m10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt166 M hN he10 he5
            · exact wt167 M hN he10 he5
            · obtain ⟨e11, he11, hl11, hv11, hk11⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
              have c11 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
              have m11 := c11 e11 hl11 ⟨hv11, hk11⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m11
              rcases m11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt273 M hN he10 he11
              · exact wt190 M hN he1 he11
              · exact wt202 M hN he10 he11
              · exact wt244 M hN he1 he11
              · exact wt283 M hN he10 he11
              · exact wt249 M hN he1 he11
              · exact wt284 M hN he10 he11
              · exact wt441 M hN he10 he11
              · exact wt410 M hN he10 he11
              · exact wt251 M hN he1 he11
              · exact wt324 M hN he1 he11
              · exact wt176 M hN he10 he11
              · exact wt413 M hN he10 he11
            · exact wt177 M hN he10 he9
            · exact wt179 M hN he10 he5
            · exact wt180 M hN he10 he9
            · exact wt181 M hN he10 he9
            · exact wt414 M hN he10 he9
            · exact wt456 M hN he10 he9 he2
            · exact wt182 M hN he10 he9
            · exact wt183 M hN he10 he9
            · exact wt184 M hN he10 he9
            · exact wt70 M hN he10 he5
          · exact wt86 M hN he9
          · exact wt169 M hN he5 he9
          · exact wt117 M hN he5 he9
          · exact wt344 M hN he5 he9
          · exact wt171 M hN he5 he9
        · exact wt65 M hN he5
        · obtain ⟨e12, he12, hl12, hv12, hk12⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 3 [4, 12] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
          have c12 : ∀ x : ℕ, x < 16 → x ≠ 3 ∧ x ∉ [4, 12] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15] := by decide
          have m12 := c12 e12 hl12 ⟨hv12, hk12⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m12
          rcases m12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt301 M hN he12 he5
          · exact wt173 M hN he12 he1
          · exact wt174 M hN he12 he1
          · exact wt304 M hN he12 he5
          · exact wt261 M hN he12 he1
          · exact wt349 M hN he12 he5
          · exact wt362 M hN he12 he5
          · exact wt363 M hN he12 he5
          · exact wt264 M hN he12 he1
          · exact wt334 M hN he12 he1
          · exact wt143 M hN he12 he5
          · exact wt140 M hN he12 he5
          · exact wt64 M hN he12 he5
        · obtain ⟨e13, he13, hl13, hv13, hk13⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c13 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
          have m13 := c13 e13 hl13 ⟨hv13, hk13⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m13
          rcases m13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt447 M hN he5 he13
          · exact wt190 M hN he1 he13
          · exact wt209 M hN he1 he13
          · exact wt244 M hN he1 he13
          · exact wt394 M hN he5 he13
          · exact wt249 M hN he1 he13
          · exact wt407 M hN he5 he13
          · exact wt440 M hN he5 he13
          · exact wt442 M hN he5 he13
          · exact wt251 M hN he1 he13
          · exact wt324 M hN he1 he13
          · exact wt139 M hN he5 he13
          · exact wt52 M hN he5 he13
        · exact wt39 M hN he5
        · exact wt38 M hN he5
      · exact wt227 M hN he4
      · exact wt457 M hN he4 he1
      · exact wt229 M hN he4
      · exact wt230 M hN he4
      · exact wt231 M hN he4
      · exact wt458 M hN he4 he1
      · obtain ⟨e14, he14, hl14, hv14, hk14⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 4 [5, 6] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
        have c14 : ∀ x : ℕ, x < 16 → x ≠ 4 ∧ x ∉ [5, 6] → x ∈ [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
        have m14 := c14 e14 hl14 ⟨hv14, hk14⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m14
        rcases m14 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt6 M hN he14
        · obtain ⟨e15, he15, hl15, hv15, hk15⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 6 [0, 1] 3 (hR 6 (by decide)) (by decide) (hC 6 (by decide))
          have c15 : ∀ x : ℕ, x < 16 → x ≠ 6 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
          have m15 := c15 e15 hl15 ⟨hv15, hk15⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m15
          rcases m15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt5 M hN he15
          · exact wt242 M hN he14 he15
          · exact wt104 M hN he15
          · exact wt105 M hN he14 he15
          · exact wt110 M hN he15
          · exact wt111 M hN he15
          · exact wt112 M hN he15
          · exact wt113 M hN he14 he15
          · exact wt86 M hN he15
          · exact wt157 M hN he14 he15
          · exact wt116 M hN he14 he15
          · exact wt159 M hN he14 he15
          · exact wt160 M hN he14 he15
        · exact wt106 M hN he14
        · obtain ⟨e16, he16, hl16, hv16, hk16⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 10 [2, 3] 3 (hR 10 (by decide)) (by decide) (hC 10 (by decide))
          have c16 : ∀ x : ℕ, x < 16 → x ≠ 10 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15] := by decide
          have m16 := c16 e16 hl16 ⟨hv16, hk16⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m16
          rcases m16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt99 M hN he14 he16
          · exact wt164 M hN he14 he16
          · obtain ⟨e17, he17, hl17, hv17, hk17⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
            have c17 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
            have m17 := c17 e17 hl17 ⟨hv17, hk17⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m17
            rcases m17 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt277 M hN he16 he17
            · exact wt190 M hN he1 he17
            · exact wt195 M hN he16 he17
            · exact wt244 M hN he1 he17
            · exact wt297 M hN he16 he17
            · exact wt249 M hN he1 he17
            · exact wt315 M hN he16 he17
            · exact wt286 M hN he16 he17
            · exact wt318 M hN he16 he17
            · exact wt251 M hN he1 he17
            · exact wt321 M hN he16 he17
            · exact wt342 M hN he16 he17
            · exact wt338 M hN he16 he17
          · exact wt345 M hN he14 he16
          · exact wt453 M hN he14 he16
          · exact wt94 M hN he14 he16
          · exact wt93 M hN he14 he16
          · exact wt346 M hN he14 he16
          · exact wt454 M hN he14 he16 he2
          · exact wt347 M hN he14 he16
          · exact wt449 M hN he14 he16
          · exact wt348 M hN he14 he16
          · exact wt87 M hN he14 he16
        · exact wt73 M hN he14
        · exact wt72 M hN he14
        · exact wt71 M hN he14
        · obtain ⟨e18, he18, hl18, hv18, hk18⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 6 [0, 1] 3 (hR 6 (by decide)) (by decide) (hC 6 (by decide))
          have c18 : ∀ x : ℕ, x < 16 → x ≠ 6 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
          have m18 := c18 e18 hl18 ⟨hv18, hk18⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m18
          rcases m18 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt5 M hN he18
          · exact wt455 M hN he14 he18
          · exact wt104 M hN he18
          · exact wt107 M hN he14 he18
          · exact wt110 M hN he18
          · exact wt111 M hN he18
          · exact wt112 M hN he18
          · obtain ⟨e19, he19, hl19, hv19, hk19⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 1 [2, 10] 3 (hR 1 (by decide)) (by decide) (hC 1 (by decide))
            have c19 : ∀ x : ℕ, x < 16 → x ≠ 1 ∧ x ∉ [2, 10] → x ∈ [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15] := by decide
            have m19 := c19 e19 hl19 ⟨hv19, hk19⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m19
            rcases m19 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt166 M hN he19 he14
            · exact wt167 M hN he19 he14
            · obtain ⟨e20, he20, hl20, hv20, hk20⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
              have c20 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
              have m20 := c20 e20 hl20 ⟨hv20, hk20⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m20
              rcases m20 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt273 M hN he19 he20
              · exact wt190 M hN he1 he20
              · exact wt202 M hN he19 he20
              · exact wt244 M hN he1 he20
              · exact wt283 M hN he19 he20
              · exact wt249 M hN he1 he20
              · exact wt284 M hN he19 he20
              · exact wt441 M hN he19 he20
              · exact wt410 M hN he19 he20
              · exact wt251 M hN he1 he20
              · exact wt324 M hN he1 he20
              · exact wt176 M hN he19 he20
              · exact wt413 M hN he19 he20
            · exact wt177 M hN he19 he18
            · exact wt179 M hN he19 he14
            · exact wt180 M hN he19 he18
            · exact wt181 M hN he19 he18
            · exact wt414 M hN he19 he18
            · exact wt456 M hN he19 he18 he2
            · exact wt182 M hN he19 he18
            · exact wt183 M hN he19 he18
            · exact wt184 M hN he19 he18
            · exact wt70 M hN he19 he14
          · exact wt86 M hN he18
          · exact wt169 M hN he14 he18
          · exact wt117 M hN he14 he18
          · exact wt344 M hN he14 he18
          · exact wt171 M hN he14 he18
        · exact wt65 M hN he14
        · obtain ⟨e21, he21, hl21, hv21, hk21⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 3 [4, 12] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
          have c21 : ∀ x : ℕ, x < 16 → x ≠ 3 ∧ x ∉ [4, 12] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15] := by decide
          have m21 := c21 e21 hl21 ⟨hv21, hk21⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m21
          rcases m21 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt301 M hN he21 he14
          · exact wt173 M hN he21 he1
          · exact wt174 M hN he21 he1
          · exact wt304 M hN he21 he14
          · exact wt261 M hN he21 he1
          · exact wt349 M hN he21 he14
          · exact wt362 M hN he21 he14
          · exact wt363 M hN he21 he14
          · exact wt264 M hN he21 he1
          · exact wt334 M hN he21 he1
          · exact wt143 M hN he21 he14
          · exact wt140 M hN he21 he14
          · exact wt64 M hN he21 he14
        · obtain ⟨e22, he22, hl22, hv22, hk22⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c22 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
          have m22 := c22 e22 hl22 ⟨hv22, hk22⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m22
          rcases m22 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt447 M hN he14 he22
          · exact wt190 M hN he1 he22
          · exact wt209 M hN he1 he22
          · exact wt244 M hN he1 he22
          · exact wt394 M hN he14 he22
          · exact wt249 M hN he1 he22
          · exact wt407 M hN he14 he22
          · exact wt440 M hN he14 he22
          · exact wt442 M hN he14 he22
          · exact wt251 M hN he1 he22
          · exact wt324 M hN he1 he22
          · exact wt139 M hN he14 he22
          · exact wt52 M hN he14 he22
        · exact wt39 M hN he14
        · exact wt38 M hN he14
      · obtain ⟨e23, he23, hl23, hv23, hk23⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 4 [5, 6] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
        have c23 : ∀ x : ℕ, x < 16 → x ≠ 4 ∧ x ∉ [5, 6] → x ∈ [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
        have m23 := c23 e23 hl23 ⟨hv23, hk23⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m23
        rcases m23 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt6 M hN he23
        · obtain ⟨e24, he24, hl24, hv24, hk24⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 6 [0, 1] 3 (hR 6 (by decide)) (by decide) (hC 6 (by decide))
          have c24 : ∀ x : ℕ, x < 16 → x ≠ 6 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
          have m24 := c24 e24 hl24 ⟨hv24, hk24⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m24
          rcases m24 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt5 M hN he24
          · exact wt242 M hN he23 he24
          · exact wt104 M hN he24
          · exact wt105 M hN he23 he24
          · exact wt110 M hN he24
          · exact wt111 M hN he24
          · exact wt112 M hN he24
          · exact wt113 M hN he23 he24
          · exact wt86 M hN he24
          · exact wt157 M hN he23 he24
          · exact wt116 M hN he23 he24
          · exact wt159 M hN he23 he24
          · exact wt160 M hN he23 he24
        · exact wt106 M hN he23
        · obtain ⟨e25, he25, hl25, hv25, hk25⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 10 [2, 3] 3 (hR 10 (by decide)) (by decide) (hC 10 (by decide))
          have c25 : ∀ x : ℕ, x < 16 → x ≠ 10 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15] := by decide
          have m25 := c25 e25 hl25 ⟨hv25, hk25⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m25
          rcases m25 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt99 M hN he23 he25
          · exact wt164 M hN he23 he25
          · obtain ⟨e26, he26, hl26, hv26, hk26⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
            have c26 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
            have m26 := c26 e26 hl26 ⟨hv26, hk26⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m26
            rcases m26 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt277 M hN he25 he26
            · exact wt190 M hN he1 he26
            · exact wt195 M hN he25 he26
            · exact wt244 M hN he1 he26
            · exact wt297 M hN he25 he26
            · exact wt249 M hN he1 he26
            · exact wt315 M hN he25 he26
            · exact wt286 M hN he25 he26
            · exact wt318 M hN he25 he26
            · exact wt251 M hN he1 he26
            · exact wt321 M hN he25 he26
            · exact wt342 M hN he25 he26
            · exact wt338 M hN he25 he26
          · exact wt345 M hN he23 he25
          · exact wt453 M hN he23 he25
          · exact wt94 M hN he23 he25
          · exact wt93 M hN he23 he25
          · exact wt346 M hN he23 he25
          · exact wt454 M hN he23 he25 he2
          · exact wt347 M hN he23 he25
          · exact wt449 M hN he23 he25
          · exact wt348 M hN he23 he25
          · exact wt87 M hN he23 he25
        · exact wt73 M hN he23
        · exact wt72 M hN he23
        · exact wt71 M hN he23
        · obtain ⟨e27, he27, hl27, hv27, hk27⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 6 [0, 1] 3 (hR 6 (by decide)) (by decide) (hC 6 (by decide))
          have c27 : ∀ x : ℕ, x < 16 → x ≠ 6 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
          have m27 := c27 e27 hl27 ⟨hv27, hk27⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m27
          rcases m27 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt5 M hN he27
          · exact wt455 M hN he23 he27
          · exact wt104 M hN he27
          · exact wt107 M hN he23 he27
          · exact wt110 M hN he27
          · exact wt111 M hN he27
          · exact wt112 M hN he27
          · obtain ⟨e28, he28, hl28, hv28, hk28⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 1 [2, 10] 3 (hR 1 (by decide)) (by decide) (hC 1 (by decide))
            have c28 : ∀ x : ℕ, x < 16 → x ≠ 1 ∧ x ∉ [2, 10] → x ∈ [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15] := by decide
            have m28 := c28 e28 hl28 ⟨hv28, hk28⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m28
            rcases m28 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt166 M hN he28 he23
            · exact wt167 M hN he28 he23
            · obtain ⟨e29, he29, hl29, hv29, hk29⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
              have c29 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
              have m29 := c29 e29 hl29 ⟨hv29, hk29⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m29
              rcases m29 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt273 M hN he28 he29
              · exact wt190 M hN he1 he29
              · exact wt202 M hN he28 he29
              · exact wt244 M hN he1 he29
              · exact wt283 M hN he28 he29
              · exact wt249 M hN he1 he29
              · exact wt284 M hN he28 he29
              · exact wt441 M hN he28 he29
              · exact wt410 M hN he28 he29
              · exact wt251 M hN he1 he29
              · exact wt324 M hN he1 he29
              · exact wt176 M hN he28 he29
              · exact wt413 M hN he28 he29
            · exact wt177 M hN he28 he27
            · exact wt179 M hN he28 he23
            · exact wt180 M hN he28 he27
            · exact wt181 M hN he28 he27
            · exact wt414 M hN he28 he27
            · exact wt456 M hN he28 he27 he2
            · exact wt182 M hN he28 he27
            · exact wt183 M hN he28 he27
            · exact wt184 M hN he28 he27
            · exact wt70 M hN he28 he23
          · exact wt86 M hN he27
          · exact wt169 M hN he23 he27
          · exact wt117 M hN he23 he27
          · exact wt344 M hN he23 he27
          · exact wt171 M hN he23 he27
        · exact wt65 M hN he23
        · obtain ⟨e30, he30, hl30, hv30, hk30⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 3 [4, 12] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
          have c30 : ∀ x : ℕ, x < 16 → x ≠ 3 ∧ x ∉ [4, 12] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15] := by decide
          have m30 := c30 e30 hl30 ⟨hv30, hk30⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m30
          rcases m30 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt301 M hN he30 he23
          · exact wt173 M hN he30 he1
          · exact wt174 M hN he30 he1
          · exact wt304 M hN he30 he23
          · exact wt261 M hN he30 he1
          · exact wt349 M hN he30 he23
          · exact wt362 M hN he30 he23
          · exact wt363 M hN he30 he23
          · exact wt264 M hN he30 he1
          · exact wt334 M hN he30 he1
          · exact wt143 M hN he30 he23
          · exact wt140 M hN he30 he23
          · exact wt64 M hN he30 he23
        · obtain ⟨e31, he31, hl31, hv31, hk31⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c31 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
          have m31 := c31 e31 hl31 ⟨hv31, hk31⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m31
          rcases m31 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt447 M hN he23 he31
          · exact wt190 M hN he1 he31
          · exact wt209 M hN he1 he31
          · exact wt244 M hN he1 he31
          · exact wt394 M hN he23 he31
          · exact wt249 M hN he1 he31
          · exact wt407 M hN he23 he31
          · exact wt440 M hN he23 he31
          · exact wt442 M hN he23 he31
          · exact wt251 M hN he1 he31
          · exact wt324 M hN he1 he31
          · exact wt139 M hN he23 he31
          · exact wt52 M hN he23 he31
        · exact wt39 M hN he23
        · exact wt38 M hN he23
      · exact wt37 M hN he4
      · exact wt36 M hN he4
    · exact wt35 M hN he2
    · exact wt34 M hN he2
  · exact wt19 M hN he1
  · obtain ⟨e32, he32, hl32, hv32, hk32⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 4 [5, 6] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
    have c32 : ∀ x : ℕ, x < 16 → x ≠ 4 ∧ x ∉ [5, 6] → x ∈ [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
    have m32 := c32 e32 hl32 ⟨hv32, hk32⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m32
    rcases m32 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wt6 M hN he32
    · exact wt156 M hN he32 he1
    · exact wt106 M hN he32
    · exact wt300 M hN he32 he1
    · exact wt73 M hN he32
    · exact wt72 M hN he32
    · exact wt71 M hN he32
    · exact wt250 M hN he32 he1
    · exact wt65 M hN he32
    · exact wt306 M hN he32 he1
    · obtain ⟨e33, he33, hl33, hv33, hk33⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
      have c33 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
      have m33 := c33 e33 hl33 ⟨hv33, hk33⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m33
      rcases m33 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt447 M hN he32 he33
      · exact wt191 M hN he1 he33
      · exact wt210 M hN he1 he33
      · exact wt245 M hN he1 he33
      · exact wt394 M hN he32 he33
      · exact wt312 M hN he32 he33
      · exact wt407 M hN he32 he33
      · exact wt440 M hN he32 he33
      · exact wt442 M hN he32 he33
      · exact wt392 M hN he1 he33
      · exact wt323 M hN he1 he33
      · exact wt139 M hN he32 he33
      · exact wt52 M hN he32 he33
    · exact wt39 M hN he32
    · exact wt38 M hN he32
  · exact wt21 M hN he1
  · exact wt22 M hN he1
  · exact wt23 M hN he1
  · obtain ⟨e34, he34, hl34, hv34, hk34⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 2 [3, 11] 3 (hR 2 (by decide)) (by decide) (hC 2 (by decide))
    have c34 : ∀ x : ℕ, x < 16 → x ≠ 2 ∧ x ∉ [3, 11] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15] := by decide
    have m34 := c34 e34 hl34 ⟨hv34, hk34⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m34
    rcases m34 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wt7 M hN he34
    · exact wt24 M hN he34 he1
    · exact wt226 M hN he34 he1
    · exact wt227 M hN he34
    · exact wt228 M hN he34 he1
    · exact wt229 M hN he34
    · exact wt230 M hN he34
    · exact wt231 M hN he34
    · exact wt233 M hN he34 he1
    · obtain ⟨e35, he35, hl35, hv35, hk35⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 11 [3, 4] 3 (hR 11 (by decide)) (by decide) (hC 11 (by decide))
      have c35 : ∀ x : ℕ, x < 16 → x ≠ 11 ∧ x ∉ [3, 4] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15] := by decide
      have m35 := c35 e35 hl35 ⟨hv35, hk35⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m35
      rcases m35 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt8 M hN he35
      · obtain ⟨e36, he36, hl36, hv36, hk36⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 6 [0, 1] 3 (hR 6 (by decide)) (by decide) (hC 6 (by decide))
        have c36 : ∀ x : ℕ, x < 16 → x ≠ 6 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
        have m36 := c36 e36 hl36 ⟨hv36, hk36⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m36
        rcases m36 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt5 M hN he36
        · exact wt219 M hN he36 he35
        · exact wt104 M hN he36
        · exact wt109 M hN he36 he35
        · exact wt110 M hN he36
        · exact wt111 M hN he36
        · exact wt112 M hN he36
        · exact wt114 M hN he36 he35
        · exact wt86 M hN he36
        · exact wt240 M hN he36 he35
        · exact wt459 M hN he36 he35
        · exact wt121 M hN he36 he35
        · exact wt460 M hN he36 he35
      · exact wt10 M hN he35
      · exact wt11 M hN he35
      · obtain ⟨e37, he37, hl37, hv37, hk37⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 4 [5, 6] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
        have c37 : ∀ x : ℕ, x < 16 → x ≠ 4 ∧ x ∉ [5, 6] → x ∈ [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
        have m37 := c37 e37 hl37 ⟨hv37, hk37⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m37
        rcases m37 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt6 M hN he37
        · exact wt158 M hN he37 he35
        · exact wt106 M hN he37
        · exact wt328 M hN he37 he35
        · exact wt73 M hN he37
        · exact wt72 M hN he37
        · exact wt71 M hN he37
        · exact wt162 M hN he37 he35
        · exact wt65 M hN he37
        · exact wt333 M hN he37 he35
        · exact wt311 M hN he37 he35
        · exact wt39 M hN he37
        · exact wt38 M hN he37
      · exact wt13 M hN he35
      · exact wt14 M hN he35
      · exact wt15 M hN he35
      · obtain ⟨e38, he38, hl38, hv38, hk38⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 1 [2, 10] 3 (hR 1 (by decide)) (by decide) (hC 1 (by decide))
        have c38 : ∀ x : ℕ, x < 16 → x ≠ 1 ∧ x ∉ [2, 10] → x ∈ [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15] := by decide
        have m38 := c38 e38 hl38 ⟨hv38, hk38⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m38
        rcases m38 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt152 M hN he38 he35
        · exact wt151 M hN he38 he35
        · exact wt150 M hN he38 he35
        · exact wt149 M hN he38 he35
        · exact wt148 M hN he38 he35
        · exact wt147 M hN he38 he35
        · exact wt146 M hN he38 he35
        · exact wt436 M hN he38 he35
        · obtain ⟨e39, he39, hl39, hv39, hk39⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c39 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
          have m39 := c39 e39 hl39 ⟨hv39, hk39⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m39
          rcases m39 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt275 M hN he38 he39
          · exact wt163 M hN he1 he39
          · exact wt204 M hN he38 he39
          · exact wt366 M hN he1 he39
          · exact wt396 M hN he38 he39
          · exact wt248 M hN he1 he39
          · exact wt313 M hN he38 he39
          · exact wt428 M hN he38 he39
          · exact wt429 M hN he38 he39
          · exact wt258 M hN he38 he39
          · obtain ⟨e40, he40, hl40, hv40, hk40⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 10 [2, 3] 3 (hR 10 (by decide)) (by decide) (hC 10 (by decide))
            have c40 : ∀ x : ℕ, x < 16 → x ≠ 10 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15] := by decide
            have m40 := c40 e40 hl40 ⟨hv40, hk40⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m40
            rcases m40 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt424 M hN he40 he39
            · exact wt416 M hN he40 he39
            · exact wt321 M hN he40 he39
            · exact wt417 M hN he40 he39
            · exact wt322 M hN he40 he39
            · exact wt415 M hN he40 he39
            · exact wt425 M hN he40 he39
            · exact wt418 M hN he40 he39
            · exact wt419 M hN he1 he40 he35
            · exact wt420 M hN he1 he40 he35
            · exact wt421 M hN he40 he39
            · exact wt422 M hN he40 he39
            · exact wt423 M hN he40 he39
          · exact wt141 M hN he38 he39
          · exact wt335 M hN he38 he39
        · exact wt138 M hN he38 he35
        · exact wt137 M hN he38 he35
        · exact wt136 M hN he38 he35
        · exact wt135 M hN he38 he35
      · exact wt365 M hN he1 he35
      · exact wt56 M hN he1 he35
      · exact wt35 M hN he35
      · exact wt34 M hN he35
    · obtain ⟨e41, he41, hl41, hv41, hk41⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 11 [3, 4] 3 (hR 11 (by decide)) (by decide) (hC 11 (by decide))
      have c41 : ∀ x : ℕ, x < 16 → x ≠ 11 ∧ x ∉ [3, 4] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15] := by decide
      have m41 := c41 e41 hl41 ⟨hv41, hk41⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m41
      rcases m41 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt8 M hN he41
      · obtain ⟨e42, he42, hl42, hv42, hk42⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 6 [0, 1] 3 (hR 6 (by decide)) (by decide) (hC 6 (by decide))
        have c42 : ∀ x : ℕ, x < 16 → x ≠ 6 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
        have m42 := c42 e42 hl42 ⟨hv42, hk42⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m42
        rcases m42 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt5 M hN he42
        · exact wt219 M hN he42 he41
        · exact wt104 M hN he42
        · exact wt109 M hN he42 he41
        · exact wt110 M hN he42
        · exact wt111 M hN he42
        · exact wt112 M hN he42
        · exact wt114 M hN he42 he41
        · exact wt86 M hN he42
        · exact wt240 M hN he42 he41
        · exact wt459 M hN he42 he41
        · exact wt121 M hN he42 he41
        · exact wt460 M hN he42 he41
      · exact wt10 M hN he41
      · exact wt11 M hN he41
      · obtain ⟨e43, he43, hl43, hv43, hk43⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 4 [5, 6] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
        have c43 : ∀ x : ℕ, x < 16 → x ≠ 4 ∧ x ∉ [5, 6] → x ∈ [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
        have m43 := c43 e43 hl43 ⟨hv43, hk43⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m43
        rcases m43 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt6 M hN he43
        · exact wt158 M hN he43 he41
        · exact wt106 M hN he43
        · exact wt328 M hN he43 he41
        · exact wt73 M hN he43
        · exact wt72 M hN he43
        · exact wt71 M hN he43
        · exact wt162 M hN he43 he41
        · exact wt65 M hN he43
        · exact wt333 M hN he43 he41
        · exact wt311 M hN he43 he41
        · exact wt39 M hN he43
        · exact wt38 M hN he43
      · exact wt13 M hN he41
      · exact wt14 M hN he41
      · exact wt15 M hN he41
      · obtain ⟨e44, he44, hl44, hv44, hk44⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 1 [2, 10] 3 (hR 1 (by decide)) (by decide) (hC 1 (by decide))
        have c44 : ∀ x : ℕ, x < 16 → x ≠ 1 ∧ x ∉ [2, 10] → x ∈ [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15] := by decide
        have m44 := c44 e44 hl44 ⟨hv44, hk44⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m44
        rcases m44 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt152 M hN he44 he41
        · exact wt151 M hN he44 he41
        · exact wt150 M hN he44 he41
        · exact wt149 M hN he44 he41
        · exact wt148 M hN he44 he41
        · exact wt147 M hN he44 he41
        · exact wt146 M hN he44 he41
        · exact wt436 M hN he44 he41
        · obtain ⟨e45, he45, hl45, hv45, hk45⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 12 [4, 13] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c45 : ∀ x : ℕ, x < 16 → x ≠ 12 ∧ x ∉ [4, 13] → x ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15] := by decide
          have m45 := c45 e45 hl45 ⟨hv45, hk45⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m45
          rcases m45 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt275 M hN he44 he45
          · exact wt163 M hN he1 he45
          · exact wt204 M hN he44 he45
          · exact wt366 M hN he1 he45
          · exact wt396 M hN he44 he45
          · exact wt248 M hN he1 he45
          · exact wt313 M hN he44 he45
          · exact wt428 M hN he44 he45
          · exact wt429 M hN he44 he45
          · exact wt258 M hN he44 he45
          · obtain ⟨e46, he46, hl46, hv46, hk46⟩ := PEqualNP.Outside.L_lib_29892.extra _ 16 10 [2, 3] 3 (hR 10 (by decide)) (by decide) (hC 10 (by decide))
            have c46 : ∀ x : ℕ, x < 16 → x ≠ 10 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15] := by decide
            have m46 := c46 e46 hl46 ⟨hv46, hk46⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m46
            rcases m46 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt424 M hN he46 he45
            · exact wt416 M hN he46 he45
            · exact wt321 M hN he46 he45
            · exact wt417 M hN he46 he45
            · exact wt322 M hN he46 he45
            · exact wt415 M hN he46 he45
            · exact wt425 M hN he46 he45
            · exact wt418 M hN he46 he45
            · exact wt419 M hN he1 he46 he41
            · exact wt420 M hN he1 he46 he41
            · exact wt421 M hN he46 he45
            · exact wt422 M hN he46 he45
            · exact wt423 M hN he46 he45
          · exact wt141 M hN he44 he45
          · exact wt335 M hN he44 he45
        · exact wt138 M hN he44 he41
        · exact wt137 M hN he44 he41
        · exact wt136 M hN he44 he41
        · exact wt135 M hN he44 he41
      · exact wt365 M hN he1 he41
      · exact wt56 M hN he1 he41
      · exact wt35 M hN he41
      · exact wt34 M hN he41
    · exact wt37 M hN he34
    · exact wt36 M hN he34
  · exact wt25 M hN he1
  · exact wt26 M hN he1
  · exact wt27 M hN he1
  · exact wt28 M hN he1
