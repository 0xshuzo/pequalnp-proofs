import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate

namespace PEqualNP.Outside.L_lib_29418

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

def N0 : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [4, 14], [5, 15], [6, 16], [17, 18], [8, 19], [0, 20], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8, 18], [7, 8], [0, 8], [0, 1]]

theorem wt1 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 14, 15, 16, 18, 19, 20, 1, 0, 0, 3, 4, 5, 6, 7, 0, 8, 0, 2] [0, 9, 1, 12, 3, 14, 5, 16, 7, 19] [6, 18, 8, 20, 2, 13, 4, 15] (by decide +kernel)

theorem wt3 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 4, 15, 0, 18, 0, 20, 0, 2, 3, 0, 0, 0, 6, 0, 0, 8, 0, 1] [0, 10, 2, 13] [6, 18, 8, 20, 1, 11, 3, 4, 15] (by decide +kernel)

theorem wt4 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 0, 6, 18, 0, 20, 0, 2, 3, 0, 4, 5, 0, 0, 0, 8, 0, 1] [0, 10, 2, 13, 4] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt5 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 15, 6, 18, 0, 20, 0, 2, 3, 0, 4, 5, 0, 0, 0, 8, 0, 1] [0, 10, 2, 13, 4, 15] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt8 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 0, 6, 18, 0, 20, 0, 2, 3, 0, 2, 5, 0, 0, 0, 8, 0, 1] [0, 10, 2, 13] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt9 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 4, 15, 16, 18, 19, 20, 0, 2, 3, 0, 5, 0, 6, 7, 0, 8, 0, 1] [0, 10, 2, 13, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 4, 15] (by decide +kernel)

theorem wt12 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 13 []) (h2 : 3 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 0, 6, 18, 0, 20, 0, 2, 2, 0, 1, 5, 0, 0, 0, 8, 0, 3] [0, 10, 2, 13, 1, 11] [6, 18, 8, 20, 3, 14, 5] (by decide +kernel)

theorem wt13 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 0, 13, 14, 15, 16, 18, 19, 20, 0, 2, 0, 0, 3, 5, 6, 7, 0, 8, 0, 4] [0, 10, 2, 13, 3, 14, 5, 16, 7, 19] [6, 18, 8, 20, 4, 15] (by decide +kernel)

theorem wt14 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 5 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 0, 1, 16, 18, 0, 20, 0, 2, 2, 0, 4, 0, 0, 6, 0, 8, 0, 5] [0, 10, 2, 13, 4, 1, 11] [6, 18, 8, 20, 5, 16] (by decide +kernel)

theorem wt15 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 0, 13, 0, 5, 16, 18, 19, 20, 0, 2, 0, 0, 4, 0, 0, 7, 0, 8, 0, 6] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20] (by decide +kernel)

theorem wt17 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 0, 13, 0, 5, 16, 18, 19, 20, 0, 2, 0, 0, 4, 0, 0, 7, 0, 8, 0, 8] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20] (by decide +kernel)

theorem wt18 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 15, 16, 18, 19, 20, 2, 1, 3, 0, 4, 5, 6, 7, 0, 8, 0, 9] [0, 10, 1, 11, 3, 14, 5, 16, 7, 19] [6, 18, 8, 20, 9, 2, 13, 4, 15] (by decide +kernel)

theorem wt19 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 16, 18, 19, 20, 1, 2, 3, 0, 4, 5, 6, 7, 0, 8, 0, 10] [0, 9, 1, 11, 3, 14, 5, 16, 7, 19] [6, 18, 8, 20, 10, 2, 13, 4, 15] (by decide +kernel)

theorem wt20 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 14, 15, 16, 18, 19, 20, 1, 0, 2, 3, 4, 5, 6, 7, 0, 8, 0, 11] [0, 9, 1, 12, 3, 14, 5, 16, 7, 19] [6, 18, 8, 20, 11, 2, 13, 4, 15] (by decide +kernel)

theorem wt21 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 15, 16, 18, 19, 20, 0, 1, 3, 2, 4, 5, 6, 7, 0, 8, 0, 12] [0, 10, 1, 11, 3, 14, 5, 16, 7, 19] [6, 18, 8, 20, 12, 2, 13, 4, 15] (by decide +kernel)

theorem wt22 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 0, 3, 14, 15, 16, 18, 19, 20, 0, 2, 0, 0, 4, 5, 6, 7, 0, 8, 0, 13] [0, 10, 2, 3, 14, 5, 16, 7, 19] [6, 18, 8, 20, 13, 4, 15] (by decide +kernel)

theorem wt23 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 14 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 4, 1, 6, 18, 0, 20, 1, 0, 3, 0, 0, 5, 0, 0, 0, 8, 0, 14] [0, 9, 1, 11, 3, 4] [6, 18, 8, 20, 14, 5] (by decide +kernel)

theorem wt24 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 0, 13, 0, 5, 16, 18, 19, 20, 0, 2, 0, 0, 4, 0, 6, 7, 0, 8, 0, 15] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 15] (by decide +kernel)

theorem wt25 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 0, 15, 0, 18, 0, 20, 0, 2, 0, 0, 4, 0, 5, 6, 0, 8, 0, 16] [0, 10, 2, 13, 4, 15, 5] [6, 18, 8, 20, 16] (by decide +kernel)

theorem wt26 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 0, 13, 0, 5, 16, 18, 19, 20, 0, 2, 0, 0, 4, 0, 0, 7, 18, 8, 0, 17] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 17] (by decide +kernel)

theorem wt27 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 0, 13, 0, 5, 16, 18, 19, 20, 0, 2, 0, 0, 4, 0, 0, 7, 0, 8, 0, 18] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20] (by decide +kernel)

theorem wt30 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 3 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 1, 6, 18, 0, 20, 0, 2, 2, 0, 4, 5, 0, 0, 0, 8, 0, 3] [0, 10, 2, 13, 4, 1, 11] [6, 18, 8, 20, 3, 14, 5] (by decide +kernel)

theorem wt31 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 3 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 20, 5, 16, 18, 19, 20, 2, 0, 3, 0, 4, 0, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3] (by decide +kernel)

theorem wt32 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 5, 16, 18, 19, 20, 2, 0, 3, 0, 4, 20, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14] (by decide +kernel)

theorem wt33 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 0, 5, 16, 18, 19, 20, 2, 0, 0, 20, 4, 0, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12] (by decide +kernel)

theorem wt37 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 0, 14, 0, 16, 18, 19, 18, 1, 0, 3, 0, 0, 5, 0, 7, 0, 8, 0] [0, 9, 1, 11, 3, 14, 5, 16, 7, 19] [6, 18, 8] (by decide +kernel)

theorem wt38 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 0, 14, 0, 16, 17, 19, 17, 1, 0, 3, 0, 0, 5, 0, 7, 18, 8, 0] [0, 9, 1, 11, 3, 14, 5, 16, 7, 19] [6, 17, 18, 8] (by decide +kernel)

theorem wt40 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 0, 14, 0, 16, 18, 19, 15, 1, 0, 3, 0, 0, 5, 6, 7, 0, 8, 0] [0, 9, 1, 11, 3, 14, 5, 16, 7, 19] [6, 18, 8, 15] (by decide +kernel)

theorem wt42 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 0, 14, 15, 16, 18, 19, 13, 1, 0, 3, 0, 4, 5, 6, 7, 0, 8, 0] [0, 9, 1, 11, 3, 14, 5, 16, 7, 19] [6, 18, 8, 13, 4, 15] (by decide +kernel)

theorem wt43 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 16, 18, 19, 12, 1, 0, 3, 2, 4, 5, 6, 7, 0, 8, 0] [0, 9, 1, 11, 3, 14, 5, 16, 7, 19] [6, 18, 8, 12, 2, 13, 4, 15] (by decide +kernel)

theorem wt44 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 14, 15, 16, 18, 19, 11, 1, 0, 2, 3, 4, 5, 6, 7, 0, 8, 0] [0, 9, 1, 12, 3, 14, 5, 16, 7, 19] [6, 18, 8, 11, 2, 13, 4, 15] (by decide +kernel)

theorem wt45 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 14, 15, 16, 18, 19, 10, 1, 2, 0, 3, 4, 5, 6, 7, 0, 8, 0] [0, 9, 1, 12, 3, 14, 5, 16, 7, 19] [6, 18, 8, 10, 2, 13, 4, 15] (by decide +kernel)

theorem wt46 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 14, 15, 16, 18, 19, 9, 2, 1, 0, 3, 4, 5, 6, 7, 0, 8, 0] [0, 10, 1, 12, 3, 14, 5, 16, 7, 19] [6, 18, 8, 9, 2, 13, 4, 15] (by decide +kernel)

theorem wt48 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 0, 14, 0, 16, 18, 19, 6, 1, 0, 12, 3, 0, 5, 0, 7, 0, 8, 0] [0, 9, 1, 11, 12, 3, 14, 5, 16, 7, 19] [6, 18, 8] (by decide +kernel)

theorem wt50 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 0, 14, 15, 16, 18, 19, 4, 1, 0, 3, 0, 0, 5, 6, 7, 0, 8, 0] [0, 9, 1, 11, 3, 14, 5, 16, 7, 19] [6, 18, 8, 4, 15] (by decide +kernel)

theorem wt51 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 14, 15, 6, 17, 19, 3, 0, 2, 0, 0, 4, 5, 20, 0, 7, 0, 8, 0] [0, 10, 2, 13, 4, 15, 20] [6, 17, 7, 19, 8, 3, 14, 5] (by decide +kernel)

theorem wt52 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 6, 18, 0, 20, 2, 0, 3, 0, 4, 5, 19, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 15, 19] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt53 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 6, 17, 19, 20, 2, 0, 3, 0, 4, 5, 18, 0, 8, 7, 0, 1] [0, 9, 2, 13, 4, 15, 18, 7, 19] [6, 17, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt54 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 6, 18, 19, 20, 2, 0, 3, 0, 4, 5, 17, 0, 7, 8, 0, 1] [0, 9, 2, 13, 4, 15, 17, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt55 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 6, 18, 19, 20, 2, 0, 3, 0, 4, 5, 16, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 15, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt56 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 19, 15, 0, 18, 0, 20, 0, 2, 3, 0, 4, 4, 14, 0, 0, 8, 8, 1] [0, 10, 2, 13, 4, 15, 14] [6, 18, 8, 20, 1, 11, 3, 19] (by decide +kernel)

theorem wt57 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 6, 18, 0, 20, 2, 0, 3, 0, 4, 5, 13, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 15] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt58 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 6, 18, 0, 20, 2, 0, 3, 2, 4, 5, 12, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 15, 12] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt59 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 14, 15, 6, 18, 0, 20, 2, 0, 2, 3, 4, 5, 11, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 15, 11] [6, 18, 8, 20, 1, 12, 3, 14, 5] (by decide +kernel)

theorem wt60 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 6, 18, 0, 20, 2, 2, 3, 0, 4, 5, 10, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 15, 10] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt61 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 6, 18, 0, 20, 2, 0, 3, 0, 4, 5, 9, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 15] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt63 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 6, 18, 19, 20, 2, 0, 3, 0, 4, 5, 7, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 15, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt64 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 6, 18, 0, 20, 2, 0, 3, 0, 4, 5, 4, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 15] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt66 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 15, 6, 18, 0, 20, 0, 2, 3, 0, 4, 5, 2, 0, 0, 8, 0, 1] [0, 10, 2, 13, 4, 15] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt67 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 15 []) (h2 : 19 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 0, 15, 0, 18, 0, 20, 2, 0, 0, 2, 4, 0, 1, 0, 0, 8, 8, 19] [0, 9, 2, 13, 4, 15, 1, 12] [6, 18, 8, 20, 19] (by decide +kernel)

theorem wt68 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 15 []) (h2 : 16 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 3, 4, 15, 0, 17, 0, 20, 0, 2, 3, 0, 0, 0, 1, 6, 18, 8, 0, 16] [0, 10, 2, 3, 4, 15, 1, 11] [6, 17, 18, 8, 20, 16] (by decide +kernel)

theorem wt69 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 14, 15, 0, 18, 0, 3, 0, 2, 0, 0, 20, 4, 6, 0, 0, 8, 0, 0] [0, 10, 2, 13, 20] [6, 18, 8, 3, 14, 4, 15] (by decide +kernel)

theorem wt70 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 4, 15, 0, 18, 0, 20, 0, 2, 0, 3, 19, 0, 6, 0, 0, 8, 0, 1] [0, 10, 2, 13, 19] [6, 18, 8, 20, 1, 12, 3, 4, 15] (by decide +kernel)

theorem wt71 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 4, 15, 0, 17, 19, 20, 0, 2, 0, 3, 18, 0, 6, 0, 8, 7, 0, 1] [0, 10, 2, 13, 18, 7, 19] [6, 17, 8, 20, 1, 12, 3, 4, 15] (by decide +kernel)

theorem wt72 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 4, 15, 0, 18, 19, 20, 0, 2, 0, 3, 17, 0, 6, 0, 7, 8, 0, 1] [0, 10, 2, 13, 17, 7, 19] [6, 18, 8, 20, 1, 12, 3, 4, 15] (by decide +kernel)

theorem wt73 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 4, 15, 0, 18, 19, 20, 0, 2, 0, 3, 16, 0, 6, 7, 0, 8, 0, 1] [0, 10, 2, 13, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3, 4, 15] (by decide +kernel)

theorem wt80 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 15, 16, 18, 19, 2, 1, 0, 3, 0, 4, 5, 6, 7, 0, 8, 0] [0, 9, 1, 11, 3, 14, 5, 16, 7, 19] [6, 18, 8, 2, 13, 4, 15] (by decide +kernel)

theorem wt82 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 2, 6, 18, 0, 20, 0, 2, 3, 0, 4, 5, 0, 0, 0, 8, 0, 1] [0, 10, 2, 13, 4] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt84 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 15 []) (h2 : 3 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 15, 6, 18, 0, 20, 0, 2, 2, 0, 4, 5, 1, 0, 0, 8, 0, 3] [0, 10, 2, 13, 4, 15, 1, 11] [6, 18, 8, 20, 3, 14, 5] (by decide +kernel)

theorem wt86 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 0, 14, 0, 16, 18, 0, 20, 0, 1, 0, 0, 0, 5, 0, 6, 0, 8, 0, 3] [0, 10, 1, 12] [6, 18, 8, 20, 3, 14, 5, 16] (by decide +kernel)

theorem wt87 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 0, 5, 16, 18, 19, 20, 0, 2, 0, 1, 4, 0, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12] (by decide +kernel)

theorem wt88 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 14, 15, 16, 18, 19, 20, 0, 2, 0, 4, 3, 5, 6, 7, 0, 8, 0, 1] [0, 10, 2, 13, 3, 14, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 4, 15] (by decide +kernel)

theorem wt90 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 3 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 1, 5, 16, 18, 19, 20, 0, 2, 0, 3, 4, 0, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3] (by decide +kernel)

theorem wt91 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 12 []) (h2 : 0 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 14, 0, 6, 18, 0, 20, 0, 2, 0, 5, 0, 0, 0, 0, 0, 8, 0, 1] [0, 10, 2, 3, 14] [6, 18, 8, 20, 1, 12, 5] (by decide +kernel)

theorem wt92 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 3, 14, 0, 16, 18, 19, 20, 0, 2, 0, 6, 0, 5, 0, 7, 0, 8, 0, 1] [0, 10, 2, 3, 14, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12] (by decide +kernel)

theorem wt94 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 0 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 0, 5, 16, 18, 8, 20, 0, 2, 0, 7, 4, 0, 0, 0, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16] [6, 18, 8, 20, 1, 12, 7] (by decide +kernel)

theorem wt95 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 0, 5, 16, 18, 19, 20, 0, 2, 0, 8, 4, 0, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12] (by decide +kernel)

theorem wt96 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 0, 5, 16, 18, 19, 20, 1, 2, 0, 9, 4, 0, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 9] (by decide +kernel)

theorem wt97 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 0, 5, 16, 18, 19, 20, 2, 1, 0, 10, 4, 0, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 10] (by decide +kernel)

theorem wt98 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 0, 5, 16, 18, 19, 20, 0, 2, 12, 11, 4, 0, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 11] (by decide +kernel)

theorem wt99 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 3, 14, 15, 16, 18, 19, 20, 0, 2, 0, 13, 4, 5, 6, 7, 0, 8, 0, 1] [0, 10, 2, 3, 14, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 13, 4, 15] (by decide +kernel)

theorem wt100 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 4, 15, 16, 18, 0, 20, 0, 2, 0, 14, 4, 5, 3, 6, 0, 8, 0, 1] [0, 10, 2, 13, 4, 15, 3] [6, 18, 8, 20, 1, 12, 14, 5, 16] (by decide +kernel)

theorem wt101 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 0, 5, 16, 18, 19, 20, 0, 2, 0, 15, 4, 0, 6, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 15] (by decide +kernel)

theorem wt102 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 0, 15, 0, 18, 0, 20, 0, 2, 0, 16, 4, 0, 5, 6, 0, 8, 0, 1] [0, 10, 2, 13, 4, 15, 5] [6, 18, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt104 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 3 []) (h2 : 16 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 2, 0, 0, 18, 0, 20, 0, 2, 0, 16, 0, 0, 0, 6, 0, 8, 0, 1] [0, 10, 2, 3] [6, 18, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt105 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 16 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 4, 3, 0, 18, 0, 20, 0, 2, 0, 16, 4, 0, 0, 6, 0, 8, 0, 1] [0, 10, 2, 13, 4, 3] [6, 18, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt106 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 12 []) (h2 : 0 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 14, 0, 0, 18, 0, 20, 0, 2, 0, 16, 0, 0, 0, 6, 0, 8, 0, 1] [0, 10, 2, 3, 14] [6, 18, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt107 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 0, 5, 16, 18, 19, 20, 0, 2, 0, 17, 4, 0, 0, 7, 8, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 17] (by decide +kernel)

theorem wt108 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 0, 5, 16, 18, 19, 20, 0, 2, 0, 18, 4, 0, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12] (by decide +kernel)

theorem wt113 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 3 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 18, 5, 16, 18, 19, 20, 2, 0, 3, 0, 4, 0, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3] (by decide +kernel)

theorem wt114 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 3 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 17, 5, 16, 17, 19, 20, 2, 0, 3, 0, 4, 0, 0, 7, 18, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 17, 18, 8, 20, 1, 11, 3] (by decide +kernel)

theorem wt116 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 3 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 15, 5, 16, 18, 19, 20, 2, 0, 3, 0, 4, 0, 6, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 15] (by decide +kernel)

theorem wt118 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 3 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 12, 5, 16, 18, 19, 20, 2, 0, 0, 3, 4, 0, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3] (by decide +kernel)

theorem wt119 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 3 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 11, 5, 16, 18, 19, 20, 2, 0, 3, 0, 4, 0, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3] (by decide +kernel)

theorem wt120 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 3 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 10, 5, 16, 18, 19, 20, 2, 1, 3, 0, 4, 0, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 10] (by decide +kernel)

theorem wt121 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 3 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 9, 5, 16, 18, 19, 20, 1, 2, 3, 0, 4, 0, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 9] (by decide +kernel)

theorem wt122 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 3 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 8, 5, 16, 18, 19, 20, 2, 0, 3, 0, 4, 0, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3] (by decide +kernel)

theorem wt124 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 3 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 6, 5, 16, 18, 19, 20, 2, 0, 0, 3, 4, 0, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3] (by decide +kernel)

theorem wt125 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 4 []) (h2 : 14 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 20, 6, 18, 0, 14, 2, 0, 0, 0, 4, 5, 0, 0, 0, 8, 0, 0] [0, 9, 2, 13, 4, 20] [6, 18, 8, 14, 5] (by decide +kernel)

theorem wt126 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 19, 6, 18, 0, 20, 2, 0, 3, 0, 4, 5, 0, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 19] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt127 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 18, 6, 17, 19, 20, 2, 0, 3, 0, 4, 5, 0, 0, 8, 7, 0, 1] [0, 9, 2, 13, 4, 18, 7, 19] [6, 17, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt128 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 17, 6, 18, 19, 20, 2, 0, 3, 0, 4, 5, 0, 0, 7, 8, 0, 1] [0, 9, 2, 13, 4, 17, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt129 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 16, 6, 18, 19, 20, 2, 0, 3, 0, 4, 5, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt130 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 5, 14, 6, 18, 0, 20, 0, 2, 3, 0, 4, 4, 0, 0, 0, 8, 0, 1] [0, 10, 2, 13, 4, 14] [6, 18, 8, 20, 1, 11, 3, 5] (by decide +kernel)

theorem wt134 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 3 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 2, 0, 0, 18, 0, 20, 2, 0, 0, 19, 3, 0, 0, 0, 0, 8, 8, 1] [0, 9, 2, 13, 3] [6, 18, 8, 20, 1, 12, 19] (by decide +kernel)

theorem wt135 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 13, 6, 18, 0, 20, 2, 0, 3, 0, 4, 5, 0, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt136 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 12, 6, 18, 0, 20, 2, 0, 3, 2, 4, 5, 0, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 12] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt137 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 14, 11, 6, 18, 0, 20, 2, 0, 2, 3, 4, 5, 0, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 11] [6, 18, 8, 20, 1, 12, 3, 14, 5] (by decide +kernel)

theorem wt138 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 10, 6, 18, 0, 20, 10, 2, 3, 0, 4, 5, 0, 0, 0, 8, 0, 1] [0, 9, 10, 2, 13, 4] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt139 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 9, 6, 18, 0, 20, 2, 0, 3, 0, 4, 5, 0, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt141 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 7, 6, 18, 19, 20, 2, 0, 3, 0, 4, 5, 0, 0, 0, 8, 0, 1] [0, 9, 2, 13, 4, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt144 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 15, 6, 18, 0, 14, 2, 0, 0, 0, 4, 5, 20, 0, 0, 8, 0, 0] [0, 9, 2, 13, 4, 15, 20] [6, 18, 8, 14, 5] (by decide +kernel)

theorem wt152 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 4 []) (h2 : 5 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 20, 6, 18, 0, 5, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8, 0, 0] [0, 9, 2, 13, 4, 20] [6, 18, 8, 5] (by decide +kernel)

theorem wt158 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 4 []) (h2 : 1 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 20, 6, 18, 19, 1, 0, 2, 3, 0, 4, 5, 0, 0, 0, 7, 8, 0] [0, 10, 2, 13, 4, 20] [6, 18, 7, 19, 8, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt159 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 19, 14, 0, 18, 0, 20, 0, 2, 3, 0, 4, 4, 0, 0, 0, 8, 8, 1] [0, 10, 2, 13, 4, 14] [6, 18, 8, 20, 1, 11, 3, 19] (by decide +kernel)

theorem wt160 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 16, 14, 0, 18, 0, 20, 0, 2, 3, 0, 4, 4, 0, 6, 0, 8, 0, 1] [0, 10, 2, 13, 4, 14] [6, 18, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt161 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 4 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 7, 14, 0, 18, 19, 20, 2, 0, 3, 0, 4, 4, 0, 0, 0, 7, 8, 1] [0, 9, 2, 13, 4, 14] [6, 18, 7, 19, 8, 20, 1, 11, 3] (by decide +kernel)

theorem wt162 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 5, 16, 18, 19, 20, 0, 2, 3, 0, 4, 1, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14] (by decide +kernel)

theorem wt163 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 4, 5, 16, 18, 0, 20, 0, 2, 0, 19, 0, 0, 0, 7, 0, 8, 8, 1] [0, 10, 2, 3, 4, 5, 16, 7] [6, 18, 8, 20, 1, 12, 19] (by decide +kernel)

theorem wt166 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 7 []) (h2 : 8 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 15, 6, 18, 20, 0, 2, 0, 0, 3, 4, 5, 8, 0, 0, 7, 0, 1] [0, 9, 2, 13, 4, 15, 8] [6, 18, 7, 20, 1, 12, 3, 14, 5] (by decide +kernel)

theorem wt174 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 15 []) (h2 : 5 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 4, 15, 6, 18, 8, 20, 2, 0, 0, 0, 4, 0, 3, 0, 0, 7, 0, 5] [0, 9, 2, 13, 4, 15, 3] [6, 18, 7, 8, 20, 5] (by decide +kernel)

theorem wt175 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 14, 5, 16, 18, 19, 20, 2, 0, 0, 3, 4, 18, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3, 14] (by decide +kernel)

theorem wt180 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 14, 0, 6, 18, 19, 20, 2, 0, 0, 3, 7, 5, 0, 0, 0, 8, 0, 1] [0, 9, 2, 13, 7, 19] [6, 18, 8, 20, 1, 12, 3, 14, 5] (by decide +kernel)

theorem wt183 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 15 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 4, 1, 16, 18, 19, 20, 2, 0, 0, 3, 15, 0, 5, 7, 0, 8, 0, 1] [0, 9, 2, 13, 15, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3, 4] (by decide +kernel)

theorem wt186 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 3, 4, 15, 6, 18, 0, 5, 2, 0, 0, 0, 0, 0, 20, 0, 0, 8, 0, 0] [0, 9, 2, 3, 4, 15, 20] [6, 18, 8, 5] (by decide +kernel)

theorem wt193 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 15, 6, 18, 0, 1, 10, 2, 0, 3, 4, 5, 20, 0, 0, 8, 0, 0] [0, 9, 10, 2, 13, 4, 15, 20] [6, 18, 8, 1, 12, 3, 14, 5] (by decide +kernel)

theorem wt194 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 5, 16, 18, 19, 20, 2, 0, 3, 0, 4, 17, 0, 7, 18, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14, 17] (by decide +kernel)

theorem wt195 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 5, 18, 17, 19, 20, 2, 0, 3, 0, 4, 16, 0, 6, 8, 7, 0, 1] [0, 9, 2, 13, 4, 5, 18, 7, 19] [6, 17, 8, 20, 1, 11, 3, 14, 16] (by decide +kernel)

theorem wt196 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 5, 17, 18, 19, 20, 2, 0, 3, 0, 4, 16, 0, 6, 7, 8, 0, 1] [0, 9, 2, 13, 4, 5, 17, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14, 16] (by decide +kernel)

theorem wt200 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 5, 15, 18, 0, 20, 0, 2, 3, 0, 4, 16, 5, 6, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 15] [6, 18, 8, 20, 1, 11, 3, 14, 16] (by decide +kernel)

theorem wt202 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 4 []) (h2 : 16 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 20, 0, 18, 0, 16, 2, 0, 0, 0, 4, 0, 0, 6, 0, 8, 0, 0] [0, 9, 2, 13, 4, 20] [6, 18, 8, 16] (by decide +kernel)

theorem wt219 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 16 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 15, 16, 18, 19, 0, 0, 1, 12, 3, 4, 5, 6, 1, 0, 7, 2] [0, 10, 1, 11, 12, 3, 14, 5, 16] [6, 18, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt224 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 4, 15, 16, 18, 19, 20, 0, 2, 3, 0, 14, 5, 6, 7, 0, 8, 0, 1] [0, 10, 2, 13, 14, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 4, 15] (by decide +kernel)

theorem wt226 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 13 []) (h2 : 1 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 15, 0, 18, 19, 20, 2, 0, 0, 3, 8, 4, 6, 0, 0, 7, 1, 0] [0, 9, 2, 13, 8, 20] [6, 18, 7, 19, 1, 12, 3, 14, 4, 15] (by decide +kernel)

theorem wt227 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 0, 14, 15, 0, 18, 19, 20, 0, 1, 0, 16, 0, 4, 6, 7, 0, 8, 0, 3] [0, 10, 1, 12, 16, 7, 19] [6, 18, 8, 20, 3, 14, 4, 15] (by decide +kernel)

theorem wt228 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 4, 15, 0, 18, 0, 20, 10, 2, 0, 3, 9, 0, 6, 0, 0, 8, 0, 1] [0, 10, 2, 13, 9] [6, 18, 8, 20, 1, 12, 3, 4, 15] (by decide +kernel)

theorem wt230 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 4, 15, 0, 18, 0, 20, 0, 2, 3, 0, 10, 0, 6, 0, 0, 8, 0, 1] [0, 10, 2, 13] [6, 18, 8, 20, 1, 11, 3, 4, 15] (by decide +kernel)

theorem wt231 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 4, 15, 16, 18, 19, 20, 1, 0, 12, 5, 0, 0, 6, 7, 0, 8, 0, 3] [0, 9, 1, 11, 12, 5, 16, 7, 19] [6, 18, 8, 20, 3, 4, 15] (by decide +kernel)

theorem wt232 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 14, 5, 16, 18, 19, 20, 0, 2, 0, 3, 4, 3, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3, 14] (by decide +kernel)

theorem wt233 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 14, 5, 16, 18, 19, 20, 0, 2, 0, 3, 4, 6, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3, 14] (by decide +kernel)

theorem wt234 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 4, 15, 0, 18, 0, 20, 2, 0, 0, 19, 4, 0, 3, 0, 0, 8, 8, 1] [0, 9, 2, 13, 4, 15, 3] [6, 18, 8, 20, 1, 12, 19] (by decide +kernel)

theorem wt235 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 12, 13, 4, 15, 0, 18, 0, 20, 0, 2, 2, 3, 11, 0, 6, 0, 0, 8, 0, 1] [0, 10, 2, 13, 11] [6, 18, 8, 20, 1, 12, 3, 4, 15] (by decide +kernel)

theorem wt238 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 7 []) (h2 : 8 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 14, 15, 6, 18, 3, 0, 2, 0, 0, 0, 4, 5, 8, 0, 0, 7] [0, 9, 2, 13, 4, 15, 8] [6, 18, 7, 3, 14, 5] (by decide +kernel)

theorem wt240 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 5, 16, 18, 19, 20, 0, 2, 3, 0, 4, 8, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14] (by decide +kernel)

theorem wt241 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 4, 15, 0, 18, 8, 16, 10, 1, 3, 0, 0, 0, 20, 7, 0, 7, 0, 0] [0, 9, 10, 1, 11, 3, 4, 15, 20] [6, 18, 7, 8, 16] (by decide +kernel)

theorem wt242 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 3, 5, 15, 16, 18, 19, 20, 2, 0, 0, 14, 0, 4, 6, 7, 0, 8, 0, 1] [0, 9, 2, 3, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 14, 4, 15] (by decide +kernel)

theorem wt251 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 0, 16, 18, 8, 20, 0, 2, 3, 2, 12, 5, 0, 7, 0, 7, 0, 1] [0, 10, 2, 13, 12] [6, 18, 7, 8, 20, 1, 11, 3, 14, 5, 16] (by decide +kernel)

theorem wt256 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 3, 7, 15, 0, 17, 19, 20, 2, 0, 0, 14, 0, 4, 6, 0, 8, 0, 0, 1] [0, 9, 2, 3, 7, 19] [6, 17, 8, 20, 1, 12, 14, 4, 15] (by decide +kernel)

theorem wt257 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 5, 2, 17, 0, 20, 2, 0, 0, 3, 4, 16, 0, 6, 8, 0, 0, 1] [0, 9, 2, 13, 4, 5] [6, 17, 8, 20, 1, 12, 3, 14, 16] (by decide +kernel)

theorem wt258 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 14, 5, 16, 17, 19, 20, 2, 0, 0, 3, 4, 15, 6, 7, 8, 0, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 17, 8, 20, 1, 12, 3, 14, 15] (by decide +kernel)

theorem wt263 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 12, 13, 14, 5, 16, 17, 19, 20, 2, 0, 0, 3, 4, 12, 0, 7, 8, 0, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 17, 8, 20, 1, 12, 3, 14] (by decide +kernel)

theorem wt266 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 7 []) (h2 : 8 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 15, 6, 18, 1, 0, 2, 0, 3, 0, 4, 5, 8, 0, 0, 7] [0, 9, 2, 13, 4, 15, 8] [6, 18, 7, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt275 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 5, 16, 18, 19, 20, 0, 2, 3, 0, 4, 11, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14] (by decide +kernel)

theorem wt276 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [9, 11, 13, 14, 5, 16, 18, 19, 20, 2, 1, 3, 0, 4, 10, 0, 7, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14, 10] (by decide +kernel)

theorem wt277 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (enil M)) [10, 11, 13, 14, 5, 16, 18, 19, 20, 1, 2, 3, 0, 4, 9, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 4, 5, 16, 7, 19] [6, 18, 8, 20, 1, 11, 3, 14, 9] (by decide +kernel)

theorem wt288 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 0, 5, 6, 17, 4, 0, 1, 0, 12, 19, 0, 0, 0, 0, 7, 0, 8] [0, 9, 1, 11, 12, 19, 8] [6, 17, 7, 4, 5] (by decide +kernel)

theorem wt289 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 0, 0, 6, 17, 5, 0, 1, 0, 12, 19, 0, 0, 0, 0, 7, 0, 0] [0, 9, 1, 11, 12, 19] [6, 17, 7, 5] (by decide +kernel)

theorem wt291 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 19 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 0, 1, 0, 17, 0, 20, 2, 0, 2, 0, 4, 0, 0, 0, 8, 0, 8, 19] [0, 9, 2, 13, 4, 1, 11] [6, 17, 8, 20, 19] (by decide +kernel)

theorem wt296 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 0, 0, 0, 17, 6, 0, 0, 1, 12, 19, 0, 0, 0, 0, 7, 0, 0] [0, 10, 1, 11, 12, 19] [6, 17, 7] (by decide +kernel)

theorem wt301 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 0, 15, 0, 17, 14, 0, 0, 1, 12, 19, 0, 4, 6, 0, 7, 0, 0] [0, 10, 1, 11, 12, 19] [6, 17, 7, 14, 4, 15] (by decide +kernel)

theorem wt303 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 0, 0, 6, 17, 15, 0, 0, 1, 12, 19, 0, 0, 5, 0, 7, 0, 0] [0, 10, 1, 11, 12, 19] [6, 17, 7, 15, 5] (by decide +kernel)

theorem wt305 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 0, 0, 0, 0, 17, 16, 0, 0, 1, 0, 19, 0, 0, 0, 7, 7, 0, 0] [0, 10, 1, 12, 19] [6, 17, 7, 16] (by decide +kernel)

theorem wt306 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 0, 0, 0, 0, 18, 17, 0, 0, 1, 0, 19, 0, 0, 0, 0, 7, 7, 0] [0, 10, 1, 12, 19] [6, 18, 7, 17] (by decide +kernel)

theorem wt307 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 0, 0, 0, 0, 17, 18, 0, 0, 1, 0, 19, 0, 0, 0, 0, 7, 7, 0] [0, 10, 1, 12, 19] [6, 17, 7, 18] (by decide +kernel)

theorem wt310 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 12 []) (h2 : 14 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 0, 15, 0, 18, 0, 20, 2, 0, 12, 19, 4, 4, 14, 0, 0, 8, 8, 1] [0, 9, 2, 13, 4, 15, 14] [6, 18, 8, 20, 1, 11, 12, 19] (by decide +kernel)

theorem wt313 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 14, 0, 16, 18, 2, 20, 0, 2, 0, 19, 0, 5, 0, 7, 0, 8, 8, 1] [0, 10, 2, 3, 14, 5, 16, 7] [6, 18, 8, 20, 1, 12, 19] (by decide +kernel)

theorem wt314 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 20 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 15, 6, 17, 19, 0, 0, 2, 3, 0, 4, 5, 8, 0, 7, 0, 20, 1] [0, 10, 2, 13, 4, 15, 8] [6, 17, 7, 19, 20, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt315 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 7 []) (h2 : 8 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 15, 16, 18, 9, 0, 1, 2, 3, 0, 4, 5, 8, 7, 0, 7] [0, 10, 2, 13, 4, 15, 8] [6, 18, 7, 9, 1, 11, 3, 14, 5, 16] (by decide +kernel)

theorem wt316 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 0, 15, 16, 17, 11, 20, 0, 2, 2, 19, 4, 0, 5, 7, 8, 0, 8, 1] [0, 10, 2, 13, 4, 15, 5, 16, 7, 11] [6, 17, 8, 20, 1, 12, 19] (by decide +kernel)

theorem wt318 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 1 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 15, 6, 18, 19, 20, 0, 2, 3, 0, 4, 5, 8, 0, 0, 7, 1, 0] [0, 10, 2, 13, 4, 15, 8, 20] [6, 18, 7, 19, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt319 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 4, 15, 0, 17, 0, 20, 1, 0, 0, 19, 0, 0, 6, 0, 8, 0, 0, 3] [0, 9, 1, 12, 19] [6, 17, 8, 20, 3, 4, 15] (by decide +kernel)

theorem wt320 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 4, 3, 6, 18, 0, 20, 0, 2, 0, 14, 4, 5, 0, 0, 0, 8, 0, 1] [0, 10, 2, 13, 4, 3] [6, 18, 8, 20, 1, 12, 14, 5] (by decide +kernel)

theorem wt321 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 0, 0, 6, 18, 0, 20, 0, 2, 0, 14, 0, 5, 0, 0, 0, 8, 0, 1] [0, 10, 2, 3] [6, 18, 8, 20, 1, 12, 14, 5] (by decide +kernel)

theorem wt322 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 2, 0, 6, 18, 0, 20, 0, 2, 0, 14, 0, 5, 0, 0, 0, 8, 0, 1] [0, 10, 2, 3] [6, 18, 8, 20, 1, 12, 14, 5] (by decide +kernel)

theorem wt325 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 13, 15, 0, 18, 0, 20, 0, 2, 0, 14, 3, 4, 6, 0, 0, 8, 0, 1] [0, 10, 2, 13, 3] [6, 18, 8, 20, 1, 12, 14, 4, 15] (by decide +kernel)

theorem wt326 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 16, 15, 0, 18, 0, 20, 0, 2, 0, 3, 4, 4, 14, 6, 0, 8, 0, 1] [0, 10, 2, 13, 4, 15, 14] [6, 18, 8, 20, 1, 12, 3, 16] (by decide +kernel)

theorem wt330 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 4 []) (h2 : 15 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 8, 16, 18, 19, 20, 2, 0, 0, 3, 15, 4, 5, 7, 0, 8, 0, 1] [0, 9, 2, 13, 15, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3, 14, 4] (by decide +kernel)

theorem wt333 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 16, 0, 6, 18, 19, 20, 1, 0, 3, 0, 0, 5, 0, 7, 0, 8, 0, 14] [0, 9, 1, 11, 3, 16, 7, 19] [6, 18, 8, 20, 14, 5] (by decide +kernel)

theorem wt334 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 15 []) (h2 : 7 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 0, 15, 0, 18, 8, 20, 2, 0, 2, 0, 4, 0, 1, 0, 0, 7, 0, 7] [0, 9, 2, 13, 4, 15, 1, 11] [6, 18, 7, 8, 20] (by decide +kernel)

theorem wt335 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 7 []) (h2 : 8 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 14, 15, 6, 17, 12, 0, 2, 0, 0, 3, 4, 5, 8, 0, 7] [0, 9, 2, 13, 4, 15, 8] [6, 17, 7, 12, 3, 14, 5] (by decide +kernel)

theorem wt344 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 3 []) (h2 : 7 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 3, 19, 0, 0, 18, 8, 20, 2, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 1] [0, 9, 2, 3, 19] [6, 18, 7, 8, 20, 1, 12] (by decide +kernel)

theorem wt345 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 3, 19, 15, 0, 18, 8, 20, 2, 0, 0, 14, 0, 4, 6, 0, 0, 7, 0, 1] [0, 9, 2, 3, 19] [6, 18, 7, 8, 20, 1, 12, 14, 4, 15] (by decide +kernel)

theorem wt352 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 0, 15, 0, 18, 0, 19, 0, 2, 0, 0, 4, 0, 20, 0, 0, 8, 8, 0] [0, 10, 2, 13, 4, 15, 20] [6, 18, 8, 19] (by decide +kernel)

theorem wt353 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 7 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 0, 5, 16, 18, 13, 0, 10, 1, 12, 19, 4, 0, 0, 7, 0, 7, 8] [0, 9, 10, 1, 11, 12, 19, 8] [6, 18, 7, 13, 4, 5, 16] (by decide +kernel)

theorem wt355 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 14 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 3, 4, 15, 0, 18, 8, 20, 2, 0, 0, 7, 0, 4, 14, 0, 0, 7, 0, 1] [0, 9, 2, 3, 4, 15, 14] [6, 18, 7, 8, 20, 1, 12] (by decide +kernel)

theorem wt358 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 15 []) (h2 : 14 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 0, 15, 6, 17, 0, 20, 0, 2, 2, 0, 4, 5, 1, 0, 18, 8, 0, 14] [0, 10, 2, 13, 4, 15, 1, 11] [6, 17, 18, 8, 20, 14, 5] (by decide +kernel)

theorem wt359 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 16 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 15, 16, 18, 19, 0, 10, 1, 3, 0, 4, 5, 6, 20, 0, 7, 2, 0] [0, 9, 10, 1, 11, 3, 14, 5, 16, 20] [6, 18, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt365 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 7 []) (h2 : 8 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 15, 16, 18, 10, 0, 2, 1, 0, 3, 4, 5, 8, 7, 0, 7] [0, 9, 2, 13, 4, 15, 8] [6, 18, 7, 10, 1, 12, 3, 14, 5, 16] (by decide +kernel)

theorem wt366 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 16 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 15, 16, 18, 19, 0, 1, 0, 0, 3, 4, 5, 6, 8, 0, 7, 2] [0, 9, 1, 12, 3, 14, 5, 16, 8] [6, 18, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt370 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 12 []) (h2 : 7 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 0, 0, 0, 18, 8, 20, 1, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] [0, 9, 1, 12] [6, 18, 7, 8, 20] (by decide +kernel)

theorem wt372 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 2 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 14, 0, 16, 18, 8, 20, 0, 2, 0, 7, 0, 5, 0, 2, 0, 7, 0, 1] [0, 10, 2, 3, 14, 5, 16] [6, 18, 7, 8, 20, 1, 12] (by decide +kernel)

theorem wt373 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 12 []) (h2 : 2 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 14, 0, 16, 18, 19, 20, 0, 2, 0, 5, 0, 2, 0, 7, 0, 7, 8, 1] [0, 10, 2, 3, 14] [6, 18, 7, 19, 8, 20, 1, 12, 5, 16] (by decide +kernel)

theorem wt374 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 14, 0, 7, 18, 19, 20, 0, 2, 0, 16, 0, 5, 0, 6, 0, 8, 0, 1] [0, 10, 2, 3, 14, 5, 7, 19] [6, 18, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt375 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 12 []) (h2 : 2 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 14, 0, 0, 18, 8, 20, 0, 2, 0, 16, 0, 2, 0, 7, 0, 7, 0, 1] [0, 10, 2, 3, 14] [6, 18, 7, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt378 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 3, 14, 0, 16, 18, 19, 20, 2, 0, 0, 7, 0, 5, 0, 3, 0, 7, 8, 1] [0, 9, 2, 3, 14, 5, 16] [6, 18, 7, 19, 8, 20, 1, 12] (by decide +kernel)

theorem wt379 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 4 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 0, 5, 16, 18, 19, 20, 2, 0, 0, 7, 4, 0, 0, 4, 0, 7, 8, 1] [0, 9, 2, 13, 4, 5, 16] [6, 18, 7, 19, 8, 20, 1, 12] (by decide +kernel)

theorem wt380 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 5 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 0, 5, 16, 18, 19, 20, 2, 0, 0, 7, 4, 0, 0, 5, 0, 7, 8, 1] [0, 9, 2, 13, 4, 5, 16] [6, 18, 7, 19, 8, 20, 1, 12] (by decide +kernel)

theorem wt381 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 9 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 0, 5, 16, 18, 19, 20, 2, 0, 0, 7, 4, 0, 0, 9, 0, 7, 8, 1] [0, 9, 2, 13, 4, 5, 16] [6, 18, 7, 19, 8, 20, 1, 12] (by decide +kernel)

theorem wt382 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 10 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 0, 5, 16, 18, 19, 20, 10, 2, 0, 7, 4, 0, 0, 10, 0, 7, 8, 1] [0, 9, 10, 2, 13, 4, 5, 16] [6, 18, 7, 19, 8, 20, 1, 12] (by decide +kernel)

theorem wt383 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 11 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 0, 5, 16, 18, 19, 20, 2, 0, 2, 7, 4, 0, 0, 11, 0, 7, 8, 1] [0, 9, 2, 13, 4, 5, 16, 11] [6, 18, 7, 19, 8, 20, 1, 12] (by decide +kernel)

theorem wt394 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 14 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 3, 14, 0, 16, 17, 19, 20, 2, 0, 0, 7, 0, 5, 0, 14, 7, 0, 8, 1] [0, 9, 2, 3, 14, 5, 16] [6, 17, 7, 19, 8, 20, 1, 12] (by decide +kernel)

theorem wt395 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 16 []) (h2 : 7 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 15, 16, 18, 19, 20, 10, 2, 0, 0, 4, 0, 5, 15, 0, 7, 8, 7] [0, 9, 10, 2, 13, 4, 15, 5, 16] [6, 18, 7, 19, 8, 20] (by decide +kernel)

theorem wt396 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 16 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 15, 16, 18, 19, 0, 1, 0, 0, 3, 4, 5, 6, 17, 8, 7, 2] [0, 9, 1, 12, 3, 14, 5, 16, 17, 8] [6, 18, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt397 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 16 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 15, 16, 17, 19, 0, 1, 0, 3, 0, 4, 5, 6, 18, 7, 8, 2] [0, 9, 1, 11, 3, 14, 5, 16, 18, 8] [6, 17, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt400 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 3 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 14, 15, 6, 17, 19, 0, 2, 0, 0, 0, 4, 5, 8, 0, 18, 7, 3] [0, 9, 2, 13, 4, 15, 8] [6, 17, 18, 7, 19, 3, 14, 5] (by decide +kernel)

theorem wt401 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 4, 15, 0, 18, 19, 20, 2, 0, 0, 7, 4, 0, 3, 0, 0, 7, 8, 1] [0, 9, 2, 13, 4, 15, 3] [6, 18, 7, 19, 8, 20, 1, 12] (by decide +kernel)

theorem wt403 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 15 []) (h2 : 16 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 3, 14, 15, 0, 18, 0, 20, 0, 2, 0, 0, 0, 4, 3, 6, 0, 8, 0, 16] [0, 10, 2, 3, 14, 4, 15] [6, 18, 8, 20, 16] (by decide +kernel)

theorem wt405 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 0, 4, 15, 0, 18, 8, 7, 0, 1, 0, 3, 0, 0, 20, 0, 0, 7, 0, 0] [0, 10, 1, 12, 3, 4, 15, 20] [6, 18, 7, 8] (by decide +kernel)

theorem wt406 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 16 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 14, 15, 16, 18, 19, 20, 2, 0, 0, 0, 3, 5, 6, 8, 0, 7, 4, 0] [0, 9, 2, 13, 3, 14, 5, 16, 8, 20] [6, 18, 7, 19, 4, 15] (by decide +kernel)

theorem wt418 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 12 []) (h2 : 14 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 0, 15, 0, 18, 19, 20, 2, 0, 0, 16, 4, 4, 14, 7, 0, 7, 8, 1] [0, 9, 2, 13, 4, 15, 14] [6, 18, 7, 19, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt419 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 15 []) (h2 : 5 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 15, 6, 18, 0, 20, 2, 0, 0, 0, 4, 4, 14, 0, 0, 8, 0, 5] [0, 9, 2, 13, 4, 15, 14] [6, 18, 8, 20, 5] (by decide +kernel)

theorem wt421 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 18 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 15, 0, 18, 19, 0, 2, 0, 0, 0, 4, 0, 8, 0, 0, 7, 18] [0, 9, 2, 13, 4, 15, 8] [6, 18, 7, 19] (by decide +kernel)

theorem wt422 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 3 []) (h2 : 7 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 3, 2, 0, 0, 18, 8, 20, 2, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 1] [0, 9, 2, 3] [6, 18, 7, 8, 20, 1, 12] (by decide +kernel)

theorem wt424 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 16 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 14, 15, 16, 18, 19, 0, 1, 0, 3, 0, 0, 5, 6, 17, 8, 7, 4] [0, 9, 1, 11, 3, 14, 5, 16, 17, 8] [6, 18, 7, 19, 4, 15] (by decide +kernel)

theorem wt426 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 16 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 14, 15, 16, 17, 19, 20, 1, 0, 3, 0, 0, 5, 6, 18, 7, 8, 4, 1] [0, 9, 1, 11, 3, 14, 5, 16, 18, 8, 20] [6, 17, 7, 19, 4, 15] (by decide +kernel)

theorem wt427 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 5 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 0, 14, 15, 6, 18, 19, 20, 0, 1, 0, 3, 0, 4, 8, 0, 0, 7, 5, 0] [0, 10, 1, 12, 3, 14, 4, 15, 8, 20] [6, 18, 7, 19, 5] (by decide +kernel)

theorem wt428 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 6 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 0, 15, 0, 17, 19, 0, 0, 2, 0, 0, 4, 0, 8, 0, 7, 0, 6] [0, 10, 2, 13, 4, 15, 8] [6, 17, 7, 19] (by decide +kernel)

theorem wt429 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 7 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 15, 0, 18, 19, 20, 2, 0, 0, 0, 4, 0, 8, 0, 0, 7, 7, 0] [0, 9, 2, 13, 4, 15, 8, 20] [6, 18, 7, 19] (by decide +kernel)

theorem wt430 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 9 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 15, 6, 18, 19, 0, 1, 2, 3, 0, 4, 5, 8, 0, 0, 7, 9] [0, 10, 2, 13, 4, 15, 8] [6, 18, 7, 19, 9, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt431 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 10 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 15, 6, 17, 19, 0, 2, 1, 0, 3, 4, 5, 8, 0, 7, 0, 10] [0, 9, 2, 13, 4, 15, 8] [6, 17, 7, 19, 10, 1, 12, 3, 14, 5] (by decide +kernel)

theorem wt432 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 11 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 14, 15, 16, 18, 19, 0, 2, 0, 12, 3, 4, 5, 8, 7, 0, 7, 11] [0, 9, 2, 13, 4, 15, 8] [6, 18, 7, 19, 11, 12, 3, 14, 5, 16] (by decide +kernel)

theorem wt433 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 12 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 14, 15, 6, 18, 19, 20, 2, 0, 0, 3, 4, 5, 8, 0, 0, 7, 12, 0] [0, 9, 2, 13, 4, 15, 8, 20] [6, 18, 7, 19, 12, 3, 14, 5] (by decide +kernel)

theorem wt434 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 16 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 3, 14, 15, 16, 17, 19, 0, 2, 0, 0, 0, 4, 5, 6, 8, 7, 0, 13] [0, 9, 2, 3, 14, 5, 16, 8] [6, 17, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt435 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 16 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 14, 15, 16, 18, 19, 0, 1, 0, 0, 3, 4, 5, 6, 17, 8, 7, 13] [0, 9, 1, 12, 3, 14, 5, 16, 17, 8] [6, 18, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt436 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 16 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 14, 15, 16, 17, 19, 0, 1, 0, 0, 3, 4, 5, 6, 18, 7, 8, 13] [0, 9, 1, 12, 3, 14, 5, 16, 18, 8] [6, 17, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt437 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 14 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 4, 15, 6, 18, 19, 0, 1, 0, 0, 3, 0, 5, 8, 0, 0, 7, 14] [0, 9, 1, 12, 3, 4, 15, 8] [6, 18, 7, 19, 14, 5] (by decide +kernel)

theorem wt438 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 5, 16, 17, 19, 0, 2, 0, 0, 0, 4, 0, 6, 8, 7, 0, 15] [0, 9, 2, 13, 4, 5, 16, 8] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt439 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 17 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 14, 0, 16, 18, 19, 0, 2, 0, 0, 0, 3, 5, 6, 17, 8, 7, 15] [0, 9, 2, 13, 3, 14, 5, 16, 17, 8] [6, 18, 7, 19, 15] (by decide +kernel)

theorem wt440 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 18 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 14, 0, 16, 17, 19, 20, 2, 0, 0, 0, 3, 5, 6, 18, 7, 8, 15, 0] [0, 9, 2, 13, 3, 14, 5, 16, 18, 8, 20] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt441 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 16 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 0, 14, 15, 0, 18, 19, 20, 0, 1, 0, 3, 0, 4, 8, 6, 0, 7, 16, 0] [0, 10, 1, 12, 3, 14, 4, 15, 8, 20] [6, 18, 7, 19, 16] (by decide +kernel)

theorem wt442 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 15 []) (h2 : 17 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 15, 0, 17, 19, 0, 2, 0, 0, 0, 4, 0, 8, 0, 7, 0, 17] [0, 9, 2, 13, 4, 15, 8] [6, 17, 7, 19] (by decide +kernel)

theorem wt443 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 16 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 14, 15, 16, 18, 19, 0, 2, 0, 0, 0, 3, 5, 6, 20, 0, 7, 4, 0] [0, 9, 2, 13, 3, 14, 5, 16, 20] [6, 18, 7, 19, 4, 15] (by decide +kernel)

theorem wt444 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 16 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 3, 14, 15, 16, 17, 19, 0, 2, 0, 0, 0, 4, 5, 6, 20, 7, 0, 13, 0] [0, 9, 2, 3, 14, 5, 16, 20] [6, 17, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt445 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 5, 16, 17, 19, 0, 2, 0, 0, 0, 4, 0, 6, 20, 7, 0, 15, 0] [0, 9, 2, 13, 4, 5, 16, 20] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt446 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 12 []) (h2 : 7 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 14, 0, 6, 18, 19, 20, 0, 2, 0, 5, 3, 7, 0, 0, 0, 8, 0, 1] [0, 10, 2, 13, 3, 14, 7, 19] [6, 18, 8, 20, 1, 12, 5] (by decide +kernel)

theorem wt447 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 12 []) (h2 : 7 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 14, 0, 0, 18, 19, 20, 0, 2, 0, 16, 3, 7, 0, 6, 0, 8, 0, 1] [0, 10, 2, 13, 3, 14, 7, 19] [6, 18, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt448 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 12 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 14, 0, 6, 18, 19, 20, 0, 2, 0, 5, 3, 16, 0, 7, 0, 8, 0, 1] [0, 10, 2, 13, 3, 14, 16, 7, 19] [6, 18, 8, 20, 1, 12, 5] (by decide +kernel)

theorem wt449 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 4, 15, 0, 18, 8, 20, 0, 2, 0, 16, 3, 0, 3, 7, 0, 8, 0, 1] [0, 10, 2, 13, 3, 4, 15] [6, 18, 8, 20, 1, 12, 16, 7] (by decide +kernel)

theorem wt450 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 12 []) (h2 : 19 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 14, 0, 6, 18, 0, 20, 0, 2, 0, 5, 3, 19, 0, 0, 0, 8, 0, 1] [0, 10, 2, 13, 3, 14, 19] [6, 18, 8, 20, 1, 12, 5] (by decide +kernel)

theorem wt451 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 4 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 4, 18, 8, 20, 2, 0, 3, 0, 4, 0, 0, 7, 0, 7, 0, 1] [0, 9, 2, 13, 4, 5] [6, 18, 7, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt452 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 2 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 2, 18, 8, 20, 2, 0, 3, 0, 4, 0, 0, 7, 0, 7, 0, 1] [0, 9, 2, 13, 4, 5] [6, 18, 7, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt453 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 7 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 7, 18, 19, 20, 2, 0, 3, 0, 4, 0, 0, 6, 0, 8, 0, 1] [0, 9, 2, 13, 4, 5, 7, 19] [6, 18, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt457 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 5 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 15, 8, 18, 19, 0, 1, 0, 3, 0, 4, 5, 6, 0, 0, 7, 2] [0, 9, 1, 11, 3, 14, 5, 8] [6, 18, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt458 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 9 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 9, 18, 19, 20, 2, 0, 3, 0, 4, 0, 0, 7, 0, 7, 8, 1] [0, 9, 2, 13, 4, 5] [6, 18, 7, 19, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt459 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 10 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 10, 18, 19, 20, 10, 2, 3, 0, 4, 0, 0, 7, 0, 7, 8, 1] [0, 9, 10, 2, 13, 4, 5] [6, 18, 7, 19, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt460 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 11 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 16, 5, 11, 18, 19, 20, 2, 0, 2, 3, 4, 0, 0, 7, 0, 7, 8, 1] [0, 9, 2, 13, 4, 5, 11] [6, 18, 7, 19, 8, 20, 1, 12, 3, 16] (by decide +kernel)

theorem wt461 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 12 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 12, 18, 19, 20, 2, 0, 3, 2, 4, 0, 0, 7, 0, 7, 8, 1] [0, 9, 2, 13, 4, 5, 12] [6, 18, 7, 19, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt462 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 13 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 13, 18, 19, 20, 2, 0, 3, 0, 4, 0, 0, 7, 0, 7, 8, 1] [0, 9, 2, 13, 4, 5] [6, 18, 7, 19, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt463 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 14, 18, 19, 20, 2, 0, 3, 0, 4, 5, 0, 7, 0, 7, 8, 1] [0, 9, 2, 13, 4, 5, 14] [6, 18, 7, 19, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt464 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 15 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 15, 18, 19, 20, 2, 0, 3, 0, 4, 0, 5, 7, 0, 7, 8, 1] [0, 9, 2, 13, 4, 5, 15] [6, 18, 7, 19, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt465 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 17 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 17, 18, 19, 20, 2, 0, 3, 0, 4, 0, 0, 6, 7, 8, 0, 1] [0, 9, 2, 13, 4, 5, 17, 7, 19] [6, 18, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt466 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 18 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 18, 17, 19, 20, 2, 0, 3, 0, 4, 0, 0, 6, 8, 7, 0, 1] [0, 9, 2, 13, 4, 5, 18, 7, 19] [6, 17, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt467 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 19 ∈ M.getD 5 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 16, 5, 19, 18, 8, 20, 2, 0, 3, 0, 4, 0, 0, 7, 0, 7, 0, 1] [0, 9, 2, 13, 4, 5, 19] [6, 18, 7, 8, 20, 1, 11, 3, 16] (by decide +kernel)

theorem wt468 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 5 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 15, 20, 18, 19, 0, 1, 0, 0, 3, 4, 5, 6, 0, 0, 7, 2, 1] [0, 9, 1, 12, 3, 14, 5, 20] [6, 18, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt469 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 15, 4, 18, 8, 20, 0, 2, 3, 0, 4, 16, 5, 7, 0, 7, 0, 1] [0, 10, 2, 13, 4, 15, 5] [6, 18, 7, 8, 20, 1, 11, 3, 14, 16] (by decide +kernel)

theorem wt470 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 15, 9, 18, 8, 20, 2, 0, 3, 0, 4, 16, 5, 7, 0, 7, 0, 1] [0, 9, 2, 13, 4, 15, 5] [6, 18, 7, 8, 20, 1, 11, 3, 14, 16] (by decide +kernel)

theorem wt471 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 15, 10, 18, 8, 20, 0, 2, 3, 0, 4, 16, 5, 7, 0, 7, 0, 1] [0, 10, 2, 13, 4, 15, 5] [6, 18, 7, 8, 20, 1, 11, 3, 14, 16] (by decide +kernel)

theorem wt472 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 14, 15, 11, 18, 8, 20, 0, 2, 2, 3, 4, 16, 5, 7, 0, 7, 0, 1] [0, 10, 2, 13, 4, 15, 5, 11] [6, 18, 7, 8, 20, 1, 12, 3, 14, 16] (by decide +kernel)

theorem wt473 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 15, 12, 18, 8, 20, 0, 2, 3, 2, 4, 16, 5, 7, 0, 7, 0, 1] [0, 10, 2, 13, 4, 15, 5, 12] [6, 18, 7, 8, 20, 1, 11, 3, 14, 16] (by decide +kernel)

theorem wt474 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 14, 15, 13, 18, 8, 20, 0, 2, 3, 0, 4, 16, 5, 7, 0, 7, 0, 1] [0, 10, 2, 13, 4, 15, 5] [6, 18, 7, 8, 20, 1, 11, 3, 14, 16] (by decide +kernel)

theorem wt477 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 5, 19, 18, 8, 20, 2, 0, 3, 0, 4, 16, 0, 6, 0, 7, 0, 1] [0, 9, 2, 13, 4, 5, 19] [6, 18, 7, 8, 20, 1, 11, 3, 14, 16] (by decide +kernel)

theorem wt478 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 5 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 14, 15, 8, 18, 19, 0, 1, 0, 12, 3, 0, 5, 6, 0, 0, 7, 4] [0, 9, 1, 11, 12, 3, 14, 5, 8] [6, 18, 7, 19, 4, 15] (by decide +kernel)

theorem wt481 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 5 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 14, 15, 8, 18, 19, 20, 10, 1, 0, 3, 4, 5, 6, 0, 0, 7, 13, 0] [0, 9, 10, 1, 12, 3, 14, 5, 8, 20] [6, 18, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt482 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 5 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 14, 0, 8, 18, 19, 20, 10, 1, 3, 0, 0, 5, 6, 0, 0, 7, 15, 0] [0, 9, 10, 1, 11, 3, 14, 5, 8, 20] [6, 18, 7, 19, 15] (by decide +kernel)

theorem wt485 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 14 []) (h2 : 5 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 3, 14, 0, 6, 18, 19, 20, 2, 0, 0, 0, 0, 16, 0, 7, 0, 8, 0, 5] [0, 9, 2, 3, 14, 16, 7, 19] [6, 18, 8, 20, 5] (by decide +kernel)

theorem wt486 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 3, 5, 15, 16, 17, 19, 20, 0, 2, 0, 0, 0, 4, 6, 7, 8, 0, 0, 14] [0, 10, 2, 3, 5, 16, 7, 19] [6, 17, 8, 20, 14, 4, 15] (by decide +kernel)

theorem wt488 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 16 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 14, 15, 16, 18, 19, 0, 10, 1, 3, 0, 0, 5, 6, 1, 0, 7, 4] [0, 9, 10, 1, 11, 3, 14, 5, 16] [6, 18, 7, 19, 4, 15] (by decide +kernel)

theorem wt489 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 5 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 14, 15, 20, 17, 19, 0, 1, 0, 0, 3, 0, 5, 6, 0, 7, 0, 4, 0] [0, 9, 1, 12, 3, 14, 5, 20] [6, 17, 7, 19, 4, 15] (by decide +kernel)

theorem wt490 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 12 []) (h2 : 14 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 0, 0, 15, 0, 18, 0, 20, 0, 1, 0, 0, 0, 4, 6, 0, 0, 8, 0, 14] [0, 10, 1, 12] [6, 18, 8, 20, 14, 4, 15] (by decide +kernel)

theorem wt493 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 3, 16, 15, 0, 18, 19, 20, 2, 0, 0, 14, 0, 4, 6, 7, 0, 8, 0, 1] [0, 9, 2, 3, 16, 7, 19] [6, 18, 8, 20, 1, 12, 14, 4, 15] (by decide +kernel)

theorem wt494 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 5 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 14, 15, 1, 18, 19, 0, 1, 0, 3, 0, 0, 5, 6, 0, 0, 7, 4] [0, 9, 1, 11, 3, 14, 5] [6, 18, 7, 19, 4, 15] (by decide +kernel)

theorem wt495 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 7 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 4, 3, 0, 17, 19, 20, 2, 0, 0, 7, 4, 0, 0, 0, 7, 0, 8, 1] [0, 9, 2, 13, 4, 3] [6, 17, 7, 19, 8, 20, 1, 12] (by decide +kernel)

theorem wt496 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 16 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 15, 16, 18, 19, 0, 1, 0, 3, 3, 4, 5, 6, 12, 0, 7, 2] [0, 9, 1, 11, 3, 14, 5, 16, 12] [6, 18, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt497 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 5 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 15, 1, 18, 19, 0, 1, 0, 3, 0, 4, 5, 6, 0, 0, 7, 2] [0, 9, 1, 11, 3, 14, 5] [6, 18, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt498 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 5 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 15, 3, 18, 19, 0, 1, 0, 3, 0, 4, 5, 6, 0, 0, 7, 2] [0, 9, 1, 11, 3, 14, 5] [6, 18, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt499 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 3 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 0, 15, 0, 18, 19, 0, 1, 0, 12, 3, 4, 0, 6, 0, 0, 7, 2] [0, 9, 1, 11, 12, 3] [6, 18, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt500 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 0, 4, 15, 0, 17, 19, 20, 0, 1, 0, 7, 0, 0, 6, 0, 18, 8, 0, 3] [0, 10, 1, 12, 7, 19] [6, 17, 18, 8, 20, 3, 4, 15] (by decide +kernel)

theorem wt505 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 14, 0, 6, 18, 0, 1, 10, 2, 3, 0, 20, 5, 0, 0, 0, 8, 0, 0] [0, 9, 10, 2, 13, 20] [6, 18, 8, 1, 11, 3, 14, 5] (by decide +kernel)

theorem wt507 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 12 []) (h2 : 13 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 0, 6, 18, 8, 20, 2, 0, 0, 5, 3, 13, 0, 0, 0, 7, 0, 1] [0, 9, 2, 13, 3, 14] [6, 18, 7, 8, 20, 1, 12, 5] (by decide +kernel)

theorem wt511 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 14 []) (h2 : 5 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 14, 0, 6, 18, 0, 20, 0, 2, 0, 0, 3, 13, 0, 0, 0, 8, 0, 5] [0, 10, 2, 13, 3, 14] [6, 18, 8, 20, 5] (by decide +kernel)

theorem wt514 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 12 []) (h2 : 19 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 0, 0, 0, 18, 19, 20, 1, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 19] [0, 9, 1, 12] [6, 18, 7, 19, 8, 20] (by decide +kernel)

theorem wt516 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 14 []) (h2 : 5 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 3, 14, 0, 6, 18, 0, 20, 0, 2, 0, 0, 0, 0, 0, 0, 0, 8, 0, 5] [0, 10, 2, 3, 14] [6, 18, 8, 20, 5] (by decide +kernel)

theorem wt517 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 14 []) (h2 : 5 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 3, 14, 0, 6, 18, 0, 20, 0, 2, 0, 0, 0, 2, 0, 0, 0, 8, 0, 5] [0, 10, 2, 3, 14] [6, 18, 8, 20, 5] (by decide +kernel)

theorem wt518 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 16 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 14, 15, 16, 18, 19, 0, 0, 1, 3, 3, 4, 5, 6, 12, 0, 7, 13] [0, 10, 1, 11, 3, 14, 5, 16, 12] [6, 18, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt519 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 4, 5, 16, 17, 19, 0, 0, 1, 3, 3, 0, 0, 6, 12, 7, 0, 15] [0, 10, 1, 11, 3, 4, 5, 16, 12] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt521 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 16 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 14, 15, 16, 18, 19, 0, 0, 1, 3, 0, 4, 5, 6, 1, 0, 7, 13] [0, 10, 1, 11, 3, 14, 5, 16] [6, 18, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt524 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 4 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 4, 5, 16, 17, 19, 0, 0, 1, 3, 0, 0, 0, 6, 4, 7, 0, 15] [0, 10, 1, 11, 3, 4, 5, 16] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt525 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 4, 5, 16, 17, 19, 0, 0, 1, 3, 0, 0, 0, 6, 0, 7, 0, 15] [0, 10, 1, 11, 3, 4, 5, 16] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt526 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 4, 5, 16, 17, 19, 0, 0, 1, 3, 0, 0, 0, 6, 1, 7, 0, 15] [0, 10, 1, 11, 3, 4, 5, 16] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt527 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 4, 5, 16, 17, 19, 0, 0, 1, 3, 0, 0, 0, 6, 3, 7, 0, 15] [0, 10, 1, 11, 3, 4, 5, 16] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt528 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 4, 5, 16, 17, 19, 0, 0, 1, 3, 0, 0, 0, 6, 5, 7, 0, 15] [0, 10, 1, 11, 3, 4, 5, 16] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt529 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 9 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 4, 5, 16, 17, 19, 0, 10, 1, 3, 0, 0, 0, 6, 9, 7, 0, 15] [0, 10, 1, 11, 3, 4, 5, 16, 9] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt530 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 10 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 4, 5, 16, 17, 19, 0, 0, 1, 3, 0, 0, 0, 6, 10, 7, 0, 15] [0, 10, 1, 11, 3, 4, 5, 16] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt531 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 11 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 4, 5, 16, 17, 19, 0, 0, 1, 3, 0, 0, 0, 6, 11, 7, 0, 15] [0, 10, 1, 11, 3, 4, 5, 16] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt532 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 4, 5, 16, 17, 19, 0, 0, 1, 3, 0, 4, 0, 6, 13, 7, 0, 15] [0, 10, 1, 11, 3, 4, 5, 16, 13] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt533 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 14, 0, 16, 17, 19, 0, 0, 1, 3, 0, 0, 5, 6, 14, 7, 0, 15] [0, 10, 1, 11, 3, 14, 5, 16] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt535 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 13, 15, 0, 17, 0, 20, 0, 1, 3, 0, 3, 4, 6, 0, 8, 0, 0, 14] [0, 10, 1, 11, 3, 13] [6, 17, 8, 20, 14, 4, 15] (by decide +kernel)

theorem wt537 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 3 []) (h2 : 15 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 19, 15, 16, 18, 0, 20, 2, 0, 3, 0, 4, 0, 5, 15, 0, 8, 8, 1] [0, 9, 2, 13, 4, 15, 5, 16] [6, 18, 8, 20, 1, 11, 3, 19] (by decide +kernel)

theorem wt542 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 15 ∈ M.getD 16 []) (h2 : 19 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 14, 0, 16, 18, 19, 20, 1, 0, 12, 3, 0, 5, 5, 15, 0, 7, 8, 19] [0, 9, 1, 11, 12, 3, 14, 5, 16, 15] [6, 18, 7, 19, 8, 20] (by decide +kernel)

theorem wt553 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 0, 5, 14, 17, 0, 20, 2, 0, 12, 16, 4, 5, 0, 6, 8, 0, 0, 1] [0, 9, 2, 13, 4, 5, 14] [6, 17, 8, 20, 1, 11, 12, 16] (by decide +kernel)

theorem wt554 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 19 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 3, 14, 0, 16, 18, 8, 20, 2, 0, 0, 7, 0, 5, 0, 19, 0, 7, 0, 1] [0, 9, 2, 3, 14, 5, 16, 19] [6, 18, 7, 8, 20, 1, 12] (by decide +kernel)

theorem wt556 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 0, 5, 1, 17, 0, 20, 0, 2, 2, 0, 4, 0, 0, 6, 8, 0, 0, 16] [0, 10, 2, 13, 4, 5, 1, 11] [6, 17, 8, 20, 16] (by decide +kernel)

theorem wt557 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 5 []) (h2 : 16 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 4, 5, 3, 17, 0, 20, 0, 2, 12, 16, 3, 0, 0, 6, 8, 0, 0, 1] [0, 10, 2, 13, 3, 4, 5] [6, 17, 8, 20, 1, 11, 12, 16] (by decide +kernel)

theorem wt559 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 12 []) (h2 : 19 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 14, 0, 0, 17, 0, 20, 0, 2, 0, 16, 0, 19, 0, 6, 8, 0, 0, 1] [0, 10, 2, 3, 14, 19] [6, 17, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt564 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 12 []) (h2 : 13 ∈ M.getD 14 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 14, 0, 0, 17, 8, 20, 0, 2, 0, 16, 3, 13, 0, 6, 7, 0, 0, 1] [0, 10, 2, 13, 3, 14] [6, 17, 7, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt570 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 12 []) (h2 : 16 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 0, 0, 0, 0, 17, 0, 20, 0, 1, 0, 0, 0, 0, 0, 6, 8, 0, 0, 16] [0, 10, 1, 12] [6, 17, 8, 20, 16] (by decide +kernel)

theorem wt571 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 3 []) (h2 : 16 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 7, 0, 0, 17, 19, 20, 0, 2, 0, 16, 3, 0, 0, 6, 8, 0, 0, 1] [0, 10, 2, 13, 3, 7, 19] [6, 17, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt572 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 3 []) (h2 : 16 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 13, 0, 0, 17, 0, 20, 0, 2, 0, 16, 3, 0, 0, 6, 8, 0, 0, 1] [0, 10, 2, 13, 3] [6, 17, 8, 20, 1, 12, 16] (by decide +kernel)

theorem wt574 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 5 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 14, 15, 20, 17, 19, 0, 0, 1, 3, 0, 4, 5, 6, 0, 7, 0, 13, 0] [0, 10, 1, 11, 3, 14, 5, 20] [6, 17, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt576 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 3 []) (h2 : 7 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 13, 0, 0, 18, 8, 20, 0, 2, 0, 7, 3, 0, 0, 0, 0, 8, 0, 1] [0, 10, 2, 13, 3] [6, 18, 8, 20, 1, 12, 7] (by decide +kernel)

theorem wt577 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 14 []) (h2 : 5 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 14, 0, 6, 18, 19, 20, 1, 0, 3, 0, 0, 7, 0, 0, 0, 8, 0, 5] [0, 9, 1, 11, 3, 14, 7, 19] [6, 18, 8, 20, 5] (by decide +kernel)

theorem wt578 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 0, 7, 15, 0, 17, 19, 20, 0, 1, 3, 0, 0, 4, 6, 0, 8, 0, 0, 14] [0, 10, 1, 11, 3, 7, 19] [6, 17, 8, 20, 14, 4, 15] (by decide +kernel)

theorem wt579 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 15 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 0, 5, 16, 18, 8, 20, 0, 2, 0, 7, 4, 0, 5, 15, 0, 7, 0, 1] [0, 10, 2, 13, 4, 5, 16, 15] [6, 18, 7, 8, 20, 1, 12] (by decide +kernel)

theorem wt583 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 14 []) (h2 : 5 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 3, 14, 0, 6, 18, 0, 20, 0, 2, 0, 0, 0, 19, 0, 0, 0, 8, 0, 5] [0, 10, 2, 3, 14, 19] [6, 18, 8, 20, 5] (by decide +kernel)

theorem wt586 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 5 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 0, 5, 20, 17, 19, 0, 0, 2, 0, 0, 4, 0, 6, 0, 18, 7, 15, 0] [0, 10, 2, 13, 4, 5, 20] [6, 17, 18, 7, 19, 15] (by decide +kernel)

theorem wt587 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 13 []) (h2 : 5 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 0, 0, 6, 18, 0, 20, 0, 2, 12, 2, 1, 0, 0, 0, 0, 8, 0, 5] [0, 10, 2, 13, 1, 11, 12] [6, 18, 8, 20, 5] (by decide +kernel)

theorem wt588 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 3, 4, 15, 6, 18, 0, 20, 0, 2, 12, 5, 0, 0, 3, 0, 0, 8, 0, 1] [0, 10, 2, 3, 4, 15] [6, 18, 8, 20, 1, 11, 12, 5] (by decide +kernel)

theorem wt589 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 13 []) (h2 : 7 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 0, 0, 0, 18, 8, 20, 0, 2, 2, 0, 1, 0, 0, 0, 0, 7, 0, 7] [0, 10, 2, 13, 1, 11] [6, 18, 7, 8, 20] (by decide +kernel)

theorem wt590 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 13 []) (h2 : 14 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 13, 0, 15, 0, 18, 0, 20, 1, 0, 2, 0, 1, 4, 6, 0, 0, 8, 0, 14] [0, 9, 1, 11, 2, 13] [6, 18, 8, 20, 14, 4, 15] (by decide +kernel)

theorem wt591 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 13 []) (h2 : 16 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 0, 0, 0, 18, 0, 20, 0, 2, 2, 0, 1, 0, 0, 6, 0, 8, 0, 16] [0, 10, 2, 13, 1, 11] [6, 18, 8, 20, 16] (by decide +kernel)

theorem wt592 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 13 []) (h2 : 19 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 0, 0, 0, 18, 0, 20, 0, 2, 2, 0, 1, 0, 0, 0, 0, 8, 8, 19] [0, 10, 2, 13, 1, 11] [6, 18, 8, 20, 19] (by decide +kernel)

theorem wt593 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 13 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 0, 15, 0, 18, 19, 0, 0, 2, 12, 2, 1, 0, 6, 0, 0, 7, 4] [0, 10, 2, 13, 1, 11, 12] [6, 18, 7, 19, 4, 15] (by decide +kernel)

theorem wt594 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 13 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 0, 0, 0, 17, 19, 0, 1, 0, 0, 2, 1, 0, 6, 0, 7, 0, 15] [0, 9, 1, 12, 2, 13] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt595 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 15 []) (h2 : 5 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 4, 15, 6, 18, 0, 20, 1, 0, 0, 3, 0, 0, 1, 0, 0, 8, 0, 5] [0, 9, 1, 12, 3, 4, 15] [6, 18, 8, 20, 5] (by decide +kernel)

theorem wt596 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 13 []) (h2 : 8 ∈ M.getD 15 []) (h3 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (econs h3 (enil M)))) [10, 11, 13, 14, 15, 0, 18, 19, 0, 0, 1, 3, 0, 6, 4, 8, 0, 0, 7, 2] [0, 10, 1, 11, 3, 14, 4, 15, 8] [6, 18, 7, 19, 2, 13] (by decide +kernel)

theorem wt597 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 7 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 4, 1, 0, 18, 19, 20, 1, 0, 3, 0, 0, 0, 0, 0, 0, 7, 8, 7] [0, 9, 1, 11, 3, 4] [6, 18, 7, 19, 8, 20] (by decide +kernel)

theorem wt598 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 4 []) (h2 : 16 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 4, 1, 0, 17, 0, 20, 1, 0, 3, 0, 0, 0, 0, 6, 8, 0, 0, 16] [0, 9, 1, 11, 3, 4] [6, 17, 8, 20, 16] (by decide +kernel)

theorem wt599 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 12 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 0, 15, 0, 18, 19, 0, 1, 0, 12, 0, 0, 0, 6, 0, 0, 7, 4] [0, 9, 1, 11, 12] [6, 18, 7, 19, 4, 15] (by decide +kernel)

theorem wt600 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 5 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 4, 3, 16, 18, 8, 20, 0, 2, 0, 5, 4, 0, 0, 7, 0, 7, 0, 1] [0, 10, 2, 13, 4, 3] [6, 18, 7, 8, 20, 1, 12, 5, 16] (by decide +kernel)

theorem wt601 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 4, 3, 0, 18, 19, 20, 0, 2, 0, 19, 4, 0, 0, 0, 0, 7, 8, 1] [0, 10, 2, 13, 4, 3] [6, 18, 7, 19, 8, 20, 1, 12] (by decide +kernel)

theorem wt602 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 12 ∈ M.getD 16 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 3, 14, 15, 16, 17, 19, 0, 0, 2, 0, 2, 0, 5, 6, 12, 7, 0, 4] [0, 10, 2, 3, 14, 5, 16, 12] [6, 17, 7, 19, 4, 15] (by decide +kernel)

theorem wt603 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 12 []) (h2 : 13 ∈ M.getD 16 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 0, 5, 16, 17, 19, 20, 0, 2, 0, 7, 4, 0, 0, 13, 7, 0, 8, 1] [0, 10, 2, 13, 4, 5, 16] [6, 17, 7, 19, 8, 20, 1, 12] (by decide +kernel)

theorem wt604 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 3 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 3, 0, 15, 0, 18, 19, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 7, 4] [0, 9, 2, 3] [6, 18, 7, 19, 4, 15] (by decide +kernel)

theorem wt605 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 3 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 3, 2, 15, 0, 17, 19, 0, 0, 2, 0, 0, 0, 0, 6, 0, 7, 0, 4] [0, 10, 2, 3] [6, 17, 7, 19, 4, 15] (by decide +kernel)

theorem wt606 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 3 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 13, 15, 0, 17, 19, 0, 1, 0, 3, 0, 3, 0, 6, 0, 7, 0, 4] [0, 9, 1, 11, 3, 13] [6, 17, 7, 19, 4, 15] (by decide +kernel)

theorem wt607 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 4 []) (h2 : 3 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 14, 20, 6, 18, 0, 3, 0, 2, 0, 0, 4, 5, 0, 0, 0, 8, 0, 0] [0, 10, 2, 13, 4, 20] [6, 18, 8, 3, 14, 5] (by decide +kernel)

theorem wt608 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 4 []) (h2 : 7 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 4, 20, 0, 18, 8, 7, 1, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0] [0, 9, 1, 11, 3, 4, 20] [6, 18, 7, 8] (by decide +kernel)

theorem wt609 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 4 []) (h2 : 19 ∈ M.getD 8 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 4, 20, 0, 18, 0, 19, 1, 0, 3, 0, 0, 0, 0, 0, 0, 8, 8, 1] [0, 9, 1, 11, 3, 4, 20] [6, 18, 8, 19] (by decide +kernel)

theorem wt610 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 13 []) (h2 : 8 ∈ M.getD 15 []) (h3 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (econs h3 (enil M)))) [9, 12, 0, 4, 15, 0, 18, 19, 0, 1, 0, 0, 3, 6, 0, 8, 0, 0, 7, 13] [0, 9, 1, 12, 3, 4, 15, 8] [6, 18, 7, 19, 13] (by decide +kernel)

theorem wt611 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 16 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 14, 0, 16, 17, 19, 0, 0, 2, 0, 0, 3, 5, 6, 2, 7, 0, 15] [0, 10, 2, 13, 3, 14, 5, 16] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt612 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 12 []) (h2 : 3 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 4, 15, 16, 18, 19, 20, 1, 0, 0, 14, 0, 5, 6, 7, 0, 8, 0, 3] [0, 9, 1, 12, 14, 5, 16, 7, 19] [6, 18, 8, 20, 3, 4, 15] (by decide +kernel)

theorem wt613 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 0, 15, 0, 18, 0, 20, 1, 0, 0, 3, 0, 4, 6, 0, 0, 8, 0, 14] [0, 9, 1, 12, 3] [6, 18, 8, 20, 14, 4, 15] (by decide +kernel)

theorem wt614 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 3 []) (h2 : 14 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 3, 2, 15, 0, 17, 0, 20, 2, 0, 0, 0, 0, 4, 6, 0, 8, 0, 0, 14] [0, 9, 2, 3] [6, 17, 8, 20, 14, 4, 15] (by decide +kernel)

theorem wt615 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 12 []) (h2 : 16 ∈ M.getD 20 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 0, 0, 0, 17, 0, 20, 1, 0, 0, 19, 0, 0, 0, 6, 8, 0, 0, 16] [0, 9, 1, 12, 19] [6, 17, 8, 20, 16] (by decide +kernel)

theorem wt616 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 12 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 0, 0, 0, 18, 19, 0, 1, 0, 12, 0, 0, 0, 6, 0, 0, 7, 15] [0, 9, 1, 11, 12] [6, 18, 7, 19, 15] (by decide +kernel)

theorem wt617 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 5 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 13, 0, 5, 1, 17, 19, 0, 0, 2, 2, 0, 4, 0, 6, 0, 7, 0, 15] [0, 10, 2, 13, 4, 5, 1, 11] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt618 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 12 []) (h2 : 14 ∈ M.getD 15 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 14, 15, 6, 18, 0, 20, 0, 2, 0, 5, 0, 4, 14, 0, 0, 8, 0, 1] [0, 10, 2, 3, 14, 4, 15] [6, 18, 8, 20, 1, 12, 5] (by decide +kernel)

theorem wt619 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 12 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 0, 15, 0, 17, 19, 0, 1, 0, 0, 0, 4, 0, 6, 0, 7, 0, 2] [0, 9, 1, 12] [6, 17, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt620 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 3 []) (h2 : 5 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 2, 0, 6, 18, 0, 20, 0, 2, 0, 5, 0, 0, 0, 0, 0, 8, 0, 1] [0, 10, 2, 3] [6, 18, 8, 20, 1, 12, 5] (by decide +kernel)

theorem wt621 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 3 []) (h2 : 5 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 3, 7, 0, 6, 18, 19, 20, 0, 2, 0, 5, 0, 0, 0, 0, 0, 8, 0, 1] [0, 10, 2, 3, 7, 19] [6, 18, 8, 20, 1, 12, 5] (by decide +kernel)

theorem wt622 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 3 []) (h2 : 5 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 13, 0, 6, 18, 0, 20, 0, 2, 0, 5, 3, 0, 0, 0, 0, 8, 0, 1] [0, 10, 2, 13, 3] [6, 18, 8, 20, 1, 12, 5] (by decide +kernel)

theorem wt623 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 13 ∈ M.getD 3 []) (h2 : 19 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 13, 0, 0, 18, 0, 20, 0, 2, 0, 19, 3, 0, 0, 0, 0, 8, 8, 1] [0, 10, 2, 13, 3] [6, 18, 8, 20, 1, 12, 19] (by decide +kernel)

theorem wt624 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 5 []) (h2 : 2 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 13, 14, 15, 0, 18, 19, 0, 1, 0, 0, 3, 4, 5, 6, 0, 0, 7, 2] [0, 9, 1, 12, 3, 14, 5] [6, 18, 7, 19, 2, 13, 4, 15] (by decide +kernel)

theorem wt625 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 3 []) (h2 : 5 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 3, 19, 0, 6, 18, 0, 20, 0, 2, 12, 5, 0, 0, 0, 0, 0, 8, 0, 1] [0, 10, 2, 3, 19] [6, 18, 8, 20, 1, 11, 12, 5] (by decide +kernel)

theorem wt626 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 3 []) (h2 : 16 ∈ M.getD 12 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 11, 3, 19, 0, 0, 18, 0, 20, 0, 2, 12, 16, 0, 0, 0, 6, 0, 8, 0, 1] [0, 10, 2, 3, 19] [6, 18, 8, 20, 1, 11, 12, 16] (by decide +kernel)

theorem wt627 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 13 []) (h2 : 4 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 0, 15, 0, 18, 19, 0, 0, 2, 0, 0, 8, 0, 6, 0, 0, 7, 4] [0, 10, 2, 13, 8] [6, 18, 7, 19, 4, 15] (by decide +kernel)

theorem wt628 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 12 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 0, 15, 0, 17, 19, 0, 1, 0, 12, 0, 4, 0, 6, 0, 18, 7, 13] [0, 9, 1, 11, 12] [6, 17, 18, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt629 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 1 ∈ M.getD 5 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 11, 0, 14, 15, 1, 18, 19, 0, 1, 0, 3, 0, 4, 5, 6, 0, 0, 7, 13] [0, 9, 1, 11, 3, 14, 5] [6, 18, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt630 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 0 ∈ M.getD 3 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 12, 0, 0, 15, 0, 17, 19, 0, 1, 0, 0, 3, 4, 0, 6, 0, 7, 0, 13] [0, 9, 1, 12, 3] [6, 17, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt631 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 2 ∈ M.getD 3 []) (h2 : 13 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 3, 2, 15, 0, 18, 19, 0, 2, 0, 0, 0, 4, 0, 6, 0, 0, 7, 13] [0, 9, 2, 3] [6, 18, 7, 19, 13, 4, 15] (by decide +kernel)

theorem wt632 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 8 ∈ M.getD 13 []) (h2 : 15 ∈ M.getD 19 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 0, 0, 17, 19, 0, 10, 2, 0, 0, 8, 0, 6, 0, 7, 0, 15] [0, 9, 10, 2, 13, 8] [6, 17, 7, 19, 15] (by decide +kernel)

theorem wt633 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 3 ∈ M.getD 4 []) (h2 : 15 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 4, 3, 16, 18, 19, 20, 0, 2, 0, 3, 15, 0, 5, 7, 0, 8, 0, 1] [0, 10, 2, 13, 15, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3, 4] (by decide +kernel)

theorem wt634 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 6 ∈ M.getD 4 []) (h2 : 15 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 4, 6, 16, 18, 19, 20, 0, 2, 0, 3, 15, 0, 5, 7, 0, 8, 0, 1] [0, 10, 2, 13, 15, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3, 4] (by decide +kernel)

theorem wt635 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 4 []) (h2 : 15 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 14, 14, 16, 18, 19, 20, 0, 2, 0, 3, 15, 4, 5, 7, 0, 8, 0, 1] [0, 10, 2, 13, 15, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3, 14, 4] (by decide +kernel)

theorem wt636 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 20 ∈ M.getD 4 []) (h2 : 15 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 12, 13, 4, 20, 16, 18, 19, 20, 0, 2, 0, 3, 15, 0, 5, 7, 0, 8, 0, 1] [0, 10, 2, 13, 15, 5, 16, 7, 19] [6, 18, 8, 20, 1, 12, 3, 4] (by decide +kernel)

theorem wt637 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 5 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 0, 0, 16, 18, 0, 5, 0, 2, 0, 0, 20, 0, 0, 6, 0, 8, 0, 0] [0, 10, 2, 13, 20] [6, 18, 8, 5, 16] (by decide +kernel)

theorem wt638 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 7 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 0, 0, 0, 18, 8, 7, 0, 2, 0, 0, 20, 0, 0, 0, 0, 8, 0, 0] [0, 10, 2, 13, 20] [6, 18, 8, 7] (by decide +kernel)

theorem wt639 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 14 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [9, 0, 13, 0, 0, 16, 18, 0, 14, 2, 0, 0, 0, 20, 5, 0, 6, 0, 8, 0, 0] [0, 9, 2, 13, 20] [6, 18, 8, 14, 5, 16] (by decide +kernel)

theorem wt640 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 16 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 0, 0, 0, 18, 0, 16, 0, 2, 0, 0, 20, 0, 0, 6, 0, 8, 0, 0] [0, 10, 2, 13, 20] [6, 18, 8, 16] (by decide +kernel)

theorem wt641 (M : List (List ℕ)) (hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v []) (h1 : 19 ∈ M.getD 8 []) (h2 : 20 ∈ M.getD 13 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  leaf 21 0 6 N0 M hN _ (econs h1 (econs h2 (enil M))) [10, 0, 13, 0, 0, 0, 18, 0, 19, 0, 2, 0, 0, 20, 0, 0, 0, 0, 8, 8, 0] [0, 10, 2, 13, 20] [6, 18, 8, 19] (by decide +kernel)

end PEqualNP.Outside.L_lib_29418

open PEqualNP.Outside.L_lib_29418

theorem PEqualNP.Outside.L_lib_29418 : (
  let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [4, 14], [5, 15], [6, 16], [17, 18], [8, 19], [0, 20], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8, 18], [7, 8], [0, 8], [0, 1]]
  ∀ M : List (List ℕ), M.length = 21 →
    (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hN : ∀ v, v < 21 → ∀ w ∈ N0.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hR : ∀ v, v < 21 → ∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v := fun v hv => (hM v hv).2.1
  have hC : ∀ v, v < 21 → 3 ≤ (M.getD v []).toFinset.card := fun v hv => (hM v hv).2.2
  obtain ⟨e1, he1, hl1, hv1, hk1⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 13 [3, 4] 3 (hR 13 (by decide)) (by decide) (hC 13 (by decide))
  have c1 : ∀ x : ℕ, x < 21 → x ≠ 13 ∧ x ∉ [3, 4] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20] := by decide
  have m1 := c1 e1 hl1 ⟨hv1, hk1⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at m1
  rcases m1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wt3 M hN he1
  · obtain ⟨e2, he2, hl2, hv2, hk2⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 15 [5, 6] 3 (hR 15 (by decide)) (by decide) (hC 15 (by decide))
    have c2 : ∀ x : ℕ, x < 21 → x ≠ 15 ∧ x ∉ [5, 6] → x ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20] := by decide
    have m2 := c2 e2 hl2 ⟨hv2, hk2⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m2
    rcases m2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wt5 M hN he2
    · obtain ⟨e3, he3, hl3, hv3, hk3⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
      have c3 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
      have m3 := c3 e3 hl3 ⟨hv3, hk3⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m3
      rcases m3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt1 M hN he3
      · exact wt12 M hN he1 he3
      · exact wt13 M hN he3
      · exact wt587 M hN he1 he3
      · exact wt15 M hN he3
      · exact wt334 M hN he2 he3
      · exact wt17 M hN he3
      · exact wt18 M hN he3
      · exact wt19 M hN he3
      · exact wt20 M hN he3
      · exact wt21 M hN he3
      · exact wt22 M hN he3
      · exact wt358 M hN he2 he3
      · exact wt24 M hN he3
      · exact wt68 M hN he2 he3
      · exact wt26 M hN he3
      · exact wt27 M hN he3
      · exact wt67 M hN he2 he3
    · exact wt66 M hN he2
    · obtain ⟨e4, he4, hl4, hv4, hk4⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
      have c4 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
      have m4 := c4 e4 hl4 ⟨hv4, hk4⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m4
      rcases m4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨e5, he5, hl5, hv5, hk5⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
        have c5 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
        have m5 := c5 e5 hl5 ⟨hv5, hk5⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m5
        rcases m5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt1 M hN he5
        · exact wt12 M hN he1 he5
        · exact wt13 M hN he5
        · exact wt174 M hN he2 he5
        · exact wt15 M hN he5
        · exact wt370 M hN he4 he5
        · exact wt17 M hN he5
        · exact wt18 M hN he5
        · exact wt19 M hN he5
        · exact wt20 M hN he5
        · exact wt21 M hN he5
        · exact wt22 M hN he5
        · exact wt490 M hN he4 he5
        · exact wt24 M hN he5
        · exact wt403 M hN he2 he5
        · exact wt26 M hN he5
        · exact wt27 M hN he5
        · exact wt514 M hN he4 he5
      · exact wt87 M hN he4
      · exact wt88 M hN he4
      · exact wt588 M hN he4 he2
      · exact wt92 M hN he4
      · exact wt401 M hN he4 he2
      · exact wt95 M hN he4
      · exact wt96 M hN he4
      · exact wt97 M hN he4
      · exact wt98 M hN he4
      · exact wt99 M hN he4
      · exact wt100 M hN he4 he2
      · exact wt101 M hN he4
      · exact wt449 M hN he4 he2
      · exact wt107 M hN he4
      · exact wt108 M hN he4
      · exact wt234 M hN he4 he2
      · exact wt33 M hN he4
    · exact wt64 M hN he2
    · exact wt63 M hN he2
    · obtain ⟨e6, he6, hl6, hv6, hk6⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 19 [0, 8] 3 (hR 19 (by decide)) (by decide) (hC 19 (by decide))
      have c6 : ∀ x : ℕ, x < 21 → x ≠ 19 ∧ x ∉ [0, 8] → x ∈ [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] := by decide
      have m6 := c6 e6 hl6 ⟨hv6, hk6⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m6
      rcases m6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt318 M hN he2 he6
      · obtain ⟨e7, he7, hl7, hv7, hk7⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
        have c7 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
        have m7 := c7 e7 hl7 ⟨hv7, hk7⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m7
        rcases m7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt1 M hN he7
        · exact wt12 M hN he1 he7
        · exact wt13 M hN he7
        · exact wt587 M hN he1 he7
        · exact wt15 M hN he7
        · exact wt589 M hN he1 he7
        · exact wt17 M hN he7
        · exact wt18 M hN he7
        · exact wt19 M hN he7
        · exact wt20 M hN he7
        · exact wt21 M hN he7
        · exact wt22 M hN he7
        · exact wt590 M hN he1 he7
        · exact wt24 M hN he7
        · exact wt591 M hN he1 he7
        · exact wt26 M hN he7
        · exact wt27 M hN he7
        · exact wt592 M hN he1 he7
      · exact wt400 M hN he2 he6
      · exact wt593 M hN he1 he6
      · exact wt427 M hN he2 he6
      · exact wt428 M hN he2 he6
      · exact wt429 M hN he2 he6
      · exact wt430 M hN he2 he6
      · exact wt431 M hN he2 he6
      · exact wt432 M hN he2 he6
      · exact wt433 M hN he2 he6
      · obtain ⟨e8, he8, hl8, hv8, hk8⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
        have c8 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
        have m8 := c8 e8 hl8 ⟨hv8, hk8⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m8
        rcases m8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt1 M hN he8
        · exact wt12 M hN he1 he8
        · exact wt13 M hN he8
        · exact wt587 M hN he1 he8
        · exact wt15 M hN he8
        · exact wt589 M hN he1 he8
        · exact wt17 M hN he8
        · exact wt18 M hN he8
        · exact wt19 M hN he8
        · exact wt20 M hN he8
        · exact wt21 M hN he8
        · exact wt22 M hN he8
        · exact wt590 M hN he1 he8
        · exact wt24 M hN he8
        · exact wt591 M hN he1 he8
        · exact wt26 M hN he8
        · exact wt27 M hN he8
        · exact wt592 M hN he1 he8
      · exact wt437 M hN he2 he6
      · exact wt594 M hN he1 he6
      · exact wt441 M hN he2 he6
      · exact wt442 M hN he2 he6
      · exact wt421 M hN he2 he6
      · exact wt314 M hN he2 he6
    · exact wt61 M hN he2
    · exact wt60 M hN he2
    · exact wt59 M hN he2
    · exact wt58 M hN he2
    · exact wt57 M hN he2
    · obtain ⟨e9, he9, hl9, hv9, hk9⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
      have c9 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
      have m9 := c9 e9 hl9 ⟨hv9, hk9⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m9
      rcases m9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt1 M hN he9
      · exact wt12 M hN he1 he9
      · exact wt13 M hN he9
      · exact wt419 M hN he2 he9
      · exact wt15 M hN he9
      · exact wt589 M hN he1 he9
      · exact wt17 M hN he9
      · exact wt18 M hN he9
      · exact wt19 M hN he9
      · exact wt20 M hN he9
      · exact wt21 M hN he9
      · exact wt22 M hN he9
      · exact wt590 M hN he1 he9
      · exact wt24 M hN he9
      · exact wt591 M hN he1 he9
      · exact wt26 M hN he9
      · exact wt27 M hN he9
      · exact wt592 M hN he1 he9
    · exact wt55 M hN he2
    · exact wt54 M hN he2
    · exact wt53 M hN he2
    · exact wt52 M hN he2
    · obtain ⟨e10, he10, hl10, hv10, hk10⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 8 [0, 20] 3 (hR 8 (by decide)) (by decide) (hC 8 (by decide))
      have c10 : ∀ x : ℕ, x < 21 → x ≠ 8 ∧ x ∉ [0, 20] → x ∈ [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
      have m10 := c10 e10 hl10 ⟨hv10, hk10⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m10
      rcases m10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt193 M hN he10 he2
      · exact wt80 M hN he10
      · exact wt51 M hN he10 he2
      · exact wt50 M hN he10
      · exact wt186 M hN he10 he2
      · exact wt48 M hN he10
      · exact wt405 M hN he10 he2
      · exact wt46 M hN he10
      · exact wt45 M hN he10
      · exact wt44 M hN he10
      · exact wt43 M hN he10
      · exact wt42 M hN he10
      · exact wt144 M hN he10 he2
      · exact wt40 M hN he10
      · exact wt241 M hN he10 he2
      · exact wt38 M hN he10
      · exact wt37 M hN he10
      · exact wt352 M hN he10 he2
  · exact wt8 M hN he1
  · exact wt9 M hN he1
  · obtain ⟨e11, he11, hl11, hv11, hk11⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 15 [5, 6] 3 (hR 15 (by decide)) (by decide) (hC 15 (by decide))
    have c11 : ∀ x : ℕ, x < 21 → x ≠ 15 ∧ x ∉ [5, 6] → x ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20] := by decide
    have m11 := c11 e11 hl11 ⟨hv11, hk11⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m11
    rcases m11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wt5 M hN he11
    · obtain ⟨e12, he12, hl12, hv12, hk12⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
      have c12 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
      have m12 := c12 e12 hl12 ⟨hv12, hk12⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m12
      rcases m12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt1 M hN he12
      · exact wt84 M hN he11 he12
      · exact wt13 M hN he12
      · exact wt595 M hN he11 he12
      · exact wt15 M hN he12
      · exact wt334 M hN he11 he12
      · exact wt17 M hN he12
      · exact wt18 M hN he12
      · exact wt19 M hN he12
      · exact wt20 M hN he12
      · exact wt21 M hN he12
      · exact wt22 M hN he12
      · exact wt358 M hN he11 he12
      · exact wt24 M hN he12
      · exact wt68 M hN he11 he12
      · exact wt26 M hN he12
      · exact wt27 M hN he12
      · exact wt67 M hN he11 he12
    · exact wt66 M hN he11
    · obtain ⟨e13, he13, hl13, hv13, hk13⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
      have c13 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
      have m13 := c13 e13 hl13 ⟨hv13, hk13⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m13
      rcases m13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨e14, he14, hl14, hv14, hk14⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
        have c14 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
        have m14 := c14 e14 hl14 ⟨hv14, hk14⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m14
        rcases m14 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt1 M hN he14
        · exact wt86 M hN he13 he14
        · exact wt13 M hN he14
        · exact wt174 M hN he11 he14
        · exact wt15 M hN he14
        · exact wt370 M hN he13 he14
        · exact wt17 M hN he14
        · exact wt18 M hN he14
        · exact wt19 M hN he14
        · exact wt20 M hN he14
        · exact wt21 M hN he14
        · exact wt22 M hN he14
        · exact wt490 M hN he13 he14
        · exact wt24 M hN he14
        · exact wt403 M hN he11 he14
        · exact wt26 M hN he14
        · exact wt27 M hN he14
        · exact wt514 M hN he13 he14
      · exact wt87 M hN he13
      · exact wt88 M hN he13
      · exact wt588 M hN he13 he11
      · exact wt92 M hN he13
      · exact wt401 M hN he13 he11
      · exact wt95 M hN he13
      · exact wt96 M hN he13
      · exact wt97 M hN he13
      · exact wt98 M hN he13
      · exact wt99 M hN he13
      · exact wt100 M hN he13 he11
      · exact wt101 M hN he13
      · exact wt449 M hN he13 he11
      · exact wt107 M hN he13
      · exact wt108 M hN he13
      · exact wt234 M hN he13 he11
      · exact wt33 M hN he13
    · exact wt64 M hN he11
    · exact wt63 M hN he11
    · obtain ⟨e15, he15, hl15, hv15, hk15⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 19 [0, 8] 3 (hR 19 (by decide)) (by decide) (hC 19 (by decide))
      have c15 : ∀ x : ℕ, x < 21 → x ≠ 19 ∧ x ∉ [0, 8] → x ∈ [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] := by decide
      have m15 := c15 e15 hl15 ⟨hv15, hk15⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m15
      rcases m15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt318 M hN he11 he15
      · exact wt596 M hN he1 he11 he15
      · exact wt400 M hN he11 he15
      · obtain ⟨e16, he16, hl16, hv16, hk16⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 4 [5, 15] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
        have c16 : ∀ x : ℕ, x < 21 → x ≠ 4 ∧ x ∉ [5, 15] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20] := by decide
        have m16 := c16 e16 hl16 ⟨hv16, hk16⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m16
        rcases m16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt4 M hN he16
        · obtain ⟨e17, he17, hl17, hv17, hk17⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
          have c17 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
          have m17 := c17 e17 hl17 ⟨hv17, hk17⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m17
          rcases m17 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt1 M hN he17
          · exact wt30 M hN he16 he17
          · exact wt13 M hN he17
          · exact wt14 M hN he16 he17
          · exact wt15 M hN he17
          · exact wt597 M hN he16 he17
          · exact wt17 M hN he17
          · exact wt18 M hN he17
          · exact wt19 M hN he17
          · exact wt20 M hN he17
          · exact wt21 M hN he17
          · exact wt22 M hN he17
          · exact wt23 M hN he16 he17
          · exact wt24 M hN he17
          · exact wt598 M hN he16 he17
          · exact wt26 M hN he17
          · exact wt27 M hN he17
          · exact wt291 M hN he16 he17
        · exact wt82 M hN he16
        · obtain ⟨e18, he18, hl18, hv18, hk18⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c18 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m18 := c18 e18 hl18 ⟨hv18, hk18⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m18
          rcases m18 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt599 M hN he18 he15
          · exact wt87 M hN he18
          · exact wt88 M hN he18
          · exact wt600 M hN he16 he18
          · exact wt92 M hN he18
          · exact wt495 M hN he16 he18
          · exact wt95 M hN he18
          · exact wt96 M hN he18
          · exact wt97 M hN he18
          · exact wt98 M hN he18
          · exact wt99 M hN he18
          · exact wt320 M hN he16 he18
          · exact wt101 M hN he18
          · exact wt105 M hN he16 he18
          · exact wt107 M hN he18
          · exact wt108 M hN he18
          · exact wt601 M hN he16 he18
          · exact wt33 M hN he18
        · obtain ⟨e19, he19, hl19, hv19, hk19⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c19 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m19 := c19 e19 hl19 ⟨hv19, hk19⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m19
          rcases m19 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt599 M hN he19 he15
          · exact wt87 M hN he19
          · exact wt88 M hN he19
          · obtain ⟨e20, he20, hl20, hv20, hk20⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c20 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m20 := c20 e20 hl20 ⟨hv20, hk20⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m20
            rcases m20 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt91 M hN he19 he20
            · exact wt162 M hN he20
            · exact wt373 M hN he19 he20
            · exact wt232 M hN he20
            · exact wt233 M hN he20
            · exact wt446 M hN he19 he20
            · exact wt240 M hN he20
            · exact wt277 M hN he20
            · exact wt276 M hN he20
            · exact wt275 M hN he20
            · exact wt263 M hN he20
            · exact wt507 M hN he19 he20
            · exact wt258 M hN he20
            · exact wt448 M hN he19 he20
            · exact wt194 M hN he20
            · exact wt175 M hN he20
            · exact wt450 M hN he19 he20
            · exact wt32 M hN he20
          · exact wt92 M hN he19
          · obtain ⟨e21, he21, hl21, hv21, hk21⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 16 [6, 7] 3 (hR 16 (by decide)) (by decide) (hC 16 (by decide))
            have c21 : ∀ x : ℕ, x < 21 → x ≠ 16 ∧ x ∉ [6, 7] → x ∈ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
            have m21 := c21 e21 hl21 ⟨hv21, hk21⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m21
            rcases m21 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt94 M hN he19 he21
            · exact wt488 M hN he21 he15
            · exact wt372 M hN he19 he21
            · exact wt378 M hN he19 he21
            · exact wt379 M hN he19 he21
            · exact wt380 M hN he19 he21
            · exact wt406 M hN he21 he15
            · exact wt381 M hN he19 he21
            · exact wt382 M hN he19 he21
            · exact wt383 M hN he19 he21
            · exact wt602 M hN he21 he15
            · exact wt603 M hN he19 he21
            · exact wt394 M hN he19 he21
            · exact wt579 M hN he19 he21
            · exact wt424 M hN he21 he15
            · exact wt426 M hN he21 he15
            · exact wt554 M hN he19 he21
            · exact wt443 M hN he21 he15
          · exact wt95 M hN he19
          · exact wt96 M hN he19
          · exact wt97 M hN he19
          · exact wt98 M hN he19
          · exact wt99 M hN he19
          · obtain ⟨e22, he22, hl22, hv22, hk22⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
            have c22 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m22 := c22 e22 hl22 ⟨hv22, hk22⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m22
            rcases m22 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt321 M hN he22 he19
            · exact wt90 M hN he22
            · exact wt322 M hN he22 he19
            · exact wt242 M hN he22 he19
            · exact wt124 M hN he22
            · exact wt256 M hN he22 he19
            · exact wt122 M hN he22
            · exact wt121 M hN he22
            · exact wt120 M hN he22
            · exact wt119 M hN he22
            · exact wt118 M hN he22
            · exact wt325 M hN he22 he19
            · exact wt116 M hN he22
            · exact wt493 M hN he22 he19
            · exact wt114 M hN he22
            · exact wt113 M hN he22
            · exact wt345 M hN he22 he19
            · exact wt31 M hN he22
          · exact wt101 M hN he19
          · obtain ⟨e23, he23, hl23, hv23, hk23⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c23 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m23 := c23 e23 hl23 ⟨hv23, hk23⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m23
            rcases m23 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt106 M hN he19 he23
            · exact wt162 M hN he23
            · exact wt375 M hN he19 he23
            · exact wt232 M hN he23
            · exact wt233 M hN he23
            · exact wt447 M hN he19 he23
            · exact wt240 M hN he23
            · exact wt277 M hN he23
            · exact wt276 M hN he23
            · exact wt275 M hN he23
            · exact wt263 M hN he23
            · exact wt564 M hN he19 he23
            · exact wt258 M hN he23
            · obtain ⟨e24, he24, hl24, hv24, hk24⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 5 [6, 16] 3 (hR 5 (by decide)) (by decide) (hC 5 (by decide))
              have c24 : ∀ x : ℕ, x < 21 → x ≠ 5 ∧ x ∉ [6, 16] → x ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
              have m24 := c24 e24 hl24 ⟨hv24, hk24⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m24
              rcases m24 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt102 M hN he24 he19
              · exact wt494 M hN he24 he15
              · exact wt257 M hN he24 he23
              · exact wt557 M hN he24 he19
              · exact wt469 M hN he24 he23
              · exact wt374 M hN he24 he19
              · exact wt478 M hN he24 he15
              · exact wt470 M hN he24 he23
              · exact wt471 M hN he24 he23
              · exact wt472 M hN he24 he23
              · exact wt473 M hN he24 he23
              · exact wt474 M hN he24 he23
              · exact wt553 M hN he24 he19
              · exact wt200 M hN he24 he23
              · exact wt196 M hN he24 he23
              · exact wt195 M hN he24 he23
              · exact wt477 M hN he24 he23
              · exact wt489 M hN he24 he15
            · exact wt194 M hN he23
            · exact wt175 M hN he23
            · exact wt559 M hN he19 he23
            · exact wt32 M hN he23
          · exact wt107 M hN he19
          · exact wt108 M hN he19
          · obtain ⟨e25, he25, hl25, hv25, hk25⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 7 [8, 19] 3 (hR 7 (by decide)) (by decide) (hC 7 (by decide))
            have c25 : ∀ x : ℕ, x < 21 → x ≠ 7 ∧ x ∉ [8, 19] → x ∈ [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] := by decide
            have m25 := c25 e25 hl25 ⟨hv25, hk25⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m25
            rcases m25 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt163 M hN he25 he19
            · exact wt266 M hN he25 he11
            · exact wt313 M hN he25 he19
            · exact wt238 M hN he25 he11
            · exact wt288 M hN he25 he19
            · exact wt289 M hN he25 he19
            · exact wt296 M hN he25 he19
            · exact wt315 M hN he25 he11
            · exact wt365 M hN he25 he11
            · exact wt316 M hN he25 he19
            · exact wt335 M hN he25 he11
            · exact wt353 M hN he25 he19
            · exact wt301 M hN he25 he19
            · exact wt303 M hN he25 he19
            · exact wt305 M hN he25 he19
            · exact wt306 M hN he25 he19
            · exact wt307 M hN he25 he19
            · exact wt166 M hN he25 he11
          · exact wt33 M hN he19
        · exact wt141 M hN he16
        · obtain ⟨e26, he26, hl26, hv26, hk26⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c26 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m26 := c26 e26 hl26 ⟨hv26, hk26⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m26
          rcases m26 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt599 M hN he26 he15
          · exact wt87 M hN he26
          · exact wt88 M hN he26
          · obtain ⟨e27, he27, hl27, hv27, hk27⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c27 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m27 := c27 e27 hl27 ⟨hv27, hk27⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m27
            rcases m27 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt91 M hN he26 he27
            · exact wt162 M hN he27
            · exact wt373 M hN he26 he27
            · exact wt232 M hN he27
            · exact wt233 M hN he27
            · exact wt446 M hN he26 he27
            · exact wt240 M hN he27
            · exact wt277 M hN he27
            · exact wt276 M hN he27
            · exact wt275 M hN he27
            · exact wt263 M hN he27
            · exact wt507 M hN he26 he27
            · exact wt258 M hN he27
            · exact wt448 M hN he26 he27
            · exact wt194 M hN he27
            · exact wt175 M hN he27
            · exact wt450 M hN he26 he27
            · exact wt32 M hN he27
          · exact wt92 M hN he26
          · obtain ⟨e28, he28, hl28, hv28, hk28⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 16 [6, 7] 3 (hR 16 (by decide)) (by decide) (hC 16 (by decide))
            have c28 : ∀ x : ℕ, x < 21 → x ≠ 16 ∧ x ∉ [6, 7] → x ∈ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
            have m28 := c28 e28 hl28 ⟨hv28, hk28⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m28
            rcases m28 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt94 M hN he26 he28
            · exact wt488 M hN he28 he15
            · exact wt372 M hN he26 he28
            · exact wt378 M hN he26 he28
            · exact wt379 M hN he26 he28
            · exact wt380 M hN he26 he28
            · exact wt406 M hN he28 he15
            · exact wt381 M hN he26 he28
            · exact wt382 M hN he26 he28
            · exact wt383 M hN he26 he28
            · exact wt602 M hN he28 he15
            · exact wt603 M hN he26 he28
            · exact wt394 M hN he26 he28
            · exact wt579 M hN he26 he28
            · exact wt424 M hN he28 he15
            · exact wt426 M hN he28 he15
            · exact wt554 M hN he26 he28
            · exact wt443 M hN he28 he15
          · exact wt95 M hN he26
          · exact wt96 M hN he26
          · exact wt97 M hN he26
          · exact wt98 M hN he26
          · exact wt99 M hN he26
          · obtain ⟨e29, he29, hl29, hv29, hk29⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
            have c29 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m29 := c29 e29 hl29 ⟨hv29, hk29⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m29
            rcases m29 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt321 M hN he29 he26
            · exact wt90 M hN he29
            · exact wt322 M hN he29 he26
            · exact wt242 M hN he29 he26
            · exact wt124 M hN he29
            · exact wt256 M hN he29 he26
            · exact wt122 M hN he29
            · exact wt121 M hN he29
            · exact wt120 M hN he29
            · exact wt119 M hN he29
            · exact wt118 M hN he29
            · exact wt325 M hN he29 he26
            · exact wt116 M hN he29
            · exact wt493 M hN he29 he26
            · exact wt114 M hN he29
            · exact wt113 M hN he29
            · exact wt345 M hN he29 he26
            · exact wt31 M hN he29
          · exact wt101 M hN he26
          · obtain ⟨e30, he30, hl30, hv30, hk30⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c30 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m30 := c30 e30 hl30 ⟨hv30, hk30⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m30
            rcases m30 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt106 M hN he26 he30
            · exact wt162 M hN he30
            · exact wt375 M hN he26 he30
            · exact wt232 M hN he30
            · exact wt233 M hN he30
            · exact wt447 M hN he26 he30
            · exact wt240 M hN he30
            · exact wt277 M hN he30
            · exact wt276 M hN he30
            · exact wt275 M hN he30
            · exact wt263 M hN he30
            · exact wt564 M hN he26 he30
            · exact wt258 M hN he30
            · obtain ⟨e31, he31, hl31, hv31, hk31⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 5 [6, 16] 3 (hR 5 (by decide)) (by decide) (hC 5 (by decide))
              have c31 : ∀ x : ℕ, x < 21 → x ≠ 5 ∧ x ∉ [6, 16] → x ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
              have m31 := c31 e31 hl31 ⟨hv31, hk31⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m31
              rcases m31 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt102 M hN he31 he26
              · exact wt494 M hN he31 he15
              · exact wt257 M hN he31 he30
              · exact wt557 M hN he31 he26
              · exact wt469 M hN he31 he30
              · exact wt374 M hN he31 he26
              · exact wt478 M hN he31 he15
              · exact wt470 M hN he31 he30
              · exact wt471 M hN he31 he30
              · exact wt472 M hN he31 he30
              · exact wt473 M hN he31 he30
              · exact wt474 M hN he31 he30
              · exact wt553 M hN he31 he26
              · exact wt200 M hN he31 he30
              · exact wt196 M hN he31 he30
              · exact wt195 M hN he31 he30
              · exact wt477 M hN he31 he30
              · exact wt489 M hN he31 he15
            · exact wt194 M hN he30
            · exact wt175 M hN he30
            · exact wt559 M hN he26 he30
            · exact wt32 M hN he30
          · exact wt107 M hN he26
          · exact wt108 M hN he26
          · obtain ⟨e32, he32, hl32, hv32, hk32⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 7 [8, 19] 3 (hR 7 (by decide)) (by decide) (hC 7 (by decide))
            have c32 : ∀ x : ℕ, x < 21 → x ≠ 7 ∧ x ∉ [8, 19] → x ∈ [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] := by decide
            have m32 := c32 e32 hl32 ⟨hv32, hk32⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m32
            rcases m32 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt163 M hN he32 he26
            · exact wt266 M hN he32 he11
            · exact wt313 M hN he32 he26
            · exact wt238 M hN he32 he11
            · exact wt288 M hN he32 he26
            · exact wt289 M hN he32 he26
            · exact wt296 M hN he32 he26
            · exact wt315 M hN he32 he11
            · exact wt365 M hN he32 he11
            · exact wt316 M hN he32 he26
            · exact wt335 M hN he32 he11
            · exact wt353 M hN he32 he26
            · exact wt301 M hN he32 he26
            · exact wt303 M hN he32 he26
            · exact wt305 M hN he32 he26
            · exact wt306 M hN he32 he26
            · exact wt307 M hN he32 he26
            · exact wt166 M hN he32 he11
          · exact wt33 M hN he26
        · exact wt139 M hN he16
        · exact wt138 M hN he16
        · exact wt137 M hN he16
        · exact wt136 M hN he16
        · exact wt135 M hN he16
        · obtain ⟨e33, he33, hl33, hv33, hk33⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
          have c33 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
          have m33 := c33 e33 hl33 ⟨hv33, hk33⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m33
          rcases m33 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt604 M hN he33 he15
          · exact wt90 M hN he33
          · exact wt605 M hN he33 he15
          · exact wt130 M hN he33 he16
          · exact wt124 M hN he33
          · exact wt161 M hN he33 he16
          · exact wt122 M hN he33
          · exact wt121 M hN he33
          · exact wt120 M hN he33
          · exact wt119 M hN he33
          · exact wt118 M hN he33
          · exact wt606 M hN he33 he15
          · exact wt116 M hN he33
          · exact wt160 M hN he33 he16
          · exact wt114 M hN he33
          · exact wt113 M hN he33
          · exact wt159 M hN he33 he16
          · exact wt31 M hN he33
        · exact wt129 M hN he16
        · exact wt128 M hN he16
        · exact wt127 M hN he16
        · exact wt126 M hN he16
        · obtain ⟨e34, he34, hl34, hv34, hk34⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 8 [0, 20] 3 (hR 8 (by decide)) (by decide) (hC 8 (by decide))
          have c34 : ∀ x : ℕ, x < 21 → x ≠ 8 ∧ x ∉ [0, 20] → x ∈ [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
          have m34 := c34 e34 hl34 ⟨hv34, hk34⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m34
          rcases m34 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt158 M hN he16 he34
          · exact wt80 M hN he34
          · exact wt607 M hN he16 he34
          · exact wt50 M hN he34
          · exact wt152 M hN he16 he34
          · exact wt48 M hN he34
          · exact wt608 M hN he16 he34
          · exact wt46 M hN he34
          · exact wt45 M hN he34
          · exact wt44 M hN he34
          · exact wt43 M hN he34
          · exact wt42 M hN he34
          · exact wt125 M hN he16 he34
          · exact wt40 M hN he34
          · exact wt202 M hN he16 he34
          · exact wt38 M hN he34
          · exact wt37 M hN he34
          · exact wt609 M hN he16 he34
      · exact wt427 M hN he11 he15
      · exact wt428 M hN he11 he15
      · exact wt429 M hN he11 he15
      · exact wt430 M hN he11 he15
      · exact wt431 M hN he11 he15
      · exact wt432 M hN he11 he15
      · exact wt433 M hN he11 he15
      · exact wt610 M hN he1 he11 he15
      · exact wt437 M hN he11 he15
      · obtain ⟨e35, he35, hl35, hv35, hk35⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 16 [6, 7] 3 (hR 16 (by decide)) (by decide) (hC 16 (by decide))
        have c35 : ∀ x : ℕ, x < 21 → x ≠ 16 ∧ x ∉ [6, 7] → x ∈ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
        have m35 := c35 e35 hl35 ⟨hv35, hk35⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m35
        rcases m35 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt525 M hN he35 he15
        · exact wt526 M hN he35 he15
        · exact wt611 M hN he35 he15
        · exact wt527 M hN he35 he15
        · exact wt524 M hN he35 he15
        · exact wt528 M hN he35 he15
        · exact wt438 M hN he35 he15
        · exact wt529 M hN he35 he15
        · exact wt530 M hN he35 he15
        · exact wt531 M hN he35 he15
        · exact wt519 M hN he35 he15
        · exact wt532 M hN he35 he15
        · exact wt533 M hN he35 he15
        · obtain ⟨e36, he36, hl36, hv36, hk36⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
          have c36 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
          have m36 := c36 e36 hl36 ⟨hv36, hk36⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m36
          rcases m36 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt1 M hN he36
          · obtain ⟨e37, he37, hl37, hv37, hk37⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
            have c37 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
            have m37 := c37 e37 hl37 ⟨hv37, hk37⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m37
            rcases m37 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt86 M hN he37 he36
            · exact wt87 M hN he37
            · exact wt88 M hN he37
            · exact wt231 M hN he37 he36
            · exact wt92 M hN he37
            · exact wt500 M hN he37 he36
            · exact wt95 M hN he37
            · exact wt96 M hN he37
            · exact wt97 M hN he37
            · exact wt98 M hN he37
            · exact wt99 M hN he37
            · exact wt612 M hN he37 he36
            · exact wt101 M hN he37
            · exact wt227 M hN he37 he36
            · exact wt107 M hN he37
            · exact wt108 M hN he37
            · exact wt319 M hN he37 he36
            · exact wt33 M hN he37
          · exact wt13 M hN he36
          · obtain ⟨e38, he38, hl38, hv38, hk38⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c38 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m38 := c38 e38 hl38 ⟨hv38, hk38⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m38
            rcases m38 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt516 M hN he38 he36
            · exact wt162 M hN he38
            · exact wt517 M hN he38 he36
            · exact wt232 M hN he38
            · exact wt233 M hN he38
            · exact wt577 M hN he38 he36
            · exact wt240 M hN he38
            · exact wt277 M hN he38
            · exact wt276 M hN he38
            · exact wt275 M hN he38
            · exact wt263 M hN he38
            · exact wt511 M hN he38 he36
            · exact wt258 M hN he38
            · exact wt485 M hN he38 he36
            · exact wt194 M hN he38
            · exact wt175 M hN he38
            · exact wt583 M hN he38 he36
            · exact wt32 M hN he38
          · exact wt15 M hN he36
          · exact wt395 M hN he35 he36
          · exact wt17 M hN he36
          · exact wt18 M hN he36
          · exact wt19 M hN he36
          · exact wt20 M hN he36
          · exact wt21 M hN he36
          · exact wt22 M hN he36
          · obtain ⟨e39, he39, hl39, hv39, hk39⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
            have c39 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m39 := c39 e39 hl39 ⟨hv39, hk39⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m39
            rcases m39 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt613 M hN he39 he36
            · exact wt90 M hN he39
            · exact wt614 M hN he39 he36
            · exact wt486 M hN he39 he36
            · exact wt124 M hN he39
            · exact wt578 M hN he39 he36
            · exact wt122 M hN he39
            · exact wt121 M hN he39
            · exact wt120 M hN he39
            · exact wt119 M hN he39
            · exact wt118 M hN he39
            · exact wt535 M hN he39 he36
            · exact wt116 M hN he39
            · exact wt333 M hN he39 he36
            · exact wt114 M hN he39
            · exact wt113 M hN he39
            · exact wt537 M hN he39 he35
            · exact wt31 M hN he39
          · exact wt24 M hN he36
          · obtain ⟨e40, he40, hl40, hv40, hk40⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
            have c40 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
            have m40 := c40 e40 hl40 ⟨hv40, hk40⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m40
            rcases m40 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt570 M hN he40 he36
            · exact wt87 M hN he40
            · exact wt88 M hN he40
            · obtain ⟨e41, he41, hl41, hv41, hk41⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
              have c41 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
              have m41 := c41 e41 hl41 ⟨hv41, hk41⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m41
              rcases m41 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt91 M hN he40 he41
              · exact wt162 M hN he41
              · exact wt373 M hN he40 he41
              · exact wt232 M hN he41
              · exact wt233 M hN he41
              · exact wt446 M hN he40 he41
              · exact wt240 M hN he41
              · exact wt277 M hN he41
              · exact wt276 M hN he41
              · exact wt275 M hN he41
              · exact wt263 M hN he41
              · exact wt507 M hN he40 he41
              · exact wt258 M hN he41
              · exact wt448 M hN he40 he41
              · exact wt194 M hN he41
              · exact wt175 M hN he41
              · exact wt450 M hN he40 he41
              · exact wt32 M hN he41
            · exact wt92 M hN he40
            · exact wt579 M hN he40 he35
            · exact wt95 M hN he40
            · exact wt96 M hN he40
            · exact wt97 M hN he40
            · exact wt98 M hN he40
            · exact wt99 M hN he40
            · obtain ⟨e42, he42, hl42, hv42, hk42⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
              have c42 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
              have m42 := c42 e42 hl42 ⟨hv42, hk42⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m42
              rcases m42 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt321 M hN he42 he40
              · exact wt90 M hN he42
              · exact wt322 M hN he42 he40
              · exact wt242 M hN he42 he40
              · exact wt124 M hN he42
              · exact wt256 M hN he42 he40
              · exact wt122 M hN he42
              · exact wt121 M hN he42
              · exact wt120 M hN he42
              · exact wt119 M hN he42
              · exact wt118 M hN he42
              · exact wt325 M hN he42 he40
              · exact wt116 M hN he42
              · exact wt493 M hN he42 he40
              · exact wt114 M hN he42
              · exact wt113 M hN he42
              · exact wt345 M hN he42 he40
              · exact wt31 M hN he42
            · exact wt101 M hN he40
            · obtain ⟨e43, he43, hl43, hv43, hk43⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
              have c43 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
              have m43 := c43 e43 hl43 ⟨hv43, hk43⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m43
              rcases m43 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt106 M hN he40 he43
              · exact wt162 M hN he43
              · exact wt375 M hN he40 he43
              · exact wt232 M hN he43
              · exact wt233 M hN he43
              · exact wt447 M hN he40 he43
              · exact wt240 M hN he43
              · exact wt277 M hN he43
              · exact wt276 M hN he43
              · exact wt275 M hN he43
              · exact wt263 M hN he43
              · exact wt564 M hN he40 he43
              · exact wt258 M hN he43
              · obtain ⟨e44, he44, hl44, hv44, hk44⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 5 [6, 16] 3 (hR 5 (by decide)) (by decide) (hC 5 (by decide))
                have c44 : ∀ x : ℕ, x < 21 → x ≠ 5 ∧ x ∉ [6, 16] → x ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
                have m44 := c44 e44 hl44 ⟨hv44, hk44⟩
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at m44
                rcases m44 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact wt25 M hN he44 he36
                · exact wt556 M hN he44 he36
                · exact wt257 M hN he44 he43
                · exact wt557 M hN he44 he40
                · exact wt469 M hN he44 he43
                · exact wt374 M hN he44 he40
                · exact wt482 M hN he44 he15
                · exact wt470 M hN he44 he43
                · exact wt471 M hN he44 he43
                · exact wt472 M hN he44 he43
                · exact wt473 M hN he44 he43
                · exact wt474 M hN he44 he43
                · exact wt553 M hN he44 he40
                · exact wt200 M hN he44 he43
                · exact wt196 M hN he44 he43
                · exact wt195 M hN he44 he43
                · exact wt477 M hN he44 he43
                · exact wt586 M hN he44 he15
              · exact wt194 M hN he43
              · exact wt175 M hN he43
              · exact wt559 M hN he40 he43
              · exact wt32 M hN he43
            · exact wt107 M hN he40
            · exact wt108 M hN he40
            · exact wt615 M hN he40 he36
            · exact wt33 M hN he40
          · exact wt26 M hN he36
          · exact wt27 M hN he36
          · exact wt542 M hN he35 he36
        · exact wt439 M hN he35 he15
        · exact wt440 M hN he35 he15
        · obtain ⟨e45, he45, hl45, hv45, hk45⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c45 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m45 := c45 e45 hl45 ⟨hv45, hk45⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m45
          rcases m45 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt616 M hN he45 he15
          · exact wt87 M hN he45
          · exact wt88 M hN he45
          · obtain ⟨e46, he46, hl46, hv46, hk46⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c46 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m46 := c46 e46 hl46 ⟨hv46, hk46⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m46
            rcases m46 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt91 M hN he45 he46
            · exact wt162 M hN he46
            · exact wt373 M hN he45 he46
            · exact wt232 M hN he46
            · exact wt233 M hN he46
            · exact wt446 M hN he45 he46
            · exact wt240 M hN he46
            · exact wt277 M hN he46
            · exact wt276 M hN he46
            · exact wt275 M hN he46
            · exact wt263 M hN he46
            · exact wt507 M hN he45 he46
            · exact wt258 M hN he46
            · exact wt448 M hN he45 he46
            · exact wt194 M hN he46
            · exact wt175 M hN he46
            · exact wt450 M hN he45 he46
            · exact wt32 M hN he46
          · exact wt92 M hN he45
          · exact wt554 M hN he45 he35
          · exact wt95 M hN he45
          · exact wt96 M hN he45
          · exact wt97 M hN he45
          · exact wt98 M hN he45
          · exact wt99 M hN he45
          · obtain ⟨e47, he47, hl47, hv47, hk47⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
            have c47 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m47 := c47 e47 hl47 ⟨hv47, hk47⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m47
            rcases m47 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt321 M hN he47 he45
            · exact wt90 M hN he47
            · exact wt322 M hN he47 he45
            · exact wt242 M hN he47 he45
            · exact wt124 M hN he47
            · exact wt256 M hN he47 he45
            · exact wt122 M hN he47
            · exact wt121 M hN he47
            · exact wt120 M hN he47
            · exact wt119 M hN he47
            · exact wt118 M hN he47
            · exact wt325 M hN he47 he45
            · exact wt116 M hN he47
            · exact wt493 M hN he47 he45
            · exact wt114 M hN he47
            · exact wt113 M hN he47
            · exact wt345 M hN he47 he45
            · exact wt31 M hN he47
          · exact wt101 M hN he45
          · obtain ⟨e48, he48, hl48, hv48, hk48⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c48 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m48 := c48 e48 hl48 ⟨hv48, hk48⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m48
            rcases m48 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt106 M hN he45 he48
            · exact wt162 M hN he48
            · exact wt375 M hN he45 he48
            · exact wt232 M hN he48
            · exact wt233 M hN he48
            · exact wt447 M hN he45 he48
            · exact wt240 M hN he48
            · exact wt277 M hN he48
            · exact wt276 M hN he48
            · exact wt275 M hN he48
            · exact wt263 M hN he48
            · exact wt564 M hN he45 he48
            · exact wt258 M hN he48
            · obtain ⟨e49, he49, hl49, hv49, hk49⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 5 [6, 16] 3 (hR 5 (by decide)) (by decide) (hC 5 (by decide))
              have c49 : ∀ x : ℕ, x < 21 → x ≠ 5 ∧ x ∉ [6, 16] → x ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
              have m49 := c49 e49 hl49 ⟨hv49, hk49⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m49
              rcases m49 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt102 M hN he49 he45
              · exact wt617 M hN he49 he15
              · exact wt257 M hN he49 he48
              · exact wt557 M hN he49 he45
              · exact wt469 M hN he49 he48
              · exact wt374 M hN he49 he45
              · exact wt482 M hN he49 he15
              · exact wt470 M hN he49 he48
              · exact wt471 M hN he49 he48
              · exact wt472 M hN he49 he48
              · exact wt473 M hN he49 he48
              · exact wt474 M hN he49 he48
              · exact wt553 M hN he49 he45
              · exact wt200 M hN he49 he48
              · exact wt196 M hN he49 he48
              · exact wt195 M hN he49 he48
              · exact wt477 M hN he49 he48
              · exact wt586 M hN he49 he15
            · exact wt194 M hN he48
            · exact wt175 M hN he48
            · exact wt559 M hN he45 he48
            · exact wt32 M hN he48
          · exact wt107 M hN he45
          · exact wt108 M hN he45
          · obtain ⟨e50, he50, hl50, hv50, hk50⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 7 [8, 19] 3 (hR 7 (by decide)) (by decide) (hC 7 (by decide))
            have c50 : ∀ x : ℕ, x < 21 → x ≠ 7 ∧ x ∉ [8, 19] → x ∈ [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] := by decide
            have m50 := c50 e50 hl50 ⟨hv50, hk50⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m50
            rcases m50 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt163 M hN he50 he45
            · exact wt266 M hN he50 he11
            · exact wt313 M hN he50 he45
            · exact wt238 M hN he50 he11
            · exact wt288 M hN he50 he45
            · exact wt289 M hN he50 he45
            · exact wt296 M hN he50 he45
            · exact wt315 M hN he50 he11
            · exact wt365 M hN he50 he11
            · exact wt316 M hN he50 he45
            · exact wt335 M hN he50 he11
            · exact wt353 M hN he50 he45
            · exact wt301 M hN he50 he45
            · exact wt303 M hN he50 he45
            · exact wt305 M hN he50 he45
            · exact wt306 M hN he50 he45
            · exact wt307 M hN he50 he45
            · exact wt166 M hN he50 he11
          · exact wt33 M hN he45
        · exact wt445 M hN he35 he15
      · exact wt441 M hN he11 he15
      · exact wt442 M hN he11 he15
      · exact wt421 M hN he11 he15
      · exact wt314 M hN he11 he15
    · exact wt61 M hN he11
    · exact wt60 M hN he11
    · exact wt59 M hN he11
    · exact wt58 M hN he11
    · exact wt57 M hN he11
    · obtain ⟨e51, he51, hl51, hv51, hk51⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
      have c51 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
      have m51 := c51 e51 hl51 ⟨hv51, hk51⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m51
      rcases m51 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨e52, he52, hl52, hv52, hk52⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
        have c52 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
        have m52 := c52 e52 hl52 ⟨hv52, hk52⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m52
        rcases m52 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt1 M hN he52
        · exact wt86 M hN he51 he52
        · exact wt13 M hN he52
        · exact wt419 M hN he11 he52
        · exact wt15 M hN he52
        · exact wt370 M hN he51 he52
        · exact wt17 M hN he52
        · exact wt18 M hN he52
        · exact wt19 M hN he52
        · exact wt20 M hN he52
        · exact wt21 M hN he52
        · exact wt22 M hN he52
        · exact wt490 M hN he51 he52
        · exact wt24 M hN he52
        · exact wt570 M hN he51 he52
        · exact wt26 M hN he52
        · exact wt27 M hN he52
        · exact wt514 M hN he51 he52
      · exact wt87 M hN he51
      · exact wt88 M hN he51
      · exact wt618 M hN he51 he11
      · exact wt92 M hN he51
      · exact wt355 M hN he51 he11
      · exact wt95 M hN he51
      · exact wt96 M hN he51
      · exact wt97 M hN he51
      · exact wt98 M hN he51
      · exact wt99 M hN he51
      · obtain ⟨e53, he53, hl53, hv53, hk53⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
        have c53 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
        have m53 := c53 e53 hl53 ⟨hv53, hk53⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m53
        rcases m53 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt321 M hN he53 he51
        · exact wt90 M hN he53
        · exact wt322 M hN he53 he51
        · exact wt242 M hN he53 he51
        · exact wt124 M hN he53
        · exact wt256 M hN he53 he51
        · exact wt122 M hN he53
        · exact wt121 M hN he53
        · exact wt120 M hN he53
        · exact wt119 M hN he53
        · exact wt118 M hN he53
        · exact wt325 M hN he53 he51
        · exact wt116 M hN he53
        · exact wt326 M hN he53 he11
        · exact wt114 M hN he53
        · exact wt113 M hN he53
        · exact wt56 M hN he53 he11
        · exact wt31 M hN he53
      · exact wt101 M hN he51
      · exact wt418 M hN he51 he11
      · exact wt107 M hN he51
      · exact wt108 M hN he51
      · exact wt310 M hN he51 he11
      · exact wt33 M hN he51
    · exact wt55 M hN he11
    · exact wt54 M hN he11
    · exact wt53 M hN he11
    · exact wt52 M hN he11
    · obtain ⟨e54, he54, hl54, hv54, hk54⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 8 [0, 20] 3 (hR 8 (by decide)) (by decide) (hC 8 (by decide))
      have c54 : ∀ x : ℕ, x < 21 → x ≠ 8 ∧ x ∉ [0, 20] → x ∈ [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
      have m54 := c54 e54 hl54 ⟨hv54, hk54⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m54
      rcases m54 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt193 M hN he54 he11
      · exact wt80 M hN he54
      · exact wt51 M hN he54 he11
      · exact wt50 M hN he54
      · exact wt186 M hN he54 he11
      · exact wt48 M hN he54
      · exact wt405 M hN he54 he11
      · exact wt46 M hN he54
      · exact wt45 M hN he54
      · exact wt44 M hN he54
      · exact wt43 M hN he54
      · exact wt42 M hN he54
      · exact wt144 M hN he54 he11
      · exact wt40 M hN he54
      · exact wt241 M hN he54 he11
      · exact wt38 M hN he54
      · exact wt37 M hN he54
      · exact wt352 M hN he54 he11
  · exact wt180 M hN he1
  · obtain ⟨e55, he55, hl55, hv55, hk55⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 15 [5, 6] 3 (hR 15 (by decide)) (by decide) (hC 15 (by decide))
    have c55 : ∀ x : ℕ, x < 21 → x ≠ 15 ∧ x ∉ [5, 6] → x ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20] := by decide
    have m55 := c55 e55 hl55 ⟨hv55, hk55⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m55
    rcases m55 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wt5 M hN he55
    · obtain ⟨e56, he56, hl56, hv56, hk56⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
      have c56 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
      have m56 := c56 e56 hl56 ⟨hv56, hk56⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m56
      rcases m56 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt1 M hN he56
      · exact wt84 M hN he55 he56
      · exact wt13 M hN he56
      · exact wt595 M hN he55 he56
      · exact wt15 M hN he56
      · exact wt334 M hN he55 he56
      · exact wt17 M hN he56
      · exact wt18 M hN he56
      · exact wt19 M hN he56
      · exact wt20 M hN he56
      · exact wt21 M hN he56
      · exact wt22 M hN he56
      · exact wt358 M hN he55 he56
      · exact wt24 M hN he56
      · exact wt68 M hN he55 he56
      · exact wt26 M hN he56
      · exact wt27 M hN he56
      · exact wt67 M hN he55 he56
    · exact wt66 M hN he55
    · obtain ⟨e57, he57, hl57, hv57, hk57⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
      have c57 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
      have m57 := c57 e57 hl57 ⟨hv57, hk57⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m57
      rcases m57 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨e58, he58, hl58, hv58, hk58⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
        have c58 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
        have m58 := c58 e58 hl58 ⟨hv58, hk58⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m58
        rcases m58 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt1 M hN he58
        · exact wt86 M hN he57 he58
        · exact wt13 M hN he58
        · exact wt174 M hN he55 he58
        · exact wt15 M hN he58
        · exact wt370 M hN he57 he58
        · exact wt17 M hN he58
        · exact wt18 M hN he58
        · exact wt19 M hN he58
        · exact wt20 M hN he58
        · exact wt21 M hN he58
        · exact wt22 M hN he58
        · exact wt490 M hN he57 he58
        · exact wt24 M hN he58
        · exact wt403 M hN he55 he58
        · exact wt26 M hN he58
        · exact wt27 M hN he58
        · exact wt514 M hN he57 he58
      · exact wt87 M hN he57
      · exact wt88 M hN he57
      · exact wt588 M hN he57 he55
      · exact wt92 M hN he57
      · exact wt401 M hN he57 he55
      · exact wt95 M hN he57
      · exact wt96 M hN he57
      · exact wt97 M hN he57
      · exact wt98 M hN he57
      · exact wt99 M hN he57
      · exact wt100 M hN he57 he55
      · exact wt101 M hN he57
      · exact wt449 M hN he57 he55
      · exact wt107 M hN he57
      · exact wt108 M hN he57
      · exact wt234 M hN he57 he55
      · exact wt33 M hN he57
    · exact wt64 M hN he55
    · exact wt63 M hN he55
    · obtain ⟨e59, he59, hl59, hv59, hk59⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 19 [0, 8] 3 (hR 19 (by decide)) (by decide) (hC 19 (by decide))
      have c59 : ∀ x : ℕ, x < 21 → x ≠ 19 ∧ x ∉ [0, 8] → x ∈ [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] := by decide
      have m59 := c59 e59 hl59 ⟨hv59, hk59⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m59
      rcases m59 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt226 M hN he1 he59
      · obtain ⟨e60, he60, hl60, hv60, hk60⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
        have c60 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
        have m60 := c60 e60 hl60 ⟨hv60, hk60⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m60
        rcases m60 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt499 M hN he60 he59
        · exact wt90 M hN he60
        · obtain ⟨e61, he61, hl61, hv61, hk61⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c61 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m61 := c61 e61 hl61 ⟨hv61, hk61⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m61
          rcases m61 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt619 M hN he61 he59
          · exact wt87 M hN he61
          · exact wt88 M hN he61
          · exact wt620 M hN he60 he61
          · exact wt92 M hN he61
          · exact wt422 M hN he60 he61
          · exact wt95 M hN he61
          · exact wt96 M hN he61
          · exact wt97 M hN he61
          · exact wt98 M hN he61
          · exact wt99 M hN he61
          · exact wt322 M hN he60 he61
          · exact wt101 M hN he61
          · exact wt104 M hN he60 he61
          · exact wt107 M hN he61
          · exact wt108 M hN he61
          · exact wt134 M hN he60 he61
          · exact wt33 M hN he61
        · obtain ⟨e62, he62, hl62, hv62, hk62⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c62 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m62 := c62 e62 hl62 ⟨hv62, hk62⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m62
          rcases m62 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt619 M hN he62 he59
          · exact wt87 M hN he62
          · exact wt88 M hN he62
          · obtain ⟨e63, he63, hl63, hv63, hk63⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c63 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m63 := c63 e63 hl63 ⟨hv63, hk63⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m63
            rcases m63 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt91 M hN he62 he63
            · exact wt162 M hN he63
            · exact wt373 M hN he62 he63
            · exact wt232 M hN he63
            · exact wt233 M hN he63
            · exact wt446 M hN he62 he63
            · exact wt240 M hN he63
            · exact wt277 M hN he63
            · exact wt276 M hN he63
            · exact wt275 M hN he63
            · exact wt263 M hN he63
            · exact wt507 M hN he62 he63
            · exact wt258 M hN he63
            · exact wt448 M hN he62 he63
            · exact wt194 M hN he63
            · exact wt175 M hN he63
            · exact wt450 M hN he62 he63
            · exact wt32 M hN he63
          · exact wt92 M hN he62
          · obtain ⟨e64, he64, hl64, hv64, hk64⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 16 [6, 7] 3 (hR 16 (by decide)) (by decide) (hC 16 (by decide))
            have c64 : ∀ x : ℕ, x < 21 → x ≠ 16 ∧ x ∉ [6, 7] → x ∈ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
            have m64 := c64 e64 hl64 ⟨hv64, hk64⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m64
            rcases m64 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt94 M hN he62 he64
            · exact wt219 M hN he64 he59
            · exact wt372 M hN he62 he64
            · exact wt378 M hN he62 he64
            · exact wt379 M hN he62 he64
            · exact wt380 M hN he62 he64
            · exact wt366 M hN he64 he59
            · exact wt381 M hN he62 he64
            · exact wt382 M hN he62 he64
            · exact wt383 M hN he62 he64
            · exact wt496 M hN he64 he59
            · exact wt603 M hN he62 he64
            · exact wt394 M hN he62 he64
            · exact wt579 M hN he62 he64
            · exact wt396 M hN he64 he59
            · exact wt397 M hN he64 he59
            · exact wt554 M hN he62 he64
            · exact wt359 M hN he64 he59
          · exact wt95 M hN he62
          · exact wt96 M hN he62
          · exact wt97 M hN he62
          · exact wt98 M hN he62
          · exact wt99 M hN he62
          · exact wt242 M hN he60 he62
          · exact wt101 M hN he62
          · obtain ⟨e65, he65, hl65, hv65, hk65⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c65 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m65 := c65 e65 hl65 ⟨hv65, hk65⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m65
            rcases m65 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt106 M hN he62 he65
            · exact wt162 M hN he65
            · exact wt375 M hN he62 he65
            · exact wt232 M hN he65
            · exact wt233 M hN he65
            · exact wt447 M hN he62 he65
            · exact wt240 M hN he65
            · exact wt277 M hN he65
            · exact wt276 M hN he65
            · exact wt275 M hN he65
            · exact wt263 M hN he65
            · exact wt564 M hN he62 he65
            · exact wt258 M hN he65
            · obtain ⟨e66, he66, hl66, hv66, hk66⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 5 [6, 16] 3 (hR 5 (by decide)) (by decide) (hC 5 (by decide))
              have c66 : ∀ x : ℕ, x < 21 → x ≠ 5 ∧ x ∉ [6, 16] → x ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
              have m66 := c66 e66 hl66 ⟨hv66, hk66⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m66
              rcases m66 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt102 M hN he66 he62
              · exact wt497 M hN he66 he59
              · exact wt257 M hN he66 he65
              · exact wt498 M hN he66 he59
              · exact wt469 M hN he66 he65
              · exact wt374 M hN he66 he62
              · exact wt457 M hN he66 he59
              · exact wt470 M hN he66 he65
              · exact wt471 M hN he66 he65
              · exact wt472 M hN he66 he65
              · exact wt473 M hN he66 he65
              · exact wt474 M hN he66 he65
              · exact wt553 M hN he66 he62
              · exact wt200 M hN he66 he65
              · exact wt196 M hN he66 he65
              · exact wt195 M hN he66 he65
              · exact wt477 M hN he66 he65
              · exact wt468 M hN he66 he59
            · exact wt194 M hN he65
            · exact wt175 M hN he65
            · exact wt559 M hN he62 he65
            · exact wt32 M hN he65
          · exact wt107 M hN he62
          · exact wt108 M hN he62
          · obtain ⟨e67, he67, hl67, hv67, hk67⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 7 [8, 19] 3 (hR 7 (by decide)) (by decide) (hC 7 (by decide))
            have c67 : ∀ x : ℕ, x < 21 → x ≠ 7 ∧ x ∉ [8, 19] → x ∈ [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] := by decide
            have m67 := c67 e67 hl67 ⟨hv67, hk67⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m67
            rcases m67 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt163 M hN he67 he62
            · exact wt266 M hN he67 he55
            · exact wt313 M hN he67 he62
            · exact wt238 M hN he67 he55
            · exact wt288 M hN he67 he62
            · exact wt289 M hN he67 he62
            · exact wt296 M hN he67 he62
            · exact wt315 M hN he67 he55
            · exact wt365 M hN he67 he55
            · exact wt316 M hN he67 he62
            · exact wt335 M hN he67 he55
            · exact wt353 M hN he67 he62
            · exact wt301 M hN he67 he62
            · exact wt303 M hN he67 he62
            · exact wt305 M hN he67 he62
            · exact wt306 M hN he67 he62
            · exact wt307 M hN he67 he62
            · exact wt166 M hN he67 he55
          · exact wt33 M hN he62
        · exact wt124 M hN he60
        · obtain ⟨e68, he68, hl68, hv68, hk68⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c68 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m68 := c68 e68 hl68 ⟨hv68, hk68⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m68
          rcases m68 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt619 M hN he68 he59
          · exact wt87 M hN he68
          · exact wt88 M hN he68
          · exact wt621 M hN he60 he68
          · exact wt92 M hN he68
          · obtain ⟨e69, he69, hl69, hv69, hk69⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 16 [6, 7] 3 (hR 16 (by decide)) (by decide) (hC 16 (by decide))
            have c69 : ∀ x : ℕ, x < 21 → x ≠ 16 ∧ x ∉ [6, 7] → x ∈ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
            have m69 := c69 e69 hl69 ⟨hv69, hk69⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m69
            rcases m69 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt94 M hN he68 he69
            · exact wt219 M hN he69 he59
            · exact wt372 M hN he68 he69
            · exact wt378 M hN he68 he69
            · exact wt379 M hN he68 he69
            · exact wt380 M hN he68 he69
            · exact wt366 M hN he69 he59
            · exact wt381 M hN he68 he69
            · exact wt382 M hN he68 he69
            · exact wt383 M hN he68 he69
            · exact wt496 M hN he69 he59
            · exact wt603 M hN he68 he69
            · exact wt394 M hN he68 he69
            · exact wt579 M hN he68 he69
            · exact wt396 M hN he69 he59
            · exact wt397 M hN he69 he59
            · exact wt554 M hN he68 he69
            · exact wt359 M hN he69 he59
          · exact wt95 M hN he68
          · exact wt96 M hN he68
          · exact wt97 M hN he68
          · exact wt98 M hN he68
          · exact wt99 M hN he68
          · exact wt256 M hN he60 he68
          · exact wt101 M hN he68
          · exact wt571 M hN he60 he68
          · exact wt107 M hN he68
          · exact wt108 M hN he68
          · obtain ⟨e70, he70, hl70, hv70, hk70⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 7 [8, 19] 3 (hR 7 (by decide)) (by decide) (hC 7 (by decide))
            have c70 : ∀ x : ℕ, x < 21 → x ≠ 7 ∧ x ∉ [8, 19] → x ∈ [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] := by decide
            have m70 := c70 e70 hl70 ⟨hv70, hk70⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m70
            rcases m70 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt163 M hN he70 he68
            · exact wt266 M hN he70 he55
            · exact wt313 M hN he70 he68
            · exact wt238 M hN he70 he55
            · exact wt288 M hN he70 he68
            · exact wt289 M hN he70 he68
            · exact wt296 M hN he70 he68
            · exact wt315 M hN he70 he55
            · exact wt365 M hN he70 he55
            · exact wt316 M hN he70 he68
            · exact wt335 M hN he70 he55
            · exact wt353 M hN he70 he68
            · exact wt301 M hN he70 he68
            · exact wt303 M hN he70 he68
            · exact wt305 M hN he70 he68
            · exact wt306 M hN he70 he68
            · exact wt307 M hN he70 he68
            · exact wt166 M hN he70 he55
          · exact wt33 M hN he68
        · exact wt122 M hN he60
        · exact wt121 M hN he60
        · exact wt120 M hN he60
        · exact wt119 M hN he60
        · exact wt118 M hN he60
        · obtain ⟨e71, he71, hl71, hv71, hk71⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c71 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m71 := c71 e71 hl71 ⟨hv71, hk71⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m71
          rcases m71 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt619 M hN he71 he59
          · exact wt87 M hN he71
          · exact wt88 M hN he71
          · exact wt622 M hN he60 he71
          · exact wt92 M hN he71
          · exact wt576 M hN he60 he71
          · exact wt95 M hN he71
          · exact wt96 M hN he71
          · exact wt97 M hN he71
          · exact wt98 M hN he71
          · exact wt99 M hN he71
          · exact wt325 M hN he60 he71
          · exact wt101 M hN he71
          · exact wt572 M hN he60 he71
          · exact wt107 M hN he71
          · exact wt108 M hN he71
          · exact wt623 M hN he60 he71
          · exact wt33 M hN he71
        · exact wt116 M hN he60
        · obtain ⟨e72, he72, hl72, hv72, hk72⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 5 [6, 16] 3 (hR 5 (by decide)) (by decide) (hC 5 (by decide))
          have c72 : ∀ x : ℕ, x < 21 → x ≠ 5 ∧ x ∉ [6, 16] → x ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
          have m72 := c72 e72 hl72 ⟨hv72, hk72⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m72
          rcases m72 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt624 M hN he72 he59
          · exact wt497 M hN he72 he59
          · exact wt452 M hN he60 he72
          · exact wt498 M hN he72 he59
          · exact wt451 M hN he60 he72
          · exact wt453 M hN he60 he72
          · exact wt457 M hN he72 he59
          · exact wt458 M hN he60 he72
          · exact wt459 M hN he60 he72
          · exact wt460 M hN he60 he72
          · exact wt461 M hN he60 he72
          · exact wt462 M hN he60 he72
          · exact wt463 M hN he60 he72
          · exact wt464 M hN he60 he72
          · exact wt465 M hN he60 he72
          · exact wt466 M hN he60 he72
          · exact wt467 M hN he60 he72
          · exact wt468 M hN he72 he59
        · exact wt114 M hN he60
        · exact wt113 M hN he60
        · obtain ⟨e73, he73, hl73, hv73, hk73⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c73 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m73 := c73 e73 hl73 ⟨hv73, hk73⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m73
          rcases m73 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt619 M hN he73 he59
          · exact wt87 M hN he73
          · exact wt88 M hN he73
          · exact wt625 M hN he60 he73
          · exact wt92 M hN he73
          · exact wt344 M hN he60 he73
          · exact wt95 M hN he73
          · exact wt96 M hN he73
          · exact wt97 M hN he73
          · exact wt98 M hN he73
          · exact wt99 M hN he73
          · exact wt345 M hN he60 he73
          · exact wt101 M hN he73
          · exact wt626 M hN he60 he73
          · exact wt107 M hN he73
          · exact wt108 M hN he73
          · obtain ⟨e74, he74, hl74, hv74, hk74⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 7 [8, 19] 3 (hR 7 (by decide)) (by decide) (hC 7 (by decide))
            have c74 : ∀ x : ℕ, x < 21 → x ≠ 7 ∧ x ∉ [8, 19] → x ∈ [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] := by decide
            have m74 := c74 e74 hl74 ⟨hv74, hk74⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m74
            rcases m74 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt163 M hN he74 he73
            · exact wt266 M hN he74 he55
            · exact wt313 M hN he74 he73
            · exact wt238 M hN he74 he55
            · exact wt288 M hN he74 he73
            · exact wt289 M hN he74 he73
            · exact wt296 M hN he74 he73
            · exact wt315 M hN he74 he55
            · exact wt365 M hN he74 he55
            · exact wt316 M hN he74 he73
            · exact wt335 M hN he74 he55
            · exact wt353 M hN he74 he73
            · exact wt301 M hN he74 he73
            · exact wt303 M hN he74 he73
            · exact wt305 M hN he74 he73
            · exact wt306 M hN he74 he73
            · exact wt307 M hN he74 he73
            · exact wt166 M hN he74 he55
          · exact wt33 M hN he73
        · exact wt31 M hN he60
      · exact wt400 M hN he55 he59
      · exact wt627 M hN he1 he59
      · exact wt427 M hN he55 he59
      · exact wt428 M hN he55 he59
      · exact wt429 M hN he55 he59
      · exact wt430 M hN he55 he59
      · exact wt431 M hN he55 he59
      · exact wt432 M hN he55 he59
      · exact wt433 M hN he55 he59
      · obtain ⟨e75, he75, hl75, hv75, hk75⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 4 [5, 15] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
        have c75 : ∀ x : ℕ, x < 21 → x ≠ 4 ∧ x ∉ [5, 15] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20] := by decide
        have m75 := c75 e75 hl75 ⟨hv75, hk75⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m75
        rcases m75 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt4 M hN he75
        · obtain ⟨e76, he76, hl76, hv76, hk76⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
          have c76 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
          have m76 := c76 e76 hl76 ⟨hv76, hk76⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m76
          rcases m76 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt1 M hN he76
          · exact wt30 M hN he75 he76
          · exact wt13 M hN he76
          · exact wt14 M hN he75 he76
          · exact wt15 M hN he76
          · exact wt597 M hN he75 he76
          · exact wt17 M hN he76
          · exact wt18 M hN he76
          · exact wt19 M hN he76
          · exact wt20 M hN he76
          · exact wt21 M hN he76
          · exact wt22 M hN he76
          · exact wt23 M hN he75 he76
          · exact wt24 M hN he76
          · exact wt598 M hN he75 he76
          · exact wt26 M hN he76
          · exact wt27 M hN he76
          · exact wt291 M hN he75 he76
        · exact wt82 M hN he75
        · obtain ⟨e77, he77, hl77, hv77, hk77⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c77 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m77 := c77 e77 hl77 ⟨hv77, hk77⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m77
          rcases m77 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt628 M hN he77 he59
          · exact wt87 M hN he77
          · exact wt88 M hN he77
          · exact wt600 M hN he75 he77
          · exact wt92 M hN he77
          · exact wt495 M hN he75 he77
          · exact wt95 M hN he77
          · exact wt96 M hN he77
          · exact wt97 M hN he77
          · exact wt98 M hN he77
          · exact wt99 M hN he77
          · exact wt320 M hN he75 he77
          · exact wt101 M hN he77
          · exact wt105 M hN he75 he77
          · exact wt107 M hN he77
          · exact wt108 M hN he77
          · exact wt601 M hN he75 he77
          · exact wt33 M hN he77
        · obtain ⟨e78, he78, hl78, hv78, hk78⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c78 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m78 := c78 e78 hl78 ⟨hv78, hk78⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m78
          rcases m78 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt628 M hN he78 he59
          · exact wt87 M hN he78
          · exact wt88 M hN he78
          · obtain ⟨e79, he79, hl79, hv79, hk79⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c79 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m79 := c79 e79 hl79 ⟨hv79, hk79⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m79
            rcases m79 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt91 M hN he78 he79
            · exact wt162 M hN he79
            · exact wt373 M hN he78 he79
            · exact wt232 M hN he79
            · exact wt233 M hN he79
            · exact wt446 M hN he78 he79
            · exact wt240 M hN he79
            · exact wt277 M hN he79
            · exact wt276 M hN he79
            · exact wt275 M hN he79
            · exact wt263 M hN he79
            · exact wt507 M hN he78 he79
            · exact wt258 M hN he79
            · exact wt448 M hN he78 he79
            · exact wt194 M hN he79
            · exact wt175 M hN he79
            · exact wt450 M hN he78 he79
            · exact wt32 M hN he79
          · exact wt92 M hN he78
          · obtain ⟨e80, he80, hl80, hv80, hk80⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 16 [6, 7] 3 (hR 16 (by decide)) (by decide) (hC 16 (by decide))
            have c80 : ∀ x : ℕ, x < 21 → x ≠ 16 ∧ x ∉ [6, 7] → x ∈ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
            have m80 := c80 e80 hl80 ⟨hv80, hk80⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m80
            rcases m80 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt94 M hN he78 he80
            · exact wt521 M hN he80 he59
            · exact wt372 M hN he78 he80
            · exact wt378 M hN he78 he80
            · exact wt379 M hN he78 he80
            · exact wt380 M hN he78 he80
            · exact wt434 M hN he80 he59
            · exact wt381 M hN he78 he80
            · exact wt382 M hN he78 he80
            · exact wt383 M hN he78 he80
            · exact wt518 M hN he80 he59
            · exact wt603 M hN he78 he80
            · exact wt394 M hN he78 he80
            · exact wt579 M hN he78 he80
            · exact wt435 M hN he80 he59
            · exact wt436 M hN he80 he59
            · exact wt554 M hN he78 he80
            · exact wt444 M hN he80 he59
          · exact wt95 M hN he78
          · exact wt96 M hN he78
          · exact wt97 M hN he78
          · exact wt98 M hN he78
          · exact wt99 M hN he78
          · obtain ⟨e81, he81, hl81, hv81, hk81⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
            have c81 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m81 := c81 e81 hl81 ⟨hv81, hk81⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m81
            rcases m81 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt321 M hN he81 he78
            · exact wt90 M hN he81
            · exact wt322 M hN he81 he78
            · exact wt242 M hN he81 he78
            · exact wt124 M hN he81
            · exact wt256 M hN he81 he78
            · exact wt122 M hN he81
            · exact wt121 M hN he81
            · exact wt120 M hN he81
            · exact wt119 M hN he81
            · exact wt118 M hN he81
            · exact wt325 M hN he81 he78
            · exact wt116 M hN he81
            · exact wt493 M hN he81 he78
            · exact wt114 M hN he81
            · exact wt113 M hN he81
            · exact wt345 M hN he81 he78
            · exact wt31 M hN he81
          · exact wt101 M hN he78
          · obtain ⟨e82, he82, hl82, hv82, hk82⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c82 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m82 := c82 e82 hl82 ⟨hv82, hk82⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m82
            rcases m82 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt106 M hN he78 he82
            · exact wt162 M hN he82
            · exact wt375 M hN he78 he82
            · exact wt232 M hN he82
            · exact wt233 M hN he82
            · exact wt447 M hN he78 he82
            · exact wt240 M hN he82
            · exact wt277 M hN he82
            · exact wt276 M hN he82
            · exact wt275 M hN he82
            · exact wt263 M hN he82
            · exact wt564 M hN he78 he82
            · exact wt258 M hN he82
            · obtain ⟨e83, he83, hl83, hv83, hk83⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 5 [6, 16] 3 (hR 5 (by decide)) (by decide) (hC 5 (by decide))
              have c83 : ∀ x : ℕ, x < 21 → x ≠ 5 ∧ x ∉ [6, 16] → x ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
              have m83 := c83 e83 hl83 ⟨hv83, hk83⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m83
              rcases m83 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt102 M hN he83 he78
              · exact wt629 M hN he83 he59
              · exact wt257 M hN he83 he82
              · exact wt557 M hN he83 he78
              · exact wt469 M hN he83 he82
              · exact wt374 M hN he83 he78
              · exact wt481 M hN he83 he59
              · exact wt470 M hN he83 he82
              · exact wt471 M hN he83 he82
              · exact wt472 M hN he83 he82
              · exact wt473 M hN he83 he82
              · exact wt474 M hN he83 he82
              · exact wt553 M hN he83 he78
              · exact wt200 M hN he83 he82
              · exact wt196 M hN he83 he82
              · exact wt195 M hN he83 he82
              · exact wt477 M hN he83 he82
              · exact wt574 M hN he83 he59
            · exact wt194 M hN he82
            · exact wt175 M hN he82
            · exact wt559 M hN he78 he82
            · exact wt32 M hN he82
          · exact wt107 M hN he78
          · exact wt108 M hN he78
          · obtain ⟨e84, he84, hl84, hv84, hk84⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 7 [8, 19] 3 (hR 7 (by decide)) (by decide) (hC 7 (by decide))
            have c84 : ∀ x : ℕ, x < 21 → x ≠ 7 ∧ x ∉ [8, 19] → x ∈ [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] := by decide
            have m84 := c84 e84 hl84 ⟨hv84, hk84⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m84
            rcases m84 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt163 M hN he84 he78
            · exact wt266 M hN he84 he55
            · exact wt313 M hN he84 he78
            · exact wt238 M hN he84 he55
            · exact wt288 M hN he84 he78
            · exact wt289 M hN he84 he78
            · exact wt296 M hN he84 he78
            · exact wt315 M hN he84 he55
            · exact wt365 M hN he84 he55
            · exact wt316 M hN he84 he78
            · exact wt335 M hN he84 he55
            · exact wt353 M hN he84 he78
            · exact wt301 M hN he84 he78
            · exact wt303 M hN he84 he78
            · exact wt305 M hN he84 he78
            · exact wt306 M hN he84 he78
            · exact wt307 M hN he84 he78
            · exact wt166 M hN he84 he55
          · exact wt33 M hN he78
        · exact wt141 M hN he75
        · obtain ⟨e85, he85, hl85, hv85, hk85⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
          have c85 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
          have m85 := c85 e85 hl85 ⟨hv85, hk85⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m85
          rcases m85 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt628 M hN he85 he59
          · exact wt87 M hN he85
          · exact wt88 M hN he85
          · obtain ⟨e86, he86, hl86, hv86, hk86⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c86 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m86 := c86 e86 hl86 ⟨hv86, hk86⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m86
            rcases m86 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt91 M hN he85 he86
            · exact wt162 M hN he86
            · exact wt373 M hN he85 he86
            · exact wt232 M hN he86
            · exact wt233 M hN he86
            · exact wt446 M hN he85 he86
            · exact wt240 M hN he86
            · exact wt277 M hN he86
            · exact wt276 M hN he86
            · exact wt275 M hN he86
            · exact wt263 M hN he86
            · exact wt507 M hN he85 he86
            · exact wt258 M hN he86
            · exact wt448 M hN he85 he86
            · exact wt194 M hN he86
            · exact wt175 M hN he86
            · exact wt450 M hN he85 he86
            · exact wt32 M hN he86
          · exact wt92 M hN he85
          · obtain ⟨e87, he87, hl87, hv87, hk87⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 16 [6, 7] 3 (hR 16 (by decide)) (by decide) (hC 16 (by decide))
            have c87 : ∀ x : ℕ, x < 21 → x ≠ 16 ∧ x ∉ [6, 7] → x ∈ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
            have m87 := c87 e87 hl87 ⟨hv87, hk87⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m87
            rcases m87 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt94 M hN he85 he87
            · exact wt521 M hN he87 he59
            · exact wt372 M hN he85 he87
            · exact wt378 M hN he85 he87
            · exact wt379 M hN he85 he87
            · exact wt380 M hN he85 he87
            · exact wt434 M hN he87 he59
            · exact wt381 M hN he85 he87
            · exact wt382 M hN he85 he87
            · exact wt383 M hN he85 he87
            · exact wt518 M hN he87 he59
            · exact wt603 M hN he85 he87
            · exact wt394 M hN he85 he87
            · exact wt579 M hN he85 he87
            · exact wt435 M hN he87 he59
            · exact wt436 M hN he87 he59
            · exact wt554 M hN he85 he87
            · exact wt444 M hN he87 he59
          · exact wt95 M hN he85
          · exact wt96 M hN he85
          · exact wt97 M hN he85
          · exact wt98 M hN he85
          · exact wt99 M hN he85
          · obtain ⟨e88, he88, hl88, hv88, hk88⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
            have c88 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m88 := c88 e88 hl88 ⟨hv88, hk88⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m88
            rcases m88 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt321 M hN he88 he85
            · exact wt90 M hN he88
            · exact wt322 M hN he88 he85
            · exact wt242 M hN he88 he85
            · exact wt124 M hN he88
            · exact wt256 M hN he88 he85
            · exact wt122 M hN he88
            · exact wt121 M hN he88
            · exact wt120 M hN he88
            · exact wt119 M hN he88
            · exact wt118 M hN he88
            · exact wt325 M hN he88 he85
            · exact wt116 M hN he88
            · exact wt493 M hN he88 he85
            · exact wt114 M hN he88
            · exact wt113 M hN he88
            · exact wt345 M hN he88 he85
            · exact wt31 M hN he88
          · exact wt101 M hN he85
          · obtain ⟨e89, he89, hl89, hv89, hk89⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 14 [4, 5] 3 (hR 14 (by decide)) (by decide) (hC 14 (by decide))
            have c89 : ∀ x : ℕ, x < 21 → x ≠ 14 ∧ x ∉ [4, 5] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
            have m89 := c89 e89 hl89 ⟨hv89, hk89⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m89
            rcases m89 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt106 M hN he85 he89
            · exact wt162 M hN he89
            · exact wt375 M hN he85 he89
            · exact wt232 M hN he89
            · exact wt233 M hN he89
            · exact wt447 M hN he85 he89
            · exact wt240 M hN he89
            · exact wt277 M hN he89
            · exact wt276 M hN he89
            · exact wt275 M hN he89
            · exact wt263 M hN he89
            · exact wt564 M hN he85 he89
            · exact wt258 M hN he89
            · obtain ⟨e90, he90, hl90, hv90, hk90⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 5 [6, 16] 3 (hR 5 (by decide)) (by decide) (hC 5 (by decide))
              have c90 : ∀ x : ℕ, x < 21 → x ≠ 5 ∧ x ∉ [6, 16] → x ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] := by decide
              have m90 := c90 e90 hl90 ⟨hv90, hk90⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m90
              rcases m90 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact wt102 M hN he90 he85
              · exact wt629 M hN he90 he59
              · exact wt257 M hN he90 he89
              · exact wt557 M hN he90 he85
              · exact wt469 M hN he90 he89
              · exact wt374 M hN he90 he85
              · exact wt481 M hN he90 he59
              · exact wt470 M hN he90 he89
              · exact wt471 M hN he90 he89
              · exact wt472 M hN he90 he89
              · exact wt473 M hN he90 he89
              · exact wt474 M hN he90 he89
              · exact wt553 M hN he90 he85
              · exact wt200 M hN he90 he89
              · exact wt196 M hN he90 he89
              · exact wt195 M hN he90 he89
              · exact wt477 M hN he90 he89
              · exact wt574 M hN he90 he59
            · exact wt194 M hN he89
            · exact wt175 M hN he89
            · exact wt559 M hN he85 he89
            · exact wt32 M hN he89
          · exact wt107 M hN he85
          · exact wt108 M hN he85
          · obtain ⟨e91, he91, hl91, hv91, hk91⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 7 [8, 19] 3 (hR 7 (by decide)) (by decide) (hC 7 (by decide))
            have c91 : ∀ x : ℕ, x < 21 → x ≠ 7 ∧ x ∉ [8, 19] → x ∈ [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] := by decide
            have m91 := c91 e91 hl91 ⟨hv91, hk91⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m91
            rcases m91 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt163 M hN he91 he85
            · exact wt266 M hN he91 he55
            · exact wt313 M hN he91 he85
            · exact wt238 M hN he91 he55
            · exact wt288 M hN he91 he85
            · exact wt289 M hN he91 he85
            · exact wt296 M hN he91 he85
            · exact wt315 M hN he91 he55
            · exact wt365 M hN he91 he55
            · exact wt316 M hN he91 he85
            · exact wt335 M hN he91 he55
            · exact wt353 M hN he91 he85
            · exact wt301 M hN he91 he85
            · exact wt303 M hN he91 he85
            · exact wt305 M hN he91 he85
            · exact wt306 M hN he91 he85
            · exact wt307 M hN he91 he85
            · exact wt166 M hN he91 he55
          · exact wt33 M hN he85
        · exact wt139 M hN he75
        · exact wt138 M hN he75
        · exact wt137 M hN he75
        · exact wt136 M hN he75
        · exact wt135 M hN he75
        · obtain ⟨e92, he92, hl92, hv92, hk92⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
          have c92 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
          have m92 := c92 e92 hl92 ⟨hv92, hk92⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m92
          rcases m92 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt630 M hN he92 he59
          · exact wt90 M hN he92
          · exact wt631 M hN he92 he59
          · exact wt130 M hN he92 he75
          · exact wt124 M hN he92
          · exact wt161 M hN he92 he75
          · exact wt122 M hN he92
          · exact wt121 M hN he92
          · exact wt120 M hN he92
          · exact wt119 M hN he92
          · exact wt118 M hN he92
          · obtain ⟨e93, he93, hl93, hv93, hk93⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
            have c93 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
            have m93 := c93 e93 hl93 ⟨hv93, hk93⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m93
            rcases m93 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact wt628 M hN he93 he59
            · exact wt87 M hN he93
            · exact wt88 M hN he93
            · exact wt622 M hN he92 he93
            · exact wt92 M hN he93
            · exact wt576 M hN he92 he93
            · exact wt95 M hN he93
            · exact wt96 M hN he93
            · exact wt97 M hN he93
            · exact wt98 M hN he93
            · exact wt99 M hN he93
            · exact wt325 M hN he92 he93
            · exact wt101 M hN he93
            · exact wt572 M hN he92 he93
            · exact wt107 M hN he93
            · exact wt108 M hN he93
            · exact wt623 M hN he92 he93
            · exact wt33 M hN he93
          · exact wt116 M hN he92
          · exact wt160 M hN he92 he75
          · exact wt114 M hN he92
          · exact wt113 M hN he92
          · exact wt159 M hN he92 he75
          · exact wt31 M hN he92
        · exact wt129 M hN he75
        · exact wt128 M hN he75
        · exact wt127 M hN he75
        · exact wt126 M hN he75
        · obtain ⟨e94, he94, hl94, hv94, hk94⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 8 [0, 20] 3 (hR 8 (by decide)) (by decide) (hC 8 (by decide))
          have c94 : ∀ x : ℕ, x < 21 → x ≠ 8 ∧ x ∉ [0, 20] → x ∈ [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
          have m94 := c94 e94 hl94 ⟨hv94, hk94⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m94
          rcases m94 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact wt158 M hN he75 he94
          · exact wt80 M hN he94
          · exact wt607 M hN he75 he94
          · exact wt50 M hN he94
          · exact wt152 M hN he75 he94
          · exact wt48 M hN he94
          · exact wt608 M hN he75 he94
          · exact wt46 M hN he94
          · exact wt45 M hN he94
          · exact wt44 M hN he94
          · exact wt43 M hN he94
          · exact wt42 M hN he94
          · exact wt125 M hN he75 he94
          · exact wt40 M hN he94
          · exact wt202 M hN he75 he94
          · exact wt38 M hN he94
          · exact wt37 M hN he94
          · exact wt609 M hN he75 he94
      · exact wt437 M hN he55 he59
      · exact wt632 M hN he1 he59
      · exact wt441 M hN he55 he59
      · exact wt442 M hN he55 he59
      · exact wt421 M hN he55 he59
      · exact wt314 M hN he55 he59
    · exact wt61 M hN he55
    · exact wt60 M hN he55
    · exact wt59 M hN he55
    · exact wt58 M hN he55
    · exact wt57 M hN he55
    · obtain ⟨e95, he95, hl95, hv95, hk95⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 12 [2, 3] 3 (hR 12 (by decide)) (by decide) (hC 12 (by decide))
      have c95 : ∀ x : ℕ, x < 21 → x ≠ 12 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
      have m95 := c95 e95 hl95 ⟨hv95, hk95⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m95
      rcases m95 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨e96, he96, hl96, hv96, hk96⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 20 [0, 1] 3 (hR 20 (by decide)) (by decide) (hC 20 (by decide))
        have c96 : ∀ x : ℕ, x < 21 → x ≠ 20 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
        have m96 := c96 e96 hl96 ⟨hv96, hk96⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m96
        rcases m96 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt1 M hN he96
        · exact wt86 M hN he95 he96
        · exact wt13 M hN he96
        · exact wt419 M hN he55 he96
        · exact wt15 M hN he96
        · exact wt370 M hN he95 he96
        · exact wt17 M hN he96
        · exact wt18 M hN he96
        · exact wt19 M hN he96
        · exact wt20 M hN he96
        · exact wt21 M hN he96
        · exact wt22 M hN he96
        · exact wt490 M hN he95 he96
        · exact wt24 M hN he96
        · exact wt570 M hN he95 he96
        · exact wt26 M hN he96
        · exact wt27 M hN he96
        · exact wt514 M hN he95 he96
      · exact wt87 M hN he95
      · exact wt88 M hN he95
      · exact wt618 M hN he95 he55
      · exact wt92 M hN he95
      · exact wt355 M hN he95 he55
      · exact wt95 M hN he95
      · exact wt96 M hN he95
      · exact wt97 M hN he95
      · exact wt98 M hN he95
      · exact wt99 M hN he95
      · obtain ⟨e97, he97, hl97, hv97, hk97⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 3 [4, 14] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
        have c97 : ∀ x : ℕ, x < 21 → x ≠ 3 ∧ x ∉ [4, 14] → x ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20] := by decide
        have m97 := c97 e97 hl97 ⟨hv97, hk97⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m97
        rcases m97 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wt321 M hN he97 he95
        · exact wt90 M hN he97
        · exact wt322 M hN he97 he95
        · exact wt242 M hN he97 he95
        · exact wt124 M hN he97
        · exact wt256 M hN he97 he95
        · exact wt122 M hN he97
        · exact wt121 M hN he97
        · exact wt120 M hN he97
        · exact wt119 M hN he97
        · exact wt118 M hN he97
        · exact wt325 M hN he97 he95
        · exact wt116 M hN he97
        · exact wt326 M hN he97 he55
        · exact wt114 M hN he97
        · exact wt113 M hN he97
        · exact wt56 M hN he97 he55
        · exact wt31 M hN he97
      · exact wt101 M hN he95
      · exact wt418 M hN he95 he55
      · exact wt107 M hN he95
      · exact wt108 M hN he95
      · exact wt310 M hN he95 he55
      · exact wt33 M hN he95
    · exact wt55 M hN he55
    · exact wt54 M hN he55
    · exact wt53 M hN he55
    · exact wt52 M hN he55
    · obtain ⟨e98, he98, hl98, hv98, hk98⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 8 [0, 20] 3 (hR 8 (by decide)) (by decide) (hC 8 (by decide))
      have c98 : ∀ x : ℕ, x < 21 → x ≠ 8 ∧ x ∉ [0, 20] → x ∈ [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
      have m98 := c98 e98 hl98 ⟨hv98, hk98⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m98
      rcases m98 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wt193 M hN he98 he55
      · exact wt80 M hN he98
      · exact wt51 M hN he98 he55
      · exact wt50 M hN he98
      · exact wt186 M hN he98 he55
      · exact wt48 M hN he98
      · exact wt405 M hN he98 he55
      · exact wt46 M hN he98
      · exact wt45 M hN he98
      · exact wt44 M hN he98
      · exact wt43 M hN he98
      · exact wt42 M hN he98
      · exact wt144 M hN he98 he55
      · exact wt40 M hN he98
      · exact wt241 M hN he98 he55
      · exact wt38 M hN he98
      · exact wt37 M hN he98
      · exact wt352 M hN he98 he55
  · exact wt228 M hN he1
  · exact wt230 M hN he1
  · exact wt235 M hN he1
  · exact wt251 M hN he1
  · exact wt224 M hN he1
  · obtain ⟨e99, he99, hl99, hv99, hk99⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 4 [5, 15] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
    have c99 : ∀ x : ℕ, x < 21 → x ≠ 4 ∧ x ∉ [5, 15] → x ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20] := by decide
    have m99 := c99 e99 hl99 ⟨hv99, hk99⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m99
    rcases m99 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wt4 M hN he99
    · exact wt183 M hN he99 he1
    · exact wt82 M hN he99
    · exact wt633 M hN he99 he1
    · exact wt634 M hN he99 he1
    · exact wt141 M hN he99
    · exact wt330 M hN he99 he1
    · exact wt139 M hN he99
    · exact wt138 M hN he99
    · exact wt137 M hN he99
    · exact wt136 M hN he99
    · exact wt135 M hN he99
    · exact wt635 M hN he99 he1
    · exact wt129 M hN he99
    · exact wt128 M hN he99
    · exact wt127 M hN he99
    · exact wt126 M hN he99
    · exact wt636 M hN he99 he1
  · exact wt73 M hN he1
  · exact wt72 M hN he1
  · exact wt71 M hN he1
  · exact wt70 M hN he1
  · obtain ⟨e100, he100, hl100, hv100, hk100⟩ := PEqualNP.Outside.L_lib_29418.extra _ 21 8 [0, 20] 3 (hR 8 (by decide)) (by decide) (hC 8 (by decide))
    have c100 : ∀ x : ℕ, x < 21 → x ≠ 8 ∧ x ∉ [0, 20] → x ∈ [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by decide
    have m100 := c100 e100 hl100 ⟨hv100, hk100⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m100
    rcases m100 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wt505 M hN he100 he1
    · exact wt80 M hN he100
    · exact wt69 M hN he100 he1
    · exact wt50 M hN he100
    · exact wt637 M hN he100 he1
    · exact wt48 M hN he100
    · exact wt638 M hN he100 he1
    · exact wt46 M hN he100
    · exact wt45 M hN he100
    · exact wt44 M hN he100
    · exact wt43 M hN he100
    · exact wt42 M hN he100
    · exact wt639 M hN he100 he1
    · exact wt40 M hN he100
    · exact wt640 M hN he100 he1
    · exact wt38 M hN he100
    · exact wt37 M hN he100
    · exact wt641 M hN he100 he1
