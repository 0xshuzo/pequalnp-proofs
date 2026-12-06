import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29004

private def baseN : List (List ℕ) :=
  [[4, 7], [8, 9], [0, 3], [5, 6], [1, 2], [0, 4, 6], [0, 4], [1, 4], [2, 3, 9], [2, 3]]

private def checkCert (extra : List (ℕ × ℕ)) (A B f g : List ℕ) : Bool :=
  (3 ∈ A) && (4 ∈ B) &&
  A.all (fun u => !(u ∈ B)) &&
  A.all (fun u =>
    let w := f.getD u 0
    decide (u < 10) && (w ∈ A) && ((w ∈ baseN.getD u []) || ((u, w) ∈ extra))) &&
  B.all (fun u =>
    let w := g.getD u 0
    decide (u < 10) && (w ∈ B) && ((w ∈ baseN.getD u []) || ((u, w) ∈ extra)))

private lemma extra_nil {M : List (List ℕ)} :
    ∀ e ∈ ([] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 [] := by
  intro e he; simp at he

private lemma extra_cons {M : List (List ℕ)} {v w : ℕ} {es : List (ℕ × ℕ)}
    (h : w ∈ M.getD v []) (hes : ∀ e ∈ es, e.2 ∈ M.getD e.1 []) :
    ∀ e ∈ (v, w) :: es, e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he'
  · exact h
  · exact hes e he'

private lemma walks_of_cert {M : List (List ℕ)}
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (extra : List (ℕ × ℕ)) (A B f g : List ℕ)
    (hcert : checkCert extra A B f g = true)
    (hextra : ∀ e ∈ extra, e.2 ∈ M.getD e.1 []) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [checkCert, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true] at hcert
  obtain ⟨⟨⟨⟨h3A, h4B⟩, hdisj⟩, hAstep⟩, hBstep⟩ := hcert
  let p : ℕ → ℕ := fun i => (fun u => f.getD u 0)^[i] 3
  let q : ℕ → ℕ := fun i => (fun u => g.getD u 0)^[i] 4
  have hpA : ∀ i, p i ∈ A := by
    intro i
    induction i with
    | zero => exact h3A
    | succ i ih =>
      simp only [p, Function.iterate_succ_apply']
      exact (hAstep (p i) ih).1.2
  have hqB : ∀ i, q i ∈ B := by
    intro i
    induction i with
    | zero => exact h4B
    | succ i ih =>
      simp only [q, Function.iterate_succ_apply']
      exact (hBstep (q i) ih).1.2
  refine ⟨p, q, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j heq => ?_⟩
  · simp only [p, Function.iterate_succ_apply']
    obtain ⟨⟨hlt, _⟩, hmem⟩ := hAstep (p i) (hpA i)
    rcases hmem with hbase | hex
    · exact (hM (p i) hlt).1 _ hbase
    · exact hextra (p i, f.getD (p i) 0) hex
  · simp only [q, Function.iterate_succ_apply']
    obtain ⟨⟨hlt, _⟩, hmem⟩ := hBstep (q i) (hqB i)
    rcases hmem with hbase | hex
    · exact (hM (q i) hlt).1 _ hbase
    · exact hextra (q i, g.getD (q i) 0) hex
  · exact hdisj (p i) (hpA i) (heq ▸ hqB j)

private lemma exists_new_arc {M : List (List ℕ)}
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (v a b : ℕ) (hv : v < 10) (_hab : baseN.getD v [] = [a, b]) :
    ∃ w ∈ M.getD v [], w < 10 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
  have hcard := (hM v hv).2.2
  have hsub : ¬ ((M.getD v []).toFinset ⊆ ({a, b} : Finset ℕ)) := by
    intro hs
    have hle : (M.getD v []).toFinset.card ≤ ({a, b} : Finset ℕ).card := Finset.card_le_card hs
    have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  rw [Finset.not_subset] at hsub
  obtain ⟨w, hw1, hw2⟩ := hsub
  have hwM : w ∈ M.getD v [] := List.mem_toFinset.mp hw1
  obtain ⟨hwlt, hwne⟩ := (hM v hv).2.1 w hwM
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw2
  exact ⟨w, hwM, hwlt, hwne, hw2.1, hw2.2⟩

lemma main (M : List (List ℕ)) (_hLen : M.length = 10)
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w6, hw6_mem, hw6_lt, hw6_ne, hw6_a, hw6_b⟩ := exists_new_arc hM 6 0 4 (by decide) (by decide)
  interval_cases w6
  · exact absurd rfl hw6_a
  · have h6_1 : 1 ∈ M.getD 6 [] := hw6_mem
    exact walks_of_cert hM [(6, 1)] [1, 3, 6, 8] [0, 2, 4] [0, 8, 0, 6, 0, 0, 1, 0, 3, 0] [4, 0, 0, 0, 2, 0, 0, 0, 0, 0] (by decide) (extra_cons h6_1 extra_nil)
  · have h6_2 : 2 ∈ M.getD 6 [] := hw6_mem
    obtain ⟨w9, hw9_mem, hw9_lt, hw9_ne, hw9_a, hw9_b⟩ := exists_new_arc hM 9 2 3 (by decide) (by decide)
    interval_cases w9
    · have h9_0 : 0 ∈ M.getD 9 [] := hw9_mem
      exact walks_of_cert hM [(6, 2), (9, 0)] [2, 3, 6] [0, 1, 4, 9] [0, 0, 3, 6, 0, 0, 2, 0, 0, 0] [4, 9, 0, 0, 1, 0, 0, 0, 0, 0] (by decide) (extra_cons h6_2 (extra_cons h9_0 extra_nil))
    · have h9_1 : 1 ∈ M.getD 9 [] := hw9_mem
      exact walks_of_cert hM [(6, 2), (9, 1)] [2, 3, 6] [1, 4, 9] [0, 0, 3, 6, 0, 0, 2, 0, 0, 0] [0, 9, 0, 0, 1, 0, 0, 0, 0, 1] (by decide) (extra_cons h6_2 (extra_cons h9_1 extra_nil))
    · exact absurd rfl hw9_a
    · exact absurd rfl hw9_b
    · have h9_4 : 4 ∈ M.getD 9 [] := hw9_mem
      exact walks_of_cert hM [(6, 2), (9, 4)] [2, 3, 6] [1, 4, 9] [0, 0, 3, 6, 0, 0, 2, 0, 0, 0] [0, 9, 0, 0, 1, 0, 0, 0, 0, 4] (by decide) (extra_cons h6_2 (extra_cons h9_4 extra_nil))
    · have h9_5 : 5 ∈ M.getD 9 [] := hw9_mem
      exact walks_of_cert hM [(6, 2), (9, 5)] [2, 3, 6] [1, 4, 5, 9] [0, 0, 3, 6, 0, 0, 2, 0, 0, 0] [0, 9, 0, 0, 1, 4, 0, 0, 0, 5] (by decide) (extra_cons h6_2 (extra_cons h9_5 extra_nil))
    · have h9_6 : 6 ∈ M.getD 9 [] := hw9_mem
      obtain ⟨w2, hw2_mem, hw2_lt, hw2_ne, hw2_a, hw2_b⟩ := exists_new_arc hM 2 0 3 (by decide) (by decide)
      interval_cases w2
      · exact absurd rfl hw2_a
      · have h2_1 : 1 ∈ M.getD 2 [] := hw2_mem
        obtain ⟨w7, hw7_mem, hw7_lt, hw7_ne, hw7_a, hw7_b⟩ := exists_new_arc hM 7 1 4 (by decide) (by decide)
        interval_cases w7
        · have h7_0 : 0 ∈ M.getD 7 [] := hw7_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 1), (7, 0)] [0, 3, 5, 7] [1, 2, 4, 8] [7, 0, 0, 5, 0, 0, 0, 0, 0, 0] [0, 8, 1, 0, 1, 0, 0, 0, 2, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_1 (extra_cons h7_0 extra_nil))))
        · exact absurd rfl hw7_a
        · have h7_2 : 2 ∈ M.getD 7 [] := hw7_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 1), (7, 2)] [0, 2, 3, 5, 7] [1, 4, 6, 9] [7, 0, 0, 5, 0, 0, 0, 2, 0, 0] [0, 9, 0, 0, 1, 0, 4, 0, 0, 6] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_1 (extra_cons h7_2 extra_nil))))
        · have h7_3 : 3 ∈ M.getD 7 [] := hw7_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 1), (7, 3)] [0, 3, 5, 7] [1, 2, 4, 8] [7, 0, 0, 5, 0, 0, 0, 3, 0, 0] [0, 8, 1, 0, 1, 0, 0, 0, 2, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_1 (extra_cons h7_3 extra_nil))))
        · exact absurd rfl hw7_b
        · have h7_5 : 5 ∈ M.getD 7 [] := hw7_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 1), (7, 5)] [0, 3, 5, 7] [1, 2, 4, 8] [7, 0, 0, 5, 0, 0, 0, 5, 0, 0] [0, 8, 1, 0, 1, 0, 0, 0, 2, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_1 (extra_cons h7_5 extra_nil))))
        · have h7_6 : 6 ∈ M.getD 7 [] := hw7_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 1), (7, 6)] [0, 3, 6, 7] [1, 2, 4, 8] [7, 0, 0, 6, 0, 0, 0, 6, 0, 0] [0, 8, 1, 0, 1, 0, 0, 0, 2, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_1 (extra_cons h7_6 extra_nil))))
        · exact absurd rfl hw7_ne
        · have h7_8 : 8 ∈ M.getD 7 [] := hw7_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 1), (7, 8)] [0, 3, 5, 7, 8] [1, 2, 4, 9] [7, 0, 0, 5, 0, 0, 0, 8, 3, 0] [0, 9, 1, 0, 1, 0, 0, 0, 0, 2] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_1 (extra_cons h7_8 extra_nil))))
        · have h7_9 : 9 ∈ M.getD 7 [] := hw7_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 1), (7, 9)] [0, 3, 5, 7, 9] [1, 2, 4, 8] [7, 0, 0, 5, 0, 0, 0, 9, 0, 3] [0, 8, 1, 0, 1, 0, 0, 0, 2, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_1 (extra_cons h7_9 extra_nil))))
      · exact absurd rfl hw2_ne
      · exact absurd rfl hw2_b
      · have h2_4 : 4 ∈ M.getD 2 [] := hw2_mem
        exact walks_of_cert hM [(6, 2), (9, 6), (2, 4)] [0, 1, 3, 5, 7, 8] [2, 4] [7, 8, 0, 5, 0, 0, 0, 1, 3, 0] [0, 0, 4, 0, 2, 0, 0, 0, 0, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_4 extra_nil)))
      · have h2_5 : 5 ∈ M.getD 2 [] := hw2_mem
        exact walks_of_cert hM [(6, 2), (9, 6), (2, 5)] [0, 1, 3, 6, 7, 8] [2, 4, 5] [7, 8, 0, 6, 0, 0, 0, 1, 3, 0] [0, 0, 5, 0, 2, 4, 0, 0, 0, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_5 extra_nil)))
      · have h2_6 : 6 ∈ M.getD 2 [] := hw2_mem
        exact walks_of_cert hM [(6, 2), (9, 6), (2, 6)] [0, 1, 3, 5, 7, 8] [2, 4, 6] [7, 8, 0, 5, 0, 0, 0, 1, 3, 0] [0, 0, 6, 0, 2, 0, 4, 0, 0, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_6 extra_nil)))
      · have h2_7 : 7 ∈ M.getD 2 [] := hw2_mem
        obtain ⟨w0, hw0_mem, hw0_lt, hw0_ne, hw0_a, hw0_b⟩ := exists_new_arc hM 0 4 7 (by decide) (by decide)
        interval_cases w0
        · exact absurd rfl hw0_ne
        · have h0_1 : 1 ∈ M.getD 0 [] := hw0_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 7), (0, 1)] [0, 1, 3, 5, 8] [2, 4, 7] [1, 8, 0, 5, 0, 0, 0, 0, 3, 0] [0, 0, 7, 0, 2, 0, 0, 4, 0, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_7 (extra_cons h0_1 extra_nil))))
        · have h0_2 : 2 ∈ M.getD 0 [] := hw0_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 7), (0, 2)] [0, 2, 3, 5] [1, 4, 6, 9] [2, 0, 0, 5, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 1, 0, 4, 0, 0, 6] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_7 (extra_cons h0_2 extra_nil))))
        · have h0_3 : 3 ∈ M.getD 0 [] := hw0_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 7), (0, 3)] [0, 3, 5] [2, 4, 7] [3, 0, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 2, 0, 0, 4, 0, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_7 (extra_cons h0_3 extra_nil))))
        · exact absurd rfl hw0_a
        · have h0_5 : 5 ∈ M.getD 0 [] := hw0_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 7), (0, 5)] [0, 3, 5] [2, 4, 7] [5, 0, 0, 5, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 2, 0, 0, 4, 0, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_7 (extra_cons h0_5 extra_nil))))
        · have h0_6 : 6 ∈ M.getD 0 [] := hw0_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 7), (0, 6)] [0, 3, 6] [2, 4, 7] [6, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 2, 0, 0, 4, 0, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_7 (extra_cons h0_6 extra_nil))))
        · exact absurd rfl hw0_b
        · have h0_8 : 8 ∈ M.getD 0 [] := hw0_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 7), (0, 8)] [0, 3, 5, 8] [2, 4, 7] [8, 0, 0, 5, 0, 0, 0, 0, 3, 0] [0, 0, 7, 0, 2, 0, 0, 4, 0, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_7 (extra_cons h0_8 extra_nil))))
        · have h0_9 : 9 ∈ M.getD 0 [] := hw0_mem
          exact walks_of_cert hM [(6, 2), (9, 6), (2, 7), (0, 9)] [0, 3, 5, 9] [2, 4, 7] [9, 0, 0, 5, 0, 0, 0, 0, 0, 3] [0, 0, 7, 0, 2, 0, 0, 4, 0, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_7 (extra_cons h0_9 extra_nil))))
      · have h2_8 : 8 ∈ M.getD 2 [] := hw2_mem
        exact walks_of_cert hM [(6, 2), (9, 6), (2, 8)] [0, 1, 3, 5, 7, 9] [2, 4, 8] [7, 9, 0, 5, 0, 0, 0, 1, 0, 3] [0, 0, 8, 0, 2, 0, 0, 0, 2, 0] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_8 extra_nil)))
      · have h2_9 : 9 ∈ M.getD 2 [] := hw2_mem
        exact walks_of_cert hM [(6, 2), (9, 6), (2, 9)] [0, 1, 3, 5, 7, 8] [2, 4, 9] [7, 8, 0, 5, 0, 0, 0, 1, 3, 0] [0, 0, 9, 0, 2, 0, 0, 0, 0, 2] (by decide) (extra_cons h6_2 (extra_cons h9_6 (extra_cons h2_9 extra_nil)))
    · have h9_7 : 7 ∈ M.getD 9 [] := hw9_mem
      exact walks_of_cert hM [(6, 2), (9, 7)] [2, 3, 6] [1, 4, 7, 9] [0, 0, 3, 6, 0, 0, 2, 0, 0, 0] [0, 9, 0, 0, 1, 0, 0, 1, 0, 7] (by decide) (extra_cons h6_2 (extra_cons h9_7 extra_nil))
    · have h9_8 : 8 ∈ M.getD 9 [] := hw9_mem
      exact walks_of_cert hM [(6, 2), (9, 8)] [2, 3, 6] [1, 4, 8, 9] [0, 0, 3, 6, 0, 0, 2, 0, 0, 0] [0, 8, 0, 0, 1, 0, 0, 0, 9, 8] (by decide) (extra_cons h6_2 (extra_cons h9_8 extra_nil))
    · exact absurd rfl hw9_ne
  · have h6_3 : 3 ∈ M.getD 6 [] := hw6_mem
    exact walks_of_cert hM [(6, 3)] [3, 6] [0, 2, 4] [0, 0, 0, 6, 0, 0, 3, 0, 0, 0] [4, 0, 0, 0, 2, 0, 0, 0, 0, 0] (by decide) (extra_cons h6_3 extra_nil)
  · exact absurd rfl hw6_b
  · have h6_5 : 5 ∈ M.getD 6 [] := hw6_mem
    exact walks_of_cert hM [(6, 5)] [3, 5, 6] [0, 2, 4] [0, 0, 0, 5, 0, 6, 5, 0, 0, 0] [4, 0, 0, 0, 2, 0, 0, 0, 0, 0] (by decide) (extra_cons h6_5 extra_nil)
  · exact absurd rfl hw6_ne
  · have h6_7 : 7 ∈ M.getD 6 [] := hw6_mem
    exact walks_of_cert hM [(6, 7)] [1, 3, 6, 7, 8] [0, 2, 4] [0, 8, 0, 6, 0, 0, 7, 1, 3, 0] [4, 0, 0, 0, 2, 0, 0, 0, 0, 0] (by decide) (extra_cons h6_7 extra_nil)
  · have h6_8 : 8 ∈ M.getD 6 [] := hw6_mem
    exact walks_of_cert hM [(6, 8)] [3, 6, 8] [0, 2, 4] [0, 0, 0, 6, 0, 0, 8, 0, 3, 0] [4, 0, 0, 0, 2, 0, 0, 0, 0, 0] (by decide) (extra_cons h6_8 extra_nil)
  · have h6_9 : 9 ∈ M.getD 6 [] := hw6_mem
    exact walks_of_cert hM [(6, 9)] [3, 6, 9] [0, 2, 4] [0, 0, 0, 6, 0, 0, 9, 0, 0, 3] [4, 0, 0, 0, 2, 0, 0, 0, 0, 0] (by decide) (extra_cons h6_9 extra_nil)

end PEqualNP.Outside.L_lib_29004

theorem PEqualNP.Outside.L_lib_29004 : (let N : List (List ℕ) := [[4, 7], [8, 9], [0, 3], [5, 6], [1, 2], [0, 4, 6], [0, 4], [1, 4], [2, 3, 9], [2, 3]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) :=
  PEqualNP.Outside.L_lib_29004.main
