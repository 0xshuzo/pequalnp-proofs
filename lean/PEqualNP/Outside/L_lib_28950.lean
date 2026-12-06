import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28950

def N0 : List (List ℕ) := [[3, 4, 5, 6, 7], [2, 8], [0, 9], [1, 2, 4, 5, 6, 7], [1, 2, 5, 6, 7], [1, 2, 6, 7], [1, 2, 7], [1, 2], [0, 2], [0, 1]]

def Arc (M : List (List ℕ)) (a b : ℕ) : Prop := b ∈ M.getD a []

def Goal (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def lw (P C : List ℕ) (i : ℕ) : ℕ :=
  if i ≤ P.length - 1 then P.getD i 0 else C.getD ((i - (P.length - 1)) % C.length) 0

lemma arcN {M : List (List ℕ)} (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    {a b : ℕ} (ha : a < 10) (hb : b ∈ N0.getD a []) : Arc M a b := hN a ha b hb

lemma cyc_arc {M : List (List ℕ)} {C : List ℕ} (hm : 1 < C.length)
    (h : ∀ t, t < C.length → Arc M (C.getD t 0) (C.getD ((t + 1) % C.length) 0)) :
    ∀ j, Arc M (C.getD (j % C.length) 0) (C.getD ((j + 1) % C.length) 0) := by
  intro j
  have hlt : j % C.length < C.length := Nat.mod_lt _ (by omega)
  have h1 := h (j % C.length) hlt
  have h2 : (j + 1) % C.length = (j % C.length + 1) % C.length := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hm]
  rw [h2]
  exact h1

lemma lw_spec {M : List (List ℕ)} {P C : List ℕ} {s : ℕ}
    (hP : P ≠ []) (hC : 1 < C.length)
    (hstart : P.getD 0 0 = s)
    (hattach : P.getD (P.length - 1) 0 = C.getD 0 0)
    (hParc : ∀ i, i + 1 < P.length → Arc M (P.getD i 0) (P.getD (i + 1) 0))
    (hCarc : ∀ t, t < C.length → Arc M (C.getD t 0) (C.getD ((t + 1) % C.length) 0)) :
    lw P C 0 = s ∧ (∀ i, Arc M (lw P C i) (lw P C (i + 1))) ∧
      (∀ i, lw P C i ∈ P.toFinset ∪ C.toFinset) := by
  have hPlen : 0 < P.length := List.length_pos_iff.mpr hP
  have hClen : 0 < C.length := by omega
  have hcyc := cyc_arc hC hCarc
  refine ⟨?_, ?_, ?_⟩
  · have h0 : lw P C 0 = P.getD 0 0 := by
      simp only [lw]
      rw [if_pos (Nat.zero_le (P.length - 1))]
    rw [h0]; exact hstart
  · intro i
    simp only [lw]
    by_cases hik : i < P.length - 1
    · rw [if_pos (by omega : i ≤ P.length - 1), if_pos (by omega : i + 1 ≤ P.length - 1)]
      exact hParc i (by omega)
    · by_cases hik2 : i = P.length - 1
      · rw [if_pos (by omega : i ≤ P.length - 1), if_neg (by omega : ¬ i + 1 ≤ P.length - 1)]
        rw [hik2, hattach]
        have hmod : (P.length - 1 + 1 - (P.length - 1)) % C.length = 1 := by
          rw [show P.length - 1 + 1 - (P.length - 1) = 1 by omega, Nat.mod_eq_of_lt hC]
        rw [hmod]
        simpa [Nat.mod_eq_of_lt hC] using hCarc 0 (by omega)
      · rw [if_neg (by omega : ¬ i ≤ P.length - 1), if_neg (by omega : ¬ i + 1 ≤ P.length - 1)]
        have heq : i + 1 - (P.length - 1) = (i - (P.length - 1)) + 1 := by omega
        rw [heq]
        exact hcyc (i - (P.length - 1))
  · intro i
    simp only [lw]
    by_cases hik : i ≤ P.length - 1
    · rw [if_pos hik, Finset.mem_union]
      left
      rw [List.mem_toFinset]
      have hi : i < P.length := by omega
      rw [List.getD_eq_getElem P 0 hi]
      exact List.getElem_mem hi
    · rw [if_neg hik, Finset.mem_union]
      right
      rw [List.mem_toFinset]
      have hi : (i - (P.length - 1)) % C.length < C.length := Nat.mod_lt _ hClen
      rw [List.getD_eq_getElem C 0 hi]
      exact List.getElem_mem hi

lemma make (M : List (List ℕ)) (P1 C1 P2 C2 : List ℕ)
    (hP1 : P1 ≠ []) (hC1 : 1 < C1.length) (hP2 : P2 ≠ []) (hC2 : 1 < C2.length)
    (hs1 : P1.getD 0 0 = 7) (hs2 : P2.getD 0 0 = 8)
    (ha1 : P1.getD (P1.length - 1) 0 = C1.getD 0 0)
    (ha2 : P2.getD (P2.length - 1) 0 = C2.getD 0 0)
    (hA1 : ∀ i, i + 1 < P1.length → Arc M (P1.getD i 0) (P1.getD (i + 1) 0))
    (hB1 : ∀ t, t < C1.length → Arc M (C1.getD t 0) (C1.getD ((t + 1) % C1.length) 0))
    (hA2 : ∀ i, i + 1 < P2.length → Arc M (P2.getD i 0) (P2.getD (i + 1) 0))
    (hB2 : ∀ t, t < C2.length → Arc M (C2.getD t 0) (C2.getD ((t + 1) % C2.length) 0))
    (hdisj : (P1.toFinset ∪ C1.toFinset) ∩ (P2.toFinset ∪ C2.toFinset) = ∅) :
    Goal M := by
  obtain ⟨h1s, h1step, h1mem⟩ := lw_spec hP1 hC1 hs1 ha1 hA1 hB1
  obtain ⟨h2s, h2step, h2mem⟩ := lw_spec hP2 hC2 hs2 ha2 hA2 hB2
  refine ⟨lw P1 C1, lw P2 C2, h1s, h2s, fun i => ⟨h1step i, h2step i⟩, fun i j hij => ?_⟩
  have e1 := h1mem i
  have e2 := h2mem j
  have hmem : lw P2 C2 j ∈ (P1.toFinset ∪ C1.toFinset) ∩ (P2.toFinset ∪ C2.toFinset) := by
    rw [Finset.mem_inter]
    exact ⟨by rw [← hij]; exact e1, e2⟩
  rw [hdisj] at hmem
  simp at hmem
lemma case_c7_0 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 7 0) : Goal M := by
  refine make M [7] [7, 0, 3, 4, 5, 6] [8, 2] [2, 9, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c7_3 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 7 3) : Goal M := by
  refine make M [7] [7, 3, 4, 5, 6] [8, 2] [2, 9, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c7_4 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 7 4) : Goal M := by
  refine make M [7] [7, 4, 5, 6] [8, 0] [0, 3, 1, 2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c7_5 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 7 5) : Goal M := by
  refine make M [7] [7, 5, 6] [8, 0] [0, 3, 1, 2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c7_6 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 7 6) : Goal M := by
  refine make M [7] [7, 6] [8, 0] [0, 3, 1, 2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c2_3 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 2 3) : Goal M := by
  refine make M [7, 2] [2, 3] [8] [8, 0, 4, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c2_4 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 2 4) : Goal M := by
  refine make M [7, 2] [2, 4] [8] [8, 0, 3, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c2_5 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 2 5) : Goal M := by
  refine make M [7, 2] [2, 5] [8] [8, 0, 3, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c2_6 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 2 6) : Goal M := by
  refine make M [7, 2] [2, 6] [8] [8, 0, 3, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c2_7 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 2 7) : Goal M := by
  refine make M [7] [7, 2] [8] [8, 0, 3, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c1_3 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 1 3) : Goal M := by
  refine make M [7, 1] [1, 3] [8, 0] [0, 4, 2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c1_4 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 1 4) : Goal M := by
  refine make M [7, 1] [1, 4] [8, 0] [0, 3, 2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c1_5 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 1 5) : Goal M := by
  refine make M [7, 1] [1, 5] [8, 0] [0, 3, 2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c1_6 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 1 6) : Goal M := by
  refine make M [7, 1] [1, 6] [8, 0] [0, 3, 2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c1_7 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 1 7) : Goal M := by
  refine make M [7] [7, 1] [8, 0] [0, 3, 2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c1_9 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 1 9) : Goal M := by
  refine make M [7, 1] [1, 9] [8, 0] [0, 3, 2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c8_1 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 8 1) : Goal M := by
  refine make M [7, 2] [2, 0, 3] [8] [8, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c8_3 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 8 3) : Goal M := by
  refine make M [7, 2] [2, 0, 4] [8] [8, 3, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c8_4 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 8 4) : Goal M := by
  refine make M [7, 2] [2, 0, 3] [8] [8, 4, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c8_5 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 8 5) : Goal M := by
  refine make M [7, 2] [2, 0, 3] [8] [8, 5, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c8_6 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 8 6) : Goal M := by
  refine make M [7, 2] [2, 0, 3] [8] [8, 6, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c8_9 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 8 9) : Goal M := by
  refine make M [7, 2] [2, 0, 3] [8] [8, 9, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c9_2 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 9 2) : Goal M := by
  refine make M [7, 2] [2, 9] [8] [8, 0, 3, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c9_3 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 9 3) : Goal M := by
  refine make M [7, 2] [2, 9, 3] [8] [8, 0, 4, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c9_4 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 9 4) : Goal M := by
  refine make M [7, 2] [2, 9, 4] [8] [8, 0, 3, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c9_5 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 9 5) : Goal M := by
  refine make M [7, 2] [2, 9, 5] [8] [8, 0, 3, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c9_6 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 9 6) : Goal M := by
  refine make M [7, 2] [2, 9, 6] [8] [8, 0, 3, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_c9_7 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 9 7) : Goal M := by
  refine make M [7] [7, 2, 9] [8] [8, 0, 3, 1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact arcN hN (by decide) (by decide)

lemma case_corner (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], Arc M v w)
    (h1 : Arc M 1 0) (h2 : Arc M 9 8) : Goal M := by
  refine make M [7, 1] [1, 0, 3] [8] [8, 2, 9] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi
    have hi2 : i < 1 := by omega
    interval_cases i <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact h2 | exact arcN hN (by decide) (by decide)
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact h2 | exact arcN hN (by decide) (by decide)
  · intro i hi; simp only [List.length_cons, List.length_nil] at hi; omega
  · intro t ht; simp only [List.length_cons, List.length_nil] at ht
    interval_cases t <;> simp only [Arc, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceAdd, Nat.reduceMod] <;> first | exact h1 | exact h2 | exact arcN hN (by decide) (by decide)

end PEqualNP.Outside.L_lib_28950

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_28950 : let N : List (List ℕ) := [[3, 4, 5, 6, 7], [2, 8], [0, 9], [1, 2, 4, 5, 6, 7], [1, 2, 5, 6, 7], [1, 2, 6, 7], [1, 2, 7], [1, 2], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro Nl M hMlen hM
  have hN : ∀ v, v < 10 → ∀ w ∈ PEqualNP.Outside.L_lib_28950.N0.getD v [], PEqualNP.Outside.L_lib_28950.Arc M v w :=
    fun v hv w hw => (hM v hv).1 w hw
  have hbnd : ∀ v, v < 10 → ∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v := fun v hv => (hM v hv).2.1
  have hcard : ∀ v, v < 10 → 3 ≤ (M.getD v []).toFinset.card := fun v hv => (hM v hv).2.2
  by_cases h7 : ∃ c, c ∈ M.getD 7 [] ∧ (c = 0 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6)
  · obtain ⟨c, hc, hc'⟩ := h7
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    · exact PEqualNP.Outside.L_lib_28950.case_c7_0 M hN hc
    · exact PEqualNP.Outside.L_lib_28950.case_c7_3 M hN hc
    · exact PEqualNP.Outside.L_lib_28950.case_c7_4 M hN hc
    · exact PEqualNP.Outside.L_lib_28950.case_c7_5 M hN hc
    · exact PEqualNP.Outside.L_lib_28950.case_c7_6 M hN hc
  · have h7bad : ∀ c, c ∈ M.getD 7 [] → ¬(c = 0 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) :=
      fun c hc hd => h7 ⟨c, hc, hd⟩
    by_cases h2 : ∃ c, c ∈ M.getD 2 [] ∧ (c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7)
    · obtain ⟨c, hc, hc'⟩ := h2
      rcases hc' with rfl | rfl | rfl | rfl | rfl
      · exact PEqualNP.Outside.L_lib_28950.case_c2_3 M hN hc
      · exact PEqualNP.Outside.L_lib_28950.case_c2_4 M hN hc
      · exact PEqualNP.Outside.L_lib_28950.case_c2_5 M hN hc
      · exact PEqualNP.Outside.L_lib_28950.case_c2_6 M hN hc
      · exact PEqualNP.Outside.L_lib_28950.case_c2_7 M hN hc
    · have h2bad : ∀ c, c ∈ M.getD 2 [] → ¬(c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) :=
        fun c hc hd => h2 ⟨c, hc, hd⟩
      by_cases h1 : ∃ c, c ∈ M.getD 1 [] ∧ (c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 9)
      · obtain ⟨c, hc, hc'⟩ := h1
        rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact PEqualNP.Outside.L_lib_28950.case_c1_3 M hN hc
        · exact PEqualNP.Outside.L_lib_28950.case_c1_4 M hN hc
        · exact PEqualNP.Outside.L_lib_28950.case_c1_5 M hN hc
        · exact PEqualNP.Outside.L_lib_28950.case_c1_6 M hN hc
        · exact PEqualNP.Outside.L_lib_28950.case_c1_7 M hN hc
        · exact PEqualNP.Outside.L_lib_28950.case_c1_9 M hN hc
      · have h1bad : ∀ c, c ∈ M.getD 1 [] → ¬(c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 9) :=
          fun c hc hd => h1 ⟨c, hc, hd⟩
        by_cases h8 : ∃ c, c ∈ M.getD 8 [] ∧ (c = 1 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 9)
        · obtain ⟨c, hc, hc'⟩ := h8
          rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact PEqualNP.Outside.L_lib_28950.case_c8_1 M hN hc
          · exact PEqualNP.Outside.L_lib_28950.case_c8_3 M hN hc
          · exact PEqualNP.Outside.L_lib_28950.case_c8_4 M hN hc
          · exact PEqualNP.Outside.L_lib_28950.case_c8_5 M hN hc
          · exact PEqualNP.Outside.L_lib_28950.case_c8_6 M hN hc
          · exact PEqualNP.Outside.L_lib_28950.case_c8_9 M hN hc
        · have h8bad : ∀ c, c ∈ M.getD 8 [] → ¬(c = 1 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 9) :=
            fun c hc hd => h8 ⟨c, hc, hd⟩
          by_cases h9 : ∃ c, c ∈ M.getD 9 [] ∧ (c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7)
          · obtain ⟨c, hc, hc'⟩ := h9
            rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
            · exact PEqualNP.Outside.L_lib_28950.case_c9_2 M hN hc
            · exact PEqualNP.Outside.L_lib_28950.case_c9_3 M hN hc
            · exact PEqualNP.Outside.L_lib_28950.case_c9_4 M hN hc
            · exact PEqualNP.Outside.L_lib_28950.case_c9_5 M hN hc
            · exact PEqualNP.Outside.L_lib_28950.case_c9_6 M hN hc
            · exact PEqualNP.Outside.L_lib_28950.case_c9_7 M hN hc
          · have h9bad : ∀ c, c ∈ M.getD 9 [] → ¬(c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) :=
              fun c hc hd => h9 ⟨c, hc, hd⟩
            have h10 : PEqualNP.Outside.L_lib_28950.Arc M 1 0 := by
              have hSsub : (M.getD 1 []).toFinset ⊆ ({0, 2, 8} : Finset ℕ) := by
                intro x hx
                rw [List.mem_toFinset] at hx
                have hxlt : x < 10 := (hbnd 1 (by decide) x hx).1
                have hxne : x ≠ 1 := (hbnd 1 (by decide) x hx).2
                have hxbad := h1bad x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxbad ⊢
                interval_cases x <;> simp_all only [Finset.notMem_empty, or_false, false_or, ne_eq, not_true_eq_false, not_false_eq_true, or_self, or_true, true_or]
              have hSeq : (M.getD 1 []).toFinset = {0, 2, 8} := by
                apply Finset.eq_of_subset_of_card_le hSsub
                simpa using hcard 1 (by decide)
              show 0 ∈ M.getD 1 []
              rw [← List.mem_toFinset, hSeq]
              simp
            have h98 : PEqualNP.Outside.L_lib_28950.Arc M 9 8 := by
              have hSsub : (M.getD 9 []).toFinset ⊆ ({0, 1, 8} : Finset ℕ) := by
                intro x hx
                rw [List.mem_toFinset] at hx
                have hxlt : x < 10 := (hbnd 9 (by decide) x hx).1
                have hxne : x ≠ 9 := (hbnd 9 (by decide) x hx).2
                have hxbad := h9bad x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxbad ⊢
                interval_cases x <;> simp_all only [Finset.notMem_empty, or_false, false_or, ne_eq, not_true_eq_false, not_false_eq_true, or_self, or_true, true_or]
              have hSeq : (M.getD 9 []).toFinset = {0, 1, 8} := by
                apply Finset.eq_of_subset_of_card_le hSsub
                simpa using hcard 9 (by decide)
              show 8 ∈ M.getD 9 []
              rw [← List.mem_toFinset, hSeq]
              simp
            exact PEqualNP.Outside.L_lib_28950.case_corner M hN h10 h98
