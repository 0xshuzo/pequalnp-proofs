import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30112_aux

theorem extra2 (l : List ℕ) (n1 n2 : ℕ) (h : 3 ≤ l.toFinset.card) : ∃ a ∈ l, a ≠ n1 ∧ a ≠ n2 := by
  by_contra hc
  push_neg at hc
  have hsub : l.toFinset ⊆ {n1, n2} := by
    intro a ha
    rw [List.mem_toFinset] at ha
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : a = n1
    · exact Or.inl h1
    · exact Or.inr (hc a ha h1)
  have h2 := Finset.card_le_card hsub
  have h3 : ({n1, n2} : Finset ℕ).card ≤ 2 := by
    calc ({n1, n2} : Finset ℕ).card ≤ ({n2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  omega

theorem memL (a v V n1 n2 : ℕ) (h1 : a < V) (h2 : a ≠ v) (h3 : a ≠ n1) (h4 : a ≠ n2) :
    a ∈ (List.range V).filter (fun w => w ≠ v ∧ w ≠ n1 ∧ w ≠ n2) := by
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨h1, h2, h3, h4⟩

theorem walks (M : List (List ℕ)) (s t : ℕ) (X Y : List ℕ) (hs : s ∈ X) (ht : t ∈ Y)
    (hd : ∀ x ∈ X, x ∉ Y)
    (cX : ∀ v ∈ X, ∃ w ∈ M.getD v [], w ∈ X) (cY : ∀ v ∈ Y, ∃ w ∈ M.getD v [], w ∈ Y) :
    ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  let f : ℕ → ℕ := fun v => if h : v ∈ X then Classical.choose (cX v h) else v
  let g : ℕ → ℕ := fun v => if h : v ∈ Y then Classical.choose (cY v h) else v
  have fX : ∀ v ∈ X, f v ∈ M.getD v [] ∧ f v ∈ X := by
    intro v hv
    have e : f v = Classical.choose (cX v hv) := dif_pos hv
    rw [e]
    exact Classical.choose_spec (cX v hv)
  have gY : ∀ v ∈ Y, g v ∈ M.getD v [] ∧ g v ∈ Y := by
    intro v hv
    have e : g v = Classical.choose (cY v hv) := dif_pos hv
    rw [e]
    exact Classical.choose_spec (cY v hv)
  have pX : ∀ i, f^[i] s ∈ X := by
    intro i
    induction i with
    | zero => simpa using hs
    | succ i ih => rw [Function.iterate_succ_apply']; exact (fX _ ih).2
  have qY : ∀ i, g^[i] t ∈ Y := by
    intro i
    induction i with
    | zero => simpa using ht
    | succ i ih => rw [Function.iterate_succ_apply']; exact (gY _ ih).2
  refine ⟨fun i => f^[i] s, fun i => g^[i] t, rfl, rfl, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · show f^[i + 1] s ∈ M.getD (f^[i] s) []
      rw [Function.iterate_succ_apply']; exact (fX _ (pX i)).1
    · show g^[i + 1] t ∈ M.getD (g^[i] t) []
      rw [Function.iterate_succ_apply']; exact (gY _ (qY i)).1
  · intro i j h
    have h' : f^[i] s = g^[j] t := h
    have hy : g^[j] t ∈ Y := qY j
    rw [← h'] at hy
    exact hd _ (pX i) hy

end PEqualNP.Outside.L_lib_30112_aux

set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_30112_aux in
theorem PEqualNP.Outside.L_lib_30112 :
    let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5], [5, 6]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen h

  obtain ⟨a0, ha0, ha0n1, ha0n2⟩ := extra2 (M.getD 0 []) 1 7 (h 0 (by norm_num)).2.2
  have m0 : a0 ∈ ((List.range 14).filter (fun w => w ≠ 0 ∧ w ≠ 1 ∧ w ≠ 7)) := memL a0 0 14 1 7 ((h 0 (by norm_num)).2.1 a0 ha0).1 ((h 0 (by norm_num)).2.1 a0 ha0).2 ha0n1 ha0n2
  obtain ⟨a1, ha1, ha1n1, ha1n2⟩ := extra2 (M.getD 1 []) 2 9 (h 1 (by norm_num)).2.2
  have m1 : a1 ∈ ((List.range 14).filter (fun w => w ≠ 1 ∧ w ≠ 2 ∧ w ≠ 9)) := memL a1 1 14 2 9 ((h 1 (by norm_num)).2.1 a1 ha1).1 ((h 1 (by norm_num)).2.1 a1 ha1).2 ha1n1 ha1n2
  obtain ⟨a2, ha2, ha2n1, ha2n2⟩ := extra2 (M.getD 2 []) 3 10 (h 2 (by norm_num)).2.2
  have m2 : a2 ∈ ((List.range 14).filter (fun w => w ≠ 2 ∧ w ≠ 3 ∧ w ≠ 10)) := memL a2 2 14 3 10 ((h 2 (by norm_num)).2.1 a2 ha2).1 ((h 2 (by norm_num)).2.1 a2 ha2).2 ha2n1 ha2n2
  obtain ⟨a3, ha3, ha3n1, ha3n2⟩ := extra2 (M.getD 3 []) 4 12 (h 3 (by norm_num)).2.2
  have m3 : a3 ∈ ((List.range 14).filter (fun w => w ≠ 3 ∧ w ≠ 4 ∧ w ≠ 12)) := memL a3 3 14 4 12 ((h 3 (by norm_num)).2.1 a3 ha3).1 ((h 3 (by norm_num)).2.1 a3 ha3).2 ha3n1 ha3n2
  obtain ⟨a4, ha4, ha4n1, ha4n2⟩ := extra2 (M.getD 4 []) 5 13 (h 4 (by norm_num)).2.2
  have m4 : a4 ∈ ((List.range 14).filter (fun w => w ≠ 4 ∧ w ≠ 5 ∧ w ≠ 13)) := memL a4 4 14 5 13 ((h 4 (by norm_num)).2.1 a4 ha4).1 ((h 4 (by norm_num)).2.1 a4 ha4).2 ha4n1 ha4n2
  obtain ⟨a5, ha5, ha5n1, ha5n2⟩ := extra2 (M.getD 5 []) 0 6 (h 5 (by norm_num)).2.2
  have m5 : a5 ∈ ((List.range 14).filter (fun w => w ≠ 5 ∧ w ≠ 0 ∧ w ≠ 6)) := memL a5 5 14 0 6 ((h 5 (by norm_num)).2.1 a5 ha5).1 ((h 5 (by norm_num)).2.1 a5 ha5).2 ha5n1 ha5n2
  obtain ⟨a6, ha6, ha6n1, ha6n2⟩ := extra2 (M.getD 6 []) 0 1 (h 6 (by norm_num)).2.2
  have m6 : a6 ∈ ((List.range 14).filter (fun w => w ≠ 6 ∧ w ≠ 0 ∧ w ≠ 1)) := memL a6 6 14 0 1 ((h 6 (by norm_num)).2.1 a6 ha6).1 ((h 6 (by norm_num)).2.1 a6 ha6).2 ha6n1 ha6n2
  obtain ⟨a7, ha7, ha7n1, ha7n2⟩ := extra2 (M.getD 7 []) 1 8 (h 7 (by norm_num)).2.2
  have m7 : a7 ∈ ((List.range 14).filter (fun w => w ≠ 7 ∧ w ≠ 1 ∧ w ≠ 8)) := memL a7 7 14 1 8 ((h 7 (by norm_num)).2.1 a7 ha7).1 ((h 7 (by norm_num)).2.1 a7 ha7).2 ha7n1 ha7n2
  obtain ⟨a8, ha8, ha8n1, ha8n2⟩ := extra2 (M.getD 8 []) 1 2 (h 8 (by norm_num)).2.2
  have m8 : a8 ∈ ((List.range 14).filter (fun w => w ≠ 8 ∧ w ≠ 1 ∧ w ≠ 2)) := memL a8 8 14 1 2 ((h 8 (by norm_num)).2.1 a8 ha8).1 ((h 8 (by norm_num)).2.1 a8 ha8).2 ha8n1 ha8n2
  obtain ⟨a9, ha9, ha9n1, ha9n2⟩ := extra2 (M.getD 9 []) 2 3 (h 9 (by norm_num)).2.2
  have m9 : a9 ∈ ((List.range 14).filter (fun w => w ≠ 9 ∧ w ≠ 2 ∧ w ≠ 3)) := memL a9 9 14 2 3 ((h 9 (by norm_num)).2.1 a9 ha9).1 ((h 9 (by norm_num)).2.1 a9 ha9).2 ha9n1 ha9n2
  obtain ⟨a10, ha10, ha10n1, ha10n2⟩ := extra2 (M.getD 10 []) 3 11 (h 10 (by norm_num)).2.2
  have m10 : a10 ∈ ((List.range 14).filter (fun w => w ≠ 10 ∧ w ≠ 3 ∧ w ≠ 11)) := memL a10 10 14 3 11 ((h 10 (by norm_num)).2.1 a10 ha10).1 ((h 10 (by norm_num)).2.1 a10 ha10).2 ha10n1 ha10n2
  obtain ⟨a11, ha11, ha11n1, ha11n2⟩ := extra2 (M.getD 11 []) 3 4 (h 11 (by norm_num)).2.2
  have m11 : a11 ∈ ((List.range 14).filter (fun w => w ≠ 11 ∧ w ≠ 3 ∧ w ≠ 4)) := memL a11 11 14 3 4 ((h 11 (by norm_num)).2.1 a11 ha11).1 ((h 11 (by norm_num)).2.1 a11 ha11).2 ha11n1 ha11n2
  obtain ⟨a12, ha12, ha12n1, ha12n2⟩ := extra2 (M.getD 12 []) 4 5 (h 12 (by norm_num)).2.2
  have m12 : a12 ∈ ((List.range 14).filter (fun w => w ≠ 12 ∧ w ≠ 4 ∧ w ≠ 5)) := memL a12 12 14 4 5 ((h 12 (by norm_num)).2.1 a12 ha12).1 ((h 12 (by norm_num)).2.1 a12 ha12).2 ha12n1 ha12n2
  obtain ⟨a13, ha13, ha13n1, ha13n2⟩ := extra2 (M.getD 13 []) 5 6 (h 13 (by norm_num)).2.2
  have m13 : a13 ∈ ((List.range 14).filter (fun w => w ≠ 13 ∧ w ≠ 5 ∧ w ≠ 6)) := memL a13 13 14 5 6 ((h 13 (by norm_num)).2.1 a13 ha13).1 ((h 13 (by norm_num)).2.1 a13 ha13).2 ha13n1 ha13n2
  have key : (∀ x0 ∈ ((List.range 14).filter (fun w => w ≠ 8 ∧ w ≠ 1 ∧ w ≠ 2)), ((x0 ∈ ([0, 7, 8] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 7, 8, 12] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 7, 8, 9, 12] : List ℕ))) ∨ (∀ x1 ∈ ((List.range 14).filter (fun w => w ≠ 12 ∧ w ≠ 4 ∧ w ≠ 5)), ((x0 ∈ ([0, 4, 5, 7, 8, 10, 11] : List ℕ) ∧ x1 ∈ ([1, 2, 3, 6, 12] : List ℕ)) ∨ (x0 ∈ ([0, 5, 7, 8, 13] : List ℕ) ∧ x1 ∈ ([1, 2, 3, 6, 12] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 7, 8, 11] : List ℕ) ∧ x1 ∈ ([2, 3, 10, 12] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8] : List ℕ) ∧ x1 ∈ ([2, 3, 10, 12] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 13] : List ℕ) ∧ x1 ∈ ([2, 3, 10, 12] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 7, 8] : List ℕ) ∧ x1 ∈ ([2, 3, 11, 12] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 7, 8, 10, 11] : List ℕ) ∧ x1 ∈ ([2, 3, 9, 12] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 13] : List ℕ) ∧ x1 ∈ ([2, 3, 9, 12] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 7, 8, 10, 11] : List ℕ) ∧ x1 ∈ ([1, 2, 3, 6, 12, 13] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 13] : List ℕ) ∧ x1 ∈ ([2, 3, 11, 12] : List ℕ))) ∨ (∀ x2 ∈ ((List.range 14).filter (fun w => w ≠ 5 ∧ w ≠ 0 ∧ w ≠ 6)), ((x0 ∈ ([0, 4, 6, 7, 8, 13] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 5, 12] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8] : List ℕ) ∧ x2 ∈ ([2, 3, 4, 5, 9] : List ℕ)) ∨ (x0 ∈ ([0, 4, 6, 7, 8, 13] : List ℕ) ∧ x2 ∈ ([2, 3, 5, 9, 12] : List ℕ)) ∨ (x0 ∈ ([0, 4, 6, 7, 8, 11, 13] : List ℕ) ∧ x2 ∈ ([2, 3, 5, 12] : List ℕ)) ∨ (x1 ∈ ([0, 1, 3, 9, 12] : List ℕ) ∧ x2 ∈ ([2, 4, 5, 10, 11] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 13] : List ℕ) ∧ x2 ∈ ([2, 3, 5, 11, 12] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 13] : List ℕ) ∧ x2 ∈ ([2, 3, 5, 10, 12] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8] : List ℕ) ∧ x2 ∈ ([2, 3, 5, 12, 13] : List ℕ)) ∨ (x1 ∈ ([0, 1, 3, 6, 9, 12] : List ℕ) ∧ x2 ∈ ([2, 4, 5, 7, 8, 10, 11] : List ℕ)) ∨ (x0 ∈ ([0, 4, 6, 7, 8, 11, 13] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 5, 12] : List ℕ)) ∨ (x0 ∈ ([0, 4, 6, 7, 8, 11, 13] : List ℕ) ∧ x2 ∈ ([2, 3, 5, 9, 12] : List ℕ)) ∨ (x0 ∈ ([0, 4, 6, 7, 8, 10, 11, 13] : List ℕ) ∧ x2 ∈ ([2, 3, 5, 9, 12] : List ℕ)) ∨ (x1 ∈ ([0, 1, 3, 7, 9, 12] : List ℕ) ∧ x2 ∈ ([2, 4, 5, 10, 11] : List ℕ)) ∨ (x0 ∈ ([0, 4, 6, 7, 8, 10, 11, 13] : List ℕ) ∧ x2 ∈ ([1, 2, 3, 5, 12] : List ℕ)) ∨ (x1 ∈ ([0, 1, 3, 9, 12] : List ℕ) ∧ x2 ∈ ([2, 4, 5, 10, 11, 13] : List ℕ)) ∨ (x1 ∈ ([0, 1, 3, 6, 9, 12, 13] : List ℕ) ∧ x2 ∈ ([2, 4, 5, 10, 11] : List ℕ)) ∨ (x0 ∈ ([0, 4, 6, 7, 8, 11, 13] : List ℕ) ∧ x2 ∈ ([2, 3, 5, 10, 12] : List ℕ))) ∨ (∀ x3 ∈ ((List.range 14).filter (fun w => w ≠ 9 ∧ w ≠ 2 ∧ w ≠ 3)), ((x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x3 ∈ ([0, 1, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 7, 8, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 9] : List ℕ)) ∨ (x0 ∈ ([0, 7, 8, 9] : List ℕ) ∧ x3 ∈ ([0, 7, 8, 9] : List ℕ)) ∨ (x1 ∈ ([2, 3, 7, 8, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 5, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 7, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 8, 9] : List ℕ)) ∨ (x1 ∈ ([2, 3, 7, 8, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 5, 9, 10, 11] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9] : List ℕ)) ∨ (x1 ∈ ([2, 3, 8, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9] : List ℕ)) ∨ (x1 ∈ ([2, 3, 7, 8, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x3 ∈ ([0, 1, 7, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x3 ∈ ([0, 1, 8, 9] : List ℕ)) ∨ (x1 ∈ ([2, 3, 10, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 5, 9] : List ℕ)) ∨ (x1 ∈ ([2, 3, 10, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 5, 9] : List ℕ)) ∨ (x1 ∈ ([2, 3, 10, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 7, 9] : List ℕ)) ∨ (x1 ∈ ([2, 3, 7, 8, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9, 13] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12, 13] : List ℕ) ∧ x3 ∈ ([0, 1, 9] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 5, 9] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 5, 9] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 8, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 8, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 6, 9, 13] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 7, 8, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 6, 9, 13] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 5, 9, 13] : List ℕ)) ∨ (x1 ∈ ([2, 3, 10, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9, 13] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5, 13] : List ℕ) ∧ x3 ∈ ([0, 1, 8, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12, 13] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 8, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 6, 9, 10, 11, 13] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 7, 8, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 6, 9, 10, 11, 13] : List ℕ)) ∨ (x1 ∈ ([2, 3, 10, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 5, 9, 11] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 10, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 6, 9, 11, 13] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 7, 9] : List ℕ))) ∨ (∀ x4 ∈ ((List.range 14).filter (fun w => w ≠ 3 ∧ w ≠ 4 ∧ w ≠ 12)), ((x0 ∈ ([0, 4, 5, 7, 8] : List ℕ) ∧ x4 ∈ ([2, 3] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 7, 8] : List ℕ) ∧ x4 ∈ ([1, 2, 3, 6] : List ℕ)) ∨ (x3 ∈ ([0, 1, 5, 9, 12] : List ℕ) ∧ x4 ∈ ([2, 3, 7, 8] : List ℕ)) ∨ (x0 ∈ ([0, 5, 7, 8, 13] : List ℕ) ∧ x4 ∈ ([1, 2, 3, 6] : List ℕ)) ∨ (x3 ∈ ([0, 1, 5, 9, 12] : List ℕ) ∧ x4 ∈ ([2, 3, 10] : List ℕ)) ∨ (x3 ∈ ([0, 1, 5, 9, 12] : List ℕ) ∧ x4 ∈ ([2, 3, 11] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 7, 8, 10, 11] : List ℕ) ∧ x4 ∈ ([1, 2, 3, 6, 13] : List ℕ)) ∨ (x3 ∈ ([0, 1, 4, 5, 9] : List ℕ) ∧ x4 ∈ ([2, 3, 8] : List ℕ)) ∨ (x3 ∈ ([0, 1, 6, 9, 13] : List ℕ) ∧ x4 ∈ ([2, 3, 8] : List ℕ)) ∨ (x3 ∈ ([0, 1, 4, 5, 9, 11] : List ℕ) ∧ x4 ∈ ([2, 3, 8] : List ℕ)) ∨ (x3 ∈ ([0, 1, 7, 9] : List ℕ) ∧ x4 ∈ ([2, 3, 8] : List ℕ)) ∨ (x3 ∈ ([0, 1, 4, 5, 9, 10, 11] : List ℕ) ∧ x4 ∈ ([2, 3, 8] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8] : List ℕ) ∧ x4 ∈ ([1, 2, 3] : List ℕ)) ∨ (x3 ∈ ([0, 1, 4, 5, 9, 11] : List ℕ) ∧ x4 ∈ ([2, 3, 7, 8] : List ℕ)) ∨ (x3 ∈ ([0, 1, 4, 5, 9, 10, 11] : List ℕ) ∧ x4 ∈ ([2, 3, 7, 8] : List ℕ)) ∨ (x3 ∈ ([0, 1, 6, 9] : List ℕ) ∧ x4 ∈ ([2, 3, 7, 8] : List ℕ)) ∨ (x3 ∈ ([0, 1, 6, 9, 13] : List ℕ) ∧ x4 ∈ ([2, 3, 7, 8] : List ℕ)) ∨ (x2 ∈ ([2, 4, 5, 10, 11, 13] : List ℕ) ∧ x4 ∈ ([0, 1, 3, 9] : List ℕ)) ∨ (x2 ∈ ([2, 4, 5, 8, 10, 11] : List ℕ) ∧ x4 ∈ ([0, 1, 3, 9] : List ℕ)) ∨ (x2 ∈ ([2, 4, 5, 7, 8, 10, 11] : List ℕ) ∧ x4 ∈ ([0, 1, 3, 9] : List ℕ)) ∨ (x2 ∈ ([2, 4, 5, 8, 10, 11] : List ℕ) ∧ x4 ∈ ([0, 1, 3, 6, 9, 13] : List ℕ)) ∨ (x2 ∈ ([2, 4, 5, 7, 8, 10, 11] : List ℕ) ∧ x4 ∈ ([0, 1, 3, 6, 9, 13] : List ℕ)) ∨ (x0 ∈ ([0, 5, 7, 8, 13] : List ℕ) ∧ x4 ∈ ([2, 3, 10] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8] : List ℕ) ∧ x4 ∈ ([2, 3, 10] : List ℕ)) ∨ (x3 ∈ ([0, 1, 4, 5, 9, 11] : List ℕ) ∧ x4 ∈ ([2, 3, 10] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 11] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 6, 9, 12, 13] : List ℕ) ∧ x4 ∈ ([2, 3, 5, 11] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 10] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 6, 9, 12, 13] : List ℕ) ∧ x4 ∈ ([2, 3, 5, 10] : List ℕ)) ∨ (x3 ∈ ([0, 1, 7, 9] : List ℕ) ∧ x4 ∈ ([2, 3, 10] : List ℕ)) ∨ (x3 ∈ ([0, 1, 6, 9] : List ℕ) ∧ x4 ∈ ([2, 3, 10] : List ℕ)) ∨ (x3 ∈ ([0, 1, 8, 9] : List ℕ) ∧ x4 ∈ ([2, 3, 10] : List ℕ)) ∨ (x3 ∈ ([0, 1, 6, 9] : List ℕ) ∧ x4 ∈ ([2, 3, 11] : List ℕ)) ∨ (x3 ∈ ([0, 1, 7, 9] : List ℕ) ∧ x4 ∈ ([2, 3, 11] : List ℕ)) ∨ (x3 ∈ ([0, 1, 8, 9] : List ℕ) ∧ x4 ∈ ([2, 3, 11] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 7, 8, 11] : List ℕ) ∧ x4 ∈ ([2, 3, 10] : List ℕ))) ∨ (∀ x5 ∈ ((List.range 14).filter (fun w => w ≠ 6 ∧ w ≠ 0 ∧ w ≠ 1)), ((x3 ∈ ([0, 1, 9] : List ℕ) ∧ x5 ∈ ([2, 3, 5, 6, 12] : List ℕ)) ∨ (x3 ∈ ([0, 1, 9] : List ℕ) ∧ x5 ∈ ([2, 3, 4, 5, 6] : List ℕ)) ∨ (x3 ∈ ([0, 1, 9] : List ℕ) ∧ x5 ∈ ([2, 3, 4, 6, 7, 8, 13] : List ℕ)) ∨ (x4 ∈ ([0, 1, 3, 9] : List ℕ) ∧ x5 ∈ ([2, 4, 5, 6, 10, 11] : List ℕ)) ∨ (x1 ∈ ([0, 1, 3, 9, 12] : List ℕ) ∧ x5 ∈ ([2, 4, 5, 6, 10, 11] : List ℕ)) ∨ (x1 ∈ ([0, 1, 3, 7, 9, 12] : List ℕ) ∧ x5 ∈ ([2, 4, 5, 6, 10, 11] : List ℕ)) ∨ (x3 ∈ ([0, 1, 5, 9, 12] : List ℕ) ∧ x5 ∈ ([2, 3, 4, 6, 13] : List ℕ)) ∨ (x5 ∈ ([2, 4, 6, 7, 8, 10, 11, 13] : List ℕ)) ∨ (x3 ∈ ([0, 1, 7, 9] : List ℕ) ∧ x5 ∈ ([2, 3, 5, 6, 12] : List ℕ)) ∨ (x4 ∈ ([0, 1, 3, 5, 9] : List ℕ) ∧ x5 ∈ ([2, 4, 6, 10, 11, 12, 13] : List ℕ)) ∨ (x3 ∈ ([0, 1, 8, 9] : List ℕ) ∧ x5 ∈ ([2, 3, 5, 6, 12] : List ℕ)) ∨ (x3 ∈ ([0, 1, 5, 9] : List ℕ) ∧ x5 ∈ ([2, 3, 4, 6, 12, 13] : List ℕ))) ∨ (∀ x6 ∈ ((List.range 14).filter (fun w => w ≠ 1 ∧ w ≠ 2 ∧ w ≠ 9)), ((x5 ∈ ([2, 3, 4, 6, 13] : List ℕ) ∧ x6 ∈ ([0, 1] : List ℕ)) ∨ (x5 ∈ ([2, 3, 4, 6, 7, 8, 13] : List ℕ) ∧ x6 ∈ ([0, 1] : List ℕ)) ∨ (x5 ∈ ([2, 3, 5, 6, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1] : List ℕ)) ∨ (x5 ∈ ([2, 4, 6, 9, 10, 11, 13] : List ℕ) ∧ x6 ∈ ([0, 1, 3, 5, 12] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 6, 13] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 7] : List ℕ)) ∨ (x5 ∈ ([2, 3, 4, 6, 13] : List ℕ) ∧ x6 ∈ ([0, 1, 5] : List ℕ)) ∨ (x4 ∈ ([2, 3] : List ℕ) ∧ x6 ∈ ([0, 1, 5] : List ℕ)) ∨ (x1 ∈ ([2, 3, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 5] : List ℕ)) ∨ (x1 ∈ ([2, 3, 7, 8, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 5] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 8] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 8] : List ℕ)) ∨ (x1 ∈ ([2, 3, 7, 8, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5, 10, 11] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 6, 10, 11, 13] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 6, 10, 11, 13] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 7, 8, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 6, 10, 11, 13] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x6 ∈ ([0, 1, 6] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 10, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 6] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 11, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 6] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5, 13] : List ℕ) ∧ x6 ∈ ([0, 1, 6] : List ℕ)) ∨ (x1 ∈ ([2, 3, 7, 8, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 6] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x6 ∈ ([0, 1, 6, 13] : List ℕ)) ∨ (x5 ∈ ([2, 3, 5, 6, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 7] : List ℕ)) ∨ (x1 ∈ ([2, 3, 10, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5] : List ℕ)) ∨ (x1 ∈ ([2, 3, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5, 10, 11] : List ℕ)) ∨ (x1 ∈ ([2, 3, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 6] : List ℕ)) ∨ (x1 ∈ ([2, 3, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 6, 13] : List ℕ)) ∨ (x1 ∈ ([2, 3, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 8] : List ℕ)) ∨ (x1 ∈ ([2, 3, 10, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 6, 13] : List ℕ)) ∨ (x1 ∈ ([2, 3, 8, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 6, 13] : List ℕ)) ∨ (x1 ∈ ([2, 3, 7, 8, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 6, 13] : List ℕ)) ∨ (x4 ∈ ([2, 3, 9] : List ℕ) ∧ x6 ∈ ([0, 1, 8] : List ℕ)) ∨ (x5 ∈ ([2, 3, 5, 6, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 8] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 5, 13] : List ℕ)) ∨ (x4 ∈ ([2, 3, 8] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5, 11] : List ℕ)) ∨ (x4 ∈ ([2, 3, 8] : List ℕ) ∧ x6 ∈ ([0, 1, 6, 13] : List ℕ)) ∨ (x4 ∈ ([2, 3, 8] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5, 10, 11] : List ℕ)) ∨ (x5 ∈ ([2, 3, 4, 6, 13] : List ℕ) ∧ x6 ∈ ([0, 1, 5, 12] : List ℕ)) ∨ (x4 ∈ ([2, 3, 7, 8] : List ℕ) ∧ x6 ∈ ([0, 1, 5, 12] : List ℕ)) ∨ (x4 ∈ ([2, 3, 7, 8] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5, 11] : List ℕ)) ∨ (x4 ∈ ([2, 3, 7, 8] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5, 10, 11] : List ℕ)) ∨ (x4 ∈ ([2, 3, 7, 8] : List ℕ) ∧ x6 ∈ ([0, 1, 5, 13] : List ℕ)) ∨ (x5 ∈ ([2, 3, 4, 6, 12, 13] : List ℕ) ∧ x6 ∈ ([0, 1, 5] : List ℕ)) ∨ (x4 ∈ ([2, 3, 10] : List ℕ) ∧ x6 ∈ ([0, 1, 5, 12] : List ℕ)) ∨ (x1 ∈ ([2, 3, 10, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5, 11] : List ℕ)) ∨ (x4 ∈ ([2, 3, 10] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5, 11] : List ℕ)) ∨ (x4 ∈ ([2, 3, 11] : List ℕ) ∧ x6 ∈ ([0, 1, 5, 12] : List ℕ))) ∨ (∀ x7 ∈ ((List.range 14).filter (fun w => w ≠ 13 ∧ w ≠ 5 ∧ w ≠ 6)), ((x0 ∈ ([0, 4, 7, 8, 13] : List ℕ) ∧ x7 ∈ ([0, 4, 7, 8, 13] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8] : List ℕ) ∧ x7 ∈ ([1, 2, 3, 4, 13] : List ℕ)) ∨ (x0 ∈ ([0, 4, 7, 8, 11, 13] : List ℕ) ∧ x7 ∈ ([0, 4, 7, 8, 11, 13] : List ℕ)) ∨ (x5 ∈ ([2, 3, 5, 6, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 13] : List ℕ) ∧ x7 ∈ ([0, 1, 13] : List ℕ)) ∨ (x7 ∈ ([2, 4, 10, 11, 13] : List ℕ)) ∨ (x3 ∈ ([0, 1, 5, 9, 12] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 13] : List ℕ)) ∨ (x3 ∈ ([0, 1, 7, 9] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 13] : List ℕ)) ∨ (x3 ∈ ([0, 1, 8, 9] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 13] : List ℕ)) ∨ (x6 ∈ ([0, 1, 5, 12] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 13] : List ℕ)) ∨ (x7 ∈ ([2, 4, 7, 8, 10, 11, 13] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 9, 13] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 12, 13] : List ℕ)) ∨ (x4 ∈ ([0, 1, 3, 5, 9] : List ℕ) ∧ x7 ∈ ([2, 4, 10, 11, 12, 13] : List ℕ)) ∨ (x6 ∈ ([0, 1, 3, 5, 12] : List ℕ) ∧ x7 ∈ ([2, 4, 9, 10, 11, 13] : List ℕ)) ∨ (x3 ∈ ([0, 1, 4, 9, 12, 13] : List ℕ) ∧ x4 ∈ ([2, 3, 5, 6] : List ℕ) ∧ x5 ∈ ([2, 3, 5, 6] : List ℕ) ∧ x7 ∈ ([0, 1, 4, 9, 12, 13] : List ℕ)) ∨ (x5 ∈ ([2, 3, 5, 6, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 10, 11, 13] : List ℕ) ∧ x7 ∈ ([0, 1, 4, 10, 11, 13] : List ℕ)) ∨ (x1 ∈ ([2, 3, 9, 12, 13] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5] : List ℕ) ∧ x7 ∈ ([2, 3, 9, 12, 13] : List ℕ)) ∨ (x3 ∈ ([0, 1, 6, 9] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 13] : List ℕ)) ∨ (x1 ∈ ([0, 1, 3, 9, 12, 13] : List ℕ) ∧ x5 ∈ ([2, 4, 5, 6, 10, 11] : List ℕ) ∧ x7 ∈ ([0, 1, 3, 9, 12, 13] : List ℕ)) ∨ (x3 ∈ ([0, 1, 9, 13] : List ℕ) ∧ x5 ∈ ([2, 3, 5, 6, 12] : List ℕ) ∧ x7 ∈ ([0, 1, 9, 13] : List ℕ)) ∨ (x0 ∈ ([0, 3, 7, 8, 13] : List ℕ) ∧ x4 ∈ ([0, 3, 7, 8, 13] : List ℕ) ∧ x7 ∈ ([0, 3, 7, 8, 13] : List ℕ)) ∨ (x0 ∈ ([0, 7, 8, 12, 13] : List ℕ) ∧ x1 ∈ ([0, 7, 8, 12, 13] : List ℕ) ∧ x7 ∈ ([0, 7, 8, 12, 13] : List ℕ)) ∨ (x0 ∈ ([0, 3, 7, 8, 12, 13] : List ℕ) ∧ x1 ∈ ([0, 3, 7, 8, 12, 13] : List ℕ) ∧ x7 ∈ ([0, 3, 7, 8, 12, 13] : List ℕ)) ∨ (x0 ∈ ([0, 7, 8, 9, 13] : List ℕ) ∧ x3 ∈ ([0, 7, 8, 9, 13] : List ℕ) ∧ x7 ∈ ([0, 7, 8, 9, 13] : List ℕ)) ∨ (x0 ∈ ([0, 4, 7, 8, 10, 11, 13] : List ℕ) ∧ x7 ∈ ([0, 4, 7, 8, 10, 11, 13] : List ℕ)) ∨ (x0 ∈ ([0, 3, 7, 8, 9, 12, 13] : List ℕ) ∧ x1 ∈ ([0, 3, 7, 8, 9, 12, 13] : List ℕ) ∧ x7 ∈ ([0, 3, 7, 8, 9, 12, 13] : List ℕ))) ∨ (∀ x8 ∈ ((List.range 14).filter (fun w => w ≠ 11 ∧ w ≠ 3 ∧ w ≠ 4)), ((x0 ∈ ([0, 7, 8, 10, 11] : List ℕ) ∧ x8 ∈ ([0, 7, 8, 10, 11] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 13] : List ℕ) ∧ x8 ∈ ([1, 2, 10, 11] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x6 ∈ ([0, 1, 10, 11] : List ℕ) ∧ x8 ∈ ([0, 1, 10, 11] : List ℕ)) ∨ (x8 ∈ ([2, 10, 11] : List ℕ)) ∨ (x0 ∈ ([0, 5, 7, 8, 10, 11] : List ℕ) ∧ x8 ∈ ([0, 5, 7, 8, 10, 11] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 7, 8] : List ℕ) ∧ x8 ∈ ([1, 2, 10, 11] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x6 ∈ ([0, 1, 6, 10, 11] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 10, 11] : List ℕ)) ∨ (x6 ∈ ([0, 1, 4, 5] : List ℕ) ∧ x8 ∈ ([2, 9, 10, 11] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5, 13] : List ℕ) ∧ x6 ∈ ([0, 1, 11] : List ℕ) ∧ x8 ∈ ([0, 1, 11] : List ℕ)) ∨ (x6 ∈ ([0, 1, 5, 11] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 9, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 5, 11] : List ℕ)) ∨ (x8 ∈ ([2, 7, 8, 10, 11] : List ℕ)) ∨ (x0 ∈ ([0, 5, 7, 8, 13] : List ℕ) ∧ x8 ∈ ([1, 2, 6, 10, 11] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5, 13] : List ℕ) ∧ x3 ∈ ([0, 1, 9, 10, 11] : List ℕ) ∧ x8 ∈ ([0, 1, 9, 10, 11] : List ℕ)) ∨ (x6 ∈ ([0, 1, 10, 11] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 9, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 10, 11] : List ℕ)) ∨ (x1 ∈ ([2, 10, 11, 12] : List ℕ) ∧ x8 ∈ ([2, 10, 11, 12] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x6 ∈ ([0, 1, 6, 10, 11, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 10, 11, 13] : List ℕ)) ∨ (x1 ∈ ([0, 1, 9, 10, 11, 12] : List ℕ) ∧ x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x3 ∈ ([0, 1, 9, 10, 11, 12] : List ℕ) ∧ x8 ∈ ([0, 1, 9, 10, 11, 12] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 11, 13] : List ℕ) ∧ x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x8 ∈ ([0, 6, 7, 8, 11, 13] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9, 11, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 9, 11, 13] : List ℕ)) ∨ (x0 ∈ ([0, 7, 8, 9, 11] : List ℕ) ∧ x3 ∈ ([0, 7, 8, 9, 11] : List ℕ) ∧ x8 ∈ ([0, 7, 8, 9, 11] : List ℕ)) ∨ (x6 ∈ ([0, 1, 11] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 12, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 11] : List ℕ)) ∨ (x6 ∈ ([0, 1, 6, 11] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 12, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 11] : List ℕ)) ∨ (x6 ∈ ([0, 1, 6, 11] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 9, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 11] : List ℕ)) ∨ (x6 ∈ ([0, 1, 6, 10, 11] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 9, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 10, 11] : List ℕ)) ∨ (x6 ∈ ([0, 1, 6, 10, 11] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 12, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 10, 11] : List ℕ)) ∨ (x0 ∈ ([0, 7, 8, 9, 10, 11] : List ℕ) ∧ x3 ∈ ([0, 7, 8, 9, 10, 11] : List ℕ) ∧ x8 ∈ ([0, 7, 8, 9, 10, 11] : List ℕ)) ∨ (x3 ∈ ([0, 1, 9, 10, 11] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 9, 10, 11] : List ℕ)) ∨ (x3 ∈ ([0, 1, 6, 9, 10, 11] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 9, 10, 11] : List ℕ)) ∨ (x3 ∈ ([0, 1, 9, 11] : List ℕ) ∧ x5 ∈ ([2, 3, 5, 6, 12] : List ℕ) ∧ x8 ∈ ([0, 1, 9, 11] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 11] : List ℕ) ∧ x7 ∈ ([1, 2, 3, 4, 13] : List ℕ) ∧ x8 ∈ ([0, 6, 7, 8, 11] : List ℕ)) ∨ (x3 ∈ ([0, 1, 6, 9, 11] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 12, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 9, 11] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 10, 11] : List ℕ) ∧ x7 ∈ ([1, 2, 3, 4, 13] : List ℕ) ∧ x8 ∈ ([0, 6, 7, 8, 10, 11] : List ℕ)) ∨ (x3 ∈ ([0, 1, 9, 10, 11] : List ℕ) ∧ x5 ∈ ([2, 3, 5, 6, 12] : List ℕ) ∧ x8 ∈ ([0, 1, 9, 10, 11] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9, 10, 11, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 9, 10, 11, 13] : List ℕ)) ∨ (x1 ∈ ([2, 6, 10, 11, 12] : List ℕ) ∧ x5 ∈ ([2, 6, 10, 11, 12] : List ℕ) ∧ x8 ∈ ([2, 6, 10, 11, 12] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 10, 11] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 12, 13] : List ℕ) ∧ x8 ∈ ([0, 6, 7, 8, 10, 11] : List ℕ)) ∨ (x6 ∈ ([0, 1, 6, 13] : List ℕ) ∧ x8 ∈ ([2, 9, 10, 11] : List ℕ))) ∨ (∀ x9 ∈ ((List.range 14).filter (fun w => w ≠ 4 ∧ w ≠ 5 ∧ w ≠ 13)), ((x9 ∈ ([2, 4, 10, 11] : List ℕ)) ∨ (x0 ∈ ([0, 4, 7, 8] : List ℕ) ∧ x9 ∈ ([0, 4, 7, 8] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8] : List ℕ) ∧ x9 ∈ ([1, 2, 3, 4] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 13] : List ℕ) ∧ x9 ∈ ([1, 2, 3, 4] : List ℕ)) ∨ (x0 ∈ ([0, 4, 7, 8, 11] : List ℕ) ∧ x9 ∈ ([0, 4, 7, 8, 11] : List ℕ)) ∨ (x0 ∈ ([0, 4, 7, 8, 10, 11] : List ℕ) ∧ x9 ∈ ([0, 4, 7, 8, 10, 11] : List ℕ)) ∨ (x5 ∈ ([2, 3, 5, 6, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 10, 11] : List ℕ) ∧ x9 ∈ ([0, 1, 4, 10, 11] : List ℕ)) ∨ (x3 ∈ ([0, 1, 5, 9, 12] : List ℕ) ∧ x9 ∈ ([2, 3, 4] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12, 13] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 6] : List ℕ) ∧ x9 ∈ ([0, 1, 4, 6] : List ℕ)) ∨ (x6 ∈ ([0, 1, 6, 13] : List ℕ) ∧ x9 ∈ ([2, 3, 4, 9] : List ℕ)) ∨ (x0 ∈ ([0, 5, 7, 8, 13] : List ℕ) ∧ x9 ∈ ([1, 2, 3, 4, 6] : List ℕ)) ∨ (x3 ∈ ([0, 1, 4, 9] : List ℕ) ∧ x5 ∈ ([2, 3, 5, 6, 12] : List ℕ) ∧ x9 ∈ ([0, 1, 4, 9] : List ℕ)) ∨ (x9 ∈ ([2, 4, 8, 10, 11] : List ℕ)) ∨ (x9 ∈ ([2, 4, 7, 8, 10, 11] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 13] : List ℕ) ∧ x9 ∈ ([2, 3, 4, 12] : List ℕ)) ∨ (x6 ∈ ([0, 1, 5, 12] : List ℕ) ∧ x9 ∈ ([2, 3, 4, 9] : List ℕ)) ∨ (x0 ∈ ([0, 5, 7, 8, 13] : List ℕ) ∧ x9 ∈ ([2, 3, 4, 9] : List ℕ)) ∨ (x4 ∈ ([0, 1, 3, 7, 9] : List ℕ) ∧ x9 ∈ ([2, 4, 10, 11, 12] : List ℕ)) ∨ (x6 ∈ ([0, 1, 3, 5, 12] : List ℕ) ∧ x9 ∈ ([2, 4, 9, 10, 11] : List ℕ)) ∨ (x3 ∈ ([0, 1, 6, 9] : List ℕ) ∧ x9 ∈ ([2, 3, 4] : List ℕ)) ∨ (x5 ∈ ([2, 5, 6, 10, 11] : List ℕ) ∧ x8 ∈ ([2, 5, 6, 10, 11] : List ℕ) ∧ x9 ∈ ([0, 1, 3, 4, 9] : List ℕ)) ∨ (x2 ∈ ([2, 5, 10, 11, 13] : List ℕ) ∧ x8 ∈ ([2, 5, 10, 11, 13] : List ℕ) ∧ x9 ∈ ([0, 1, 3, 4, 9] : List ℕ)) ∨ (x5 ∈ ([2, 5, 6, 10, 11, 12] : List ℕ) ∧ x8 ∈ ([2, 5, 6, 10, 11, 12] : List ℕ) ∧ x9 ∈ ([0, 1, 3, 4, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12, 13] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 9, 10, 11] : List ℕ) ∧ x9 ∈ ([0, 1, 4, 9, 10, 11] : List ℕ)) ∨ (x2 ∈ ([2, 5, 10, 11, 12, 13] : List ℕ) ∧ x8 ∈ ([2, 5, 10, 11, 12, 13] : List ℕ) ∧ x9 ∈ ([0, 1, 3, 4, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 13] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 9, 12] : List ℕ) ∧ x4 ∈ ([2, 3, 5, 13] : List ℕ) ∧ x9 ∈ ([0, 1, 4, 9, 12] : List ℕ)) ∨ (x3 ∈ ([0, 1, 4, 9, 10, 11] : List ℕ) ∧ x5 ∈ ([2, 3, 5, 6, 12] : List ℕ) ∧ x9 ∈ ([0, 1, 4, 9, 10, 11] : List ℕ)) ∨ (x3 ∈ ([0, 1, 6, 9, 10, 11, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 9, 10, 11, 13] : List ℕ) ∧ x9 ∈ ([2, 3, 4] : List ℕ)) ∨ (x3 ∈ ([0, 1, 6, 9, 10, 11] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 9, 10, 11] : List ℕ) ∧ x9 ∈ ([2, 3, 4, 12] : List ℕ)) ∨ (x3 ∈ ([0, 1, 5, 9, 10, 11, 13] : List ℕ) ∧ x8 ∈ ([0, 1, 5, 9, 10, 11, 13] : List ℕ) ∧ x9 ∈ ([2, 3, 4, 12] : List ℕ)) ∨ (x4 ∈ ([0, 1, 3, 5, 9] : List ℕ) ∧ x9 ∈ ([2, 4, 10, 11, 12] : List ℕ)) ∨ (x5 ∈ ([2, 3, 5, 6, 9, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 10, 11] : List ℕ) ∧ x9 ∈ ([0, 1, 4, 10, 11] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12, 13] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 6, 11] : List ℕ) ∧ x9 ∈ ([0, 1, 4, 6, 11] : List ℕ)) ∨ (x6 ∈ ([0, 1, 6, 10, 11] : List ℕ) ∧ x8 ∈ ([0, 1, 6, 10, 11] : List ℕ) ∧ x9 ∈ ([2, 3, 4, 9] : List ℕ)) ∨ (x0 ∈ ([0, 5, 7, 8, 11, 13] : List ℕ) ∧ x8 ∈ ([0, 5, 7, 8, 11, 13] : List ℕ) ∧ x9 ∈ ([1, 2, 3, 4, 6] : List ℕ)) ∨ (x2 ∈ ([2, 5, 10, 11, 13] : List ℕ) ∧ x8 ∈ ([2, 5, 10, 11, 13] : List ℕ) ∧ x9 ∈ ([0, 1, 3, 4, 6, 9] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12, 13] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 6, 10, 11] : List ℕ) ∧ x9 ∈ ([0, 1, 4, 6, 10, 11] : List ℕ))) ∨ (∀ x10 ∈ ((List.range 14).filter (fun w => w ≠ 10 ∧ w ≠ 3 ∧ w ≠ 11)), ((x0 ∈ ([0, 7, 8, 10] : List ℕ) ∧ x10 ∈ ([0, 7, 8, 10] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 7, 8, 11] : List ℕ) ∧ x10 ∈ ([1, 2, 10] : List ℕ)) ∨ (x2 ∈ ([2, 3, 5, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 10] : List ℕ) ∧ x10 ∈ ([0, 1, 10] : List ℕ)) ∨ (x10 ∈ ([2, 10] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 4, 5, 10] : List ℕ) ∧ x10 ∈ ([0, 1, 4, 5, 10] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x6 ∈ ([0, 1, 6, 10] : List ℕ) ∧ x10 ∈ ([0, 1, 6, 10] : List ℕ)) ∨ (x10 ∈ ([2, 7, 8, 10] : List ℕ)) ∨ (x6 ∈ ([0, 1, 10] : List ℕ) ∧ x9 ∈ ([2, 3, 4, 9] : List ℕ) ∧ x10 ∈ ([0, 1, 10] : List ℕ)) ∨ (x0 ∈ ([0, 3, 5, 7, 8, 11, 12] : List ℕ) ∧ x10 ∈ ([1, 2, 4, 6, 10, 13] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x3 ∈ ([0, 1, 9, 10] : List ℕ) ∧ x10 ∈ ([0, 1, 9, 10] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 5, 9, 10] : List ℕ) ∧ x10 ∈ ([0, 1, 5, 9, 10] : List ℕ)) ∨ (x2 ∈ ([2, 5, 10, 12] : List ℕ) ∧ x10 ∈ ([2, 5, 10, 12] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9, 10] : List ℕ) ∧ x10 ∈ ([0, 1, 6, 9, 10] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 10] : List ℕ) ∧ x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x10 ∈ ([0, 6, 7, 8, 10] : List ℕ)) ∨ (x6 ∈ ([0, 1, 4, 5, 11] : List ℕ) ∧ x10 ∈ ([2, 9, 10] : List ℕ)) ∨ (x0 ∈ ([0, 4, 5, 7, 8, 11] : List ℕ) ∧ x10 ∈ ([2, 9, 10] : List ℕ)) ∨ (x0 ∈ ([0, 5, 7, 8, 10] : List ℕ) ∧ x10 ∈ ([0, 5, 7, 8, 10] : List ℕ)) ∨ (x6 ∈ ([0, 1, 5, 12] : List ℕ) ∧ x10 ∈ ([2, 9, 10] : List ℕ)) ∨ (x6 ∈ ([0, 1, 3, 5, 12] : List ℕ) ∧ x10 ∈ ([2, 9, 10] : List ℕ)) ∨ (x3 ∈ ([0, 1, 9, 10] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 13] : List ℕ) ∧ x10 ∈ ([0, 1, 9, 10] : List ℕ)) ∨ (x0 ∈ ([0, 6, 7, 8, 10] : List ℕ) ∧ x7 ∈ ([2, 3, 4, 13] : List ℕ) ∧ x10 ∈ ([0, 6, 7, 8, 10] : List ℕ)) ∨ (x1 ∈ ([2, 10, 12] : List ℕ) ∧ x10 ∈ ([2, 10, 12] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9, 10, 13] : List ℕ) ∧ x10 ∈ ([0, 1, 6, 9, 10, 13] : List ℕ)) ∨ (x1 ∈ ([2, 3, 11, 12] : List ℕ) ∧ x3 ∈ ([0, 1, 4, 5, 9, 10] : List ℕ) ∧ x10 ∈ ([0, 1, 4, 5, 9, 10] : List ℕ)) ∨ (x0 ∈ ([0, 5, 7, 8, 10, 12] : List ℕ) ∧ x10 ∈ ([0, 5, 7, 8, 10, 12] : List ℕ)) ∨ (x3 ∈ ([0, 1, 5, 9, 10, 12] : List ℕ) ∧ x4 ∈ ([2, 3, 11] : List ℕ) ∧ x10 ∈ ([0, 1, 5, 9, 10, 12] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9, 10] : List ℕ) ∧ x10 ∈ ([0, 1, 6, 9, 10] : List ℕ)) ∨ (x2 ∈ ([2, 3, 4, 5] : List ℕ) ∧ x3 ∈ ([0, 1, 6, 9, 10, 13] : List ℕ) ∧ x10 ∈ ([0, 1, 6, 9, 10, 13] : List ℕ))) ∨ (∀ x11 ∈ ((List.range 14).filter (fun w => w ≠ 0 ∧ w ≠ 1 ∧ w ≠ 7)), ((x9 ∈ ([2, 3, 4, 12] : List ℕ) ∧ x11 ∈ ([0, 5, 13] : List ℕ))) ∨ (∀ x12 ∈ ((List.range 14).filter (fun w => w ≠ 2 ∧ w ≠ 3 ∧ w ≠ 10)), ((x2 ∈ ([2, 5, 13] : List ℕ) ∧ x9 ∈ ([0, 1, 3, 4, 9] : List ℕ) ∧ x12 ∈ ([2, 5, 13] : List ℕ))) ∨ (∀ x13 ∈ ((List.range 14).filter (fun w => w ≠ 7 ∧ w ≠ 1 ∧ w ≠ 8)), ((x13 ∈ ([0, 7] : List ℕ))))))))))))))))) := by
    set_option maxRecDepth 100000 in
    set_option synthInstance.maxSize 10000000 in
    set_option synthInstance.maxHeartbeats 0 in
    decide +kernel
  rcases key a8 m8 with hq | key
  · rcases hq with hq | hq | hq
    · have r0 := hq
      refine walks M 0 2 [0, 7, 8] [1, 2, 3, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 0 2 [0, 3, 5, 7, 8, 12] [1, 2, 4, 6, 10, 11, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 0 2 [0, 3, 5, 7, 8, 9, 12] [1, 2, 4, 6, 10, 11, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
  rcases key a12 m12 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8, 10, 11] [1, 2, 3, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 5, 7, 8, 13] [1, 2, 3, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8, 11] [2, 3, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8] [2, 3, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 13] [2, 3, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8, 10, 11] [2, 3, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 13] [2, 3, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8, 10, 11] [1, 2, 3, 6, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 13] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
  rcases key a5 m5 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 6, 7, 8, 13] [1, 2, 3, 5, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8] [2, 3, 4, 5, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 6, 7, 8, 13] [2, 3, 5, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 6, 7, 8, 11, 13] [2, 3, 5, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 9, 12] [2, 4, 5, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 13] [2, 3, 5, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 13] [2, 3, 5, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8] [2, 3, 5, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 6, 9, 12] [2, 4, 5, 7, 8, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 6, 7, 8, 11, 13] [1, 2, 3, 5, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 6, 7, 8, 11, 13] [2, 3, 5, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 6, 7, 8, 10, 11, 13] [2, 3, 5, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 7, 9, 12] [2, 4, 5, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 6, 7, 8, 10, 11, 13] [1, 2, 3, 5, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 9, 12] [2, 4, 5, 10, 11, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 6, 9, 12, 13] [2, 4, 5, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 6, 7, 8, 11, 13] [2, 3, 5, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
  rcases key a9 m9 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 9] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 9] [2, 3, 5, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 7, 8, 9] [1, 2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9] [2, 3, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9] [2, 3, 5, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 7, 9] [2, 3, 5, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8, 9] [2, 3, 5, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9, 10, 11] [2, 3, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9] [2, 3, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9] [2, 3, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 7, 9] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8, 9] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9] [2, 3, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9] [2, 3, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 7, 9] [2, 3, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 13] [2, 3, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 9] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 9] [2, 3, 5, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8, 9] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 9, 13] [2, 3, 5, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 9, 13] [2, 3, 5, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9, 13] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 13] [2, 3, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8, 9] [2, 3, 4, 5, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9] [2, 3, 5, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 9, 10, 11, 13] [2, 3, 5, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 9, 10, 11, 13] [2, 3, 5, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9, 11] [2, 3, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 9, 11, 13] [2, 3, 5, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 7, 9] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
  rcases key a3 m3 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8] [2, 3] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8] [1, 2, 3, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9, 12] [2, 3, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 5, 7, 8, 13] [1, 2, 3, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9, 12] [2, 3, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9, 12] [2, 3, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8, 10, 11] [1, 2, 3, 6, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9] [2, 3, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 13] [2, 3, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9, 11] [2, 3, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 7, 9] [2, 3, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9, 10, 11] [2, 3, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8] [1, 2, 3] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9, 11] [2, 3, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9, 10, 11] [2, 3, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9] [2, 3, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 13] [2, 3, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 9] [2, 4, 5, 10, 11, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 9] [2, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 9] [2, 4, 5, 7, 8, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 6, 9, 13] [2, 4, 5, 8, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 6, 9, 13] [2, 4, 5, 7, 8, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 5, 7, 8, 13] [2, 3, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8] [2, 3, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9, 11] [2, 3, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 9, 12, 13] [2, 3, 5, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r2⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 9, 12, 13] [2, 3, 5, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r2⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 7, 9] [2, 3, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9] [2, 3, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8, 9] [2, 3, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9] [2, 3, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 7, 9] [2, 3, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8, 9] [2, 3, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8, 11] [2, 3, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
  rcases key a6 m6 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 9] [2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 9] [2, 3, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 9] [2, 3, 4, 6, 7, 8, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 9] [2, 4, 5, 6, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 9, 12] [2, 4, 5, 6, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 7, 9, 12] [2, 4, 5, 6, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9, 12] [2, 3, 4, 6, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 0 2 [0, 1, 3, 5, 9, 12] [2, 4, 6, 7, 8, 10, 11, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 7, 9] [2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 5, 9] [2, 4, 6, 10, 11, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8, 9] [2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9] [2, 3, 4, 6, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
  rcases key a1 m1 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1] [2, 3, 4, 6, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1] [2, 3, 4, 6, 7, 8, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1] [2, 3, 5, 6, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 5, 12] [2, 4, 6, 9, 10, 11, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 13] [2, 3, 5, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 7] [2, 3, 5, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5] [2, 3, 4, 6, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5] [2, 3] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5] [2, 3, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5] [2, 3, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8] [2, 3, 5, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8] [2, 3, 5, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 10, 11] [2, 3, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 10, 11, 13] [2, 3, 5, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 10, 11, 13] [2, 3, 5, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 10, 11, 13] [2, 3, 5, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6] [2, 3, 5, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6] [2, 3, 5, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6] [2, 3, 4, 5, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6] [2, 3, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 13] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 7] [2, 3, 5, 6, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5] [2, 3, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 10, 11] [2, 3, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6] [2, 3, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 13] [2, 3, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8] [2, 3, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 13] [2, 3, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 13] [2, 3, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 13] [2, 3, 7, 8, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8] [2, 3, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8] [2, 3, 5, 6, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 13] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 11] [2, 3, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 13] [2, 3, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 10, 11] [2, 3, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 12] [2, 3, 4, 6, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 12] [2, 3, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 11] [2, 3, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 10, 11] [2, 3, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 13] [2, 3, 7, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5] [2, 3, 4, 6, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 12] [2, 3, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 11] [2, 3, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 11] [2, 3, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨3, (h 10 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 12] [2, 3, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
  rcases key a13 m13 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 7, 8, 13] [1, 2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a13, ha13, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8] [1, 2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 7, 8, 11, 13] [1, 2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 13] [2, 3, 5, 6, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨a13, ha13, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 0 2 [0, 1, 3, 5, 9, 12] [2, 4, 10, 11, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9, 12] [2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 7, 9] [2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 8, 9] [2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 8 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 12] [2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · have r0 := hq
      refine walks M 0 2 [0, 1, 3, 5, 9, 12] [2, 4, 7, 8, 10, 11, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8] [2, 3, 4, 9, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8] [2, 3, 4, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 5, 9] [2, 4, 10, 11, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 5, 12] [2, 4, 9, 10, 11, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2, r3⟩ := hq
      refine walks M 0 2 [0, 1, 4, 9, 12, 13] [2, 3, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r3⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r2⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 10, 11, 13] [2, 3, 5, 6, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5] [2, 3, 9, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
        · exact ⟨a13, ha13, r2⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9] [2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 3, 9, 12, 13] [2, 4, 5, 6, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
        · exact ⟨a13, ha13, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 9, 13] [2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨a13, ha13, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 3, 7, 8, 13] [1, 2, 4, 5, 6, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a13, ha13, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 7, 8, 12, 13] [1, 2, 3, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a12, ha12, r1⟩
        · exact ⟨a13, ha13, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 3, 7, 8, 12, 13] [1, 2, 4, 5, 6, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a12, ha12, r1⟩
        · exact ⟨a13, ha13, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 7, 8, 9, 13] [1, 2, 3, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨a13, ha13, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 7, 8, 10, 11, 13] [1, 2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 3, 7, 8, 9, 12, 13] [1, 2, 4, 5, 6, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
        · exact ⟨a13, ha13, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
  rcases key a11 m11 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 7, 8, 10, 11] [1, 2, 3, 4, 6, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 13] [1, 2, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 10, 11] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · have r0 := hq
      refine walks M 0 2 [0, 1, 3, 5, 9, 12] [2, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 5, 7, 8, 10, 11] [1, 2, 3, 4, 6, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8] [1, 2, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 10, 11] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5] [2, 9, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 11] [2, 3, 4, 5, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 5, 11] [2, 3, 4, 9, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · have r0 := hq
      refine walks M 0 2 [0, 1, 3, 5, 9, 12] [2, 7, 8, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 5, 7, 8, 13] [1, 2, 6, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 9, 10, 11] [2, 3, 4, 5, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 10, 11] [2, 3, 4, 9, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 4, 5, 9] [2, 10, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 10, 11, 13] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1, r2, r3⟩ := hq
      refine walks M 0 2 [0, 1, 9, 10, 11, 12] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r2⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r3⟩
        · exact ⟨a12, ha12, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 11, 13] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a11, ha11, r2⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 11, 13] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨a11, ha11, r2⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 7, 8, 9, 11] [1, 2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 11] [2, 3, 4, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 11] [2, 3, 4, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 11] [2, 3, 4, 9, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 10, 11] [2, 3, 4, 9, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 10, 11] [2, 3, 4, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 7, 8, 9, 10, 11] [1, 2, 3, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 9, 10, 11] [2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 10, 11] [2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 9, 11] [2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 11] [1, 2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 11] [2, 3, 4, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 10, 11] [1, 2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 9, 10, 11] [2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 10, 11, 13] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 3, 4, 5, 9] [2, 6, 10, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 10, 11] [2, 3, 4, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 13] [2, 9, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
  rcases key a4 m4 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · have r0 := hq
      refine walks M 0 2 [0, 1, 3, 5, 9, 12] [2, 4, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a4, ha4, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 7, 8] [1, 2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8] [1, 2, 3, 4] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 13] [1, 2, 3, 4] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 7, 8, 11] [1, 2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 7, 8, 10, 11] [1, 2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 10, 11] [2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9, 12] [2, 3, 4] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6] [2, 3, 5, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 13] [2, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 5, 7, 8, 13] [1, 2, 3, 4, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 9] [2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 0 2 [0, 1, 3, 5, 9, 12] [2, 4, 8, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a4, ha4, r0⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 0 2 [0, 1, 3, 5, 9, 12] [2, 4, 7, 8, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a4, ha4, r0⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 13] [2, 3, 4, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 12] [2, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 5, 7, 8, 13] [2, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 7, 9] [2, 4, 10, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨1, (h 7 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 5, 12] [2, 4, 9, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9] [2, 3, 4] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 3, 4, 9] [2, 5, 6, 10, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 3, 4, 9] [2, 5, 10, 11, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 3, 4, 9] [2, 5, 6, 10, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 9, 10, 11] [2, 3, 5, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 3, 4, 9] [2, 5, 10, 11, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2, r3⟩ := hq
      refine walks M 0 2 [0, 1, 4, 9, 12] [2, 3, 5, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a4, ha4, r3⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r2⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 9, 10, 11] [2, 3, 5, 6, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 10, 11, 13] [2, 3, 4] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 10, 11] [2, 3, 4, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9, 10, 11, 13] [2, 3, 4, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 5, 9] [2, 4, 10, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 10, 11] [2, 3, 5, 6, 9, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 11] [2, 3, 5, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 10, 11] [2, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 5, 7, 8, 11, 13] [1, 2, 3, 4, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a11, ha11, r1⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 3, 4, 6, 9] [2, 5, 10, 11, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨a11, ha11, r1⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 6, 10, 11] [2, 3, 5, 12, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨a4, ha4, r2⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨11, (h 10 (by norm_num)).1 11 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
  rcases key a10 m10 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 7, 8, 10] [1, 2, 3, 4, 6, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a10, ha10, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8, 11] [1, 2, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a10, ha10, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 10] [2, 3, 5, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 0 2 [0, 1, 3, 5, 9, 12] [2, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a10, ha10, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 10] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 10] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r1⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · have r0 := hq
      refine walks M 0 2 [0, 1, 3, 5, 9, 12] [2, 7, 8, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨2, (h 8 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a10, ha10, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 10] [2, 3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a4, ha4, r1⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 3, 5, 7, 8, 11, 12] [1, 2, 4, 6, 10, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a10, ha10, r1⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 9, 10] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9, 10] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 4, 6, 9, 13] [2, 5, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
        · exact ⟨a10, ha10, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 10] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 10] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 11] [2, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a10, ha10, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 4, 5, 7, 8, 11] [2, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨4, (h 11 (by norm_num)).1 4 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a10, ha10, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 5, 7, 8, 10] [1, 2, 3, 4, 6, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a10, ha10, r1⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 5, 12] [2, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a10, ha10, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 5, 12] [2, 9, 10] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a1, ha1, r0⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨a10, ha10, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 9, 10] [2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 6, 7, 8, 10] [2, 3, 4, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨a13, ha13, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 1, 3, 4, 5, 9] [2, 10, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨10, (h 2 (by norm_num)).1 10 (by decide), by decide⟩
        · exact ⟨a10, ha10, r1⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 10, 13] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨a10, ha10, r2⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 4, 5, 9, 10] [2, 3, 11, 12] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨12, (h 3 (by norm_num)).1 12 (by decide), by decide⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a12, ha12, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 0 2 [0, 5, 7, 8, 10, 12] [1, 2, 3, 4, 6, 13] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨a10, ha10, r1⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨13, (h 4 (by norm_num)).1 13 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 5, 9, 10, 12] [2, 3, 11] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
        · exact ⟨a10, ha10, r2⟩
        · exact ⟨5, (h 12 (by norm_num)).1 5 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r1⟩
        · exact ⟨3, (h 11 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 10] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨a10, ha10, r2⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
    · obtain ⟨r0, r1, r2⟩ := hq
      refine walks M 0 2 [0, 1, 6, 9, 10, 13] [2, 3, 4, 5] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨0, (h 6 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
        · exact ⟨a10, ha10, r2⟩
        · exact ⟨6, (h 13 (by norm_num)).1 6 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨a5, ha5, r0⟩
  rcases key a0 m0 with hq | key
  · obtain ⟨r0, r1⟩ := hq
    refine walks M 0 2 [0, 5, 13] [2, 3, 4, 12] (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨a0, ha0, r1⟩
      · exact ⟨0, (h 5 (by norm_num)).1 0 (by decide), by decide⟩
      · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
      · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
      · exact ⟨a4, ha4, r0⟩
      · exact ⟨4, (h 12 (by norm_num)).1 4 (by decide), by decide⟩
  rcases key a2 m2 with hq | key
  · obtain ⟨r0, r1, r2⟩ := hq
    refine walks M 0 2 [0, 1, 3, 4, 9] [2, 5, 13] (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, (h 0 (by norm_num)).1 1 (by decide), by decide⟩
      · exact ⟨9, (h 1 (by norm_num)).1 9 (by decide), by decide⟩
      · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
      · exact ⟨a4, ha4, r1⟩
      · exact ⟨3, (h 9 (by norm_num)).1 3 (by decide), by decide⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨a2, ha2, r2⟩
      · exact ⟨a5, ha5, r0⟩
      · exact ⟨5, (h 13 (by norm_num)).1 5 (by decide), by decide⟩
  have hq := key a7 m7
  have r0 := hq
  refine walks M 0 2 [0, 7] [1, 2, 3, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨7, (h 0 (by norm_num)).1 7 (by decide), by decide⟩
    · exact ⟨a7, ha7, r0⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, (h 1 (by norm_num)).1 2 (by decide), by decide⟩
    · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
    · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
    · exact ⟨5, (h 4 (by norm_num)).1 5 (by decide), by decide⟩
    · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
    · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
