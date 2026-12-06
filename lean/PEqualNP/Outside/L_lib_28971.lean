import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28971_aux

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

end PEqualNP.Outside.L_lib_28971_aux

set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_28971_aux in
theorem PEqualNP.Outside.L_lib_28971 :
    let N : List (List ℕ) := [[5, 6], [7, 8], [1, 3], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 2]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen h

  obtain ⟨a0, ha0, ha0n1, ha0n2⟩ := extra2 (M.getD 0 []) 5 6 (h 0 (by norm_num)).2.2
  have m0 : a0 ∈ ((List.range 10).filter (fun w => w ≠ 0 ∧ w ≠ 5 ∧ w ≠ 6)) := memL a0 0 10 5 6 ((h 0 (by norm_num)).2.1 a0 ha0).1 ((h 0 (by norm_num)).2.1 a0 ha0).2 ha0n1 ha0n2
  obtain ⟨a1, ha1, ha1n1, ha1n2⟩ := extra2 (M.getD 1 []) 7 8 (h 1 (by norm_num)).2.2
  have m1 : a1 ∈ ((List.range 10).filter (fun w => w ≠ 1 ∧ w ≠ 7 ∧ w ≠ 8)) := memL a1 1 10 7 8 ((h 1 (by norm_num)).2.1 a1 ha1).1 ((h 1 (by norm_num)).2.1 a1 ha1).2 ha1n1 ha1n2
  obtain ⟨a2, ha2, ha2n1, ha2n2⟩ := extra2 (M.getD 2 []) 1 3 (h 2 (by norm_num)).2.2
  have m2 : a2 ∈ ((List.range 10).filter (fun w => w ≠ 2 ∧ w ≠ 1 ∧ w ≠ 3)) := memL a2 2 10 1 3 ((h 2 (by norm_num)).2.1 a2 ha2).1 ((h 2 (by norm_num)).2.1 a2 ha2).2 ha2n1 ha2n2
  obtain ⟨a3, ha3, ha3n1, ha3n2⟩ := extra2 (M.getD 3 []) 0 4 (h 3 (by norm_num)).2.2
  have m3 : a3 ∈ ((List.range 10).filter (fun w => w ≠ 3 ∧ w ≠ 0 ∧ w ≠ 4)) := memL a3 3 10 0 4 ((h 3 (by norm_num)).2.1 a3 ha3).1 ((h 3 (by norm_num)).2.1 a3 ha3).2 ha3n1 ha3n2
  obtain ⟨a4, ha4, ha4n1, ha4n2⟩ := extra2 (M.getD 4 []) 0 9 (h 4 (by norm_num)).2.2
  have m4 : a4 ∈ ((List.range 10).filter (fun w => w ≠ 4 ∧ w ≠ 0 ∧ w ≠ 9)) := memL a4 4 10 0 9 ((h 4 (by norm_num)).2.1 a4 ha4).1 ((h 4 (by norm_num)).2.1 a4 ha4).2 ha4n1 ha4n2
  obtain ⟨a6, ha6, ha6n1, ha6n2⟩ := extra2 (M.getD 6 []) 1 2 (h 6 (by norm_num)).2.2
  have m6 : a6 ∈ ((List.range 10).filter (fun w => w ≠ 6 ∧ w ≠ 1 ∧ w ≠ 2)) := memL a6 6 10 1 2 ((h 6 (by norm_num)).2.1 a6 ha6).1 ((h 6 (by norm_num)).2.1 a6 ha6).2 ha6n1 ha6n2
  obtain ⟨a8, ha8, ha8n1, ha8n2⟩ := extra2 (M.getD 8 []) 3 4 (h 8 (by norm_num)).2.2
  have m8 : a8 ∈ ((List.range 10).filter (fun w => w ≠ 8 ∧ w ≠ 3 ∧ w ≠ 4)) := memL a8 8 10 3 4 ((h 8 (by norm_num)).2.1 a8 ha8).1 ((h 8 (by norm_num)).2.1 a8 ha8).2 ha8n1 ha8n2
  obtain ⟨a9, ha9, ha9n1, ha9n2⟩ := extra2 (M.getD 9 []) 0 2 (h 9 (by norm_num)).2.2
  have m9 : a9 ∈ ((List.range 10).filter (fun w => w ≠ 9 ∧ w ≠ 0 ∧ w ≠ 2)) := memL a9 9 10 0 2 ((h 9 (by norm_num)).2.1 a9 ha9).1 ((h 9 (by norm_num)).2.1 a9 ha9).2 ha9n1 ha9n2
  have key : (∀ x0 ∈ ((List.range 10).filter (fun w => w ≠ 8 ∧ w ≠ 3 ∧ w ≠ 4)), False ∨ (∀ x1 ∈ ((List.range 10).filter (fun w => w ≠ 9 ∧ w ≠ 0 ∧ w ≠ 2)), ((x1 ∈ ([4, 8, 9] : List ℕ)) ∨ (x1 ∈ ([4, 7, 9] : List ℕ)) ∨ (x1 ∈ ([1, 4, 7, 9] : List ℕ)) ∨ (x0 ∈ ([0, 1, 2, 5, 7, 8] : List ℕ) ∧ x1 ∈ ([3, 4, 9] : List ℕ)) ∨ (x0 ∈ ([1, 2, 6, 7, 8] : List ℕ) ∧ x1 ∈ ([3, 4, 9] : List ℕ)) ∨ (x1 ∈ ([1, 4, 5, 7, 9] : List ℕ)) ∨ (x1 ∈ ([1, 4, 6, 7, 9] : List ℕ))) ∨ (∀ x2 ∈ ((List.range 10).filter (fun w => w ≠ 3 ∧ w ≠ 0 ∧ w ≠ 4)), ((x2 ∈ ([2, 3, 6] : List ℕ)) ∨ (x2 ∈ ([2, 3, 8] : List ℕ)) ∨ (x2 ∈ ([2, 3, 9] : List ℕ))) ∨ (∀ x3 ∈ ((List.range 10).filter (fun w => w ≠ 6 ∧ w ≠ 1 ∧ w ≠ 2)), ((x2 ∈ ([1, 2, 3, 7] : List ℕ) ∧ x3 ∈ ([0, 4, 5, 6] : List ℕ)) ∨ (x2 ∈ ([1, 2, 3, 5, 7] : List ℕ) ∧ x3 ∈ ([0, 4, 6] : List ℕ)) ∨ (x0 ∈ ([1, 2, 7, 8, 9] : List ℕ) ∧ x3 ∈ ([0, 4, 5, 6] : List ℕ)) ∨ (x0 ∈ ([1, 2, 7, 8, 9] : List ℕ) ∧ x3 ∈ ([0, 3, 4, 5, 6] : List ℕ)) ∨ (x2 ∈ ([1, 2, 3, 8] : List ℕ) ∧ x3 ∈ ([0, 4, 5, 6, 7] : List ℕ)) ∨ (x2 ∈ ([1, 2, 3, 5, 8] : List ℕ) ∧ x3 ∈ ([0, 4, 6, 7] : List ℕ)) ∨ (x0 ∈ ([1, 2, 8, 9] : List ℕ) ∧ x3 ∈ ([0, 3, 4, 5, 6, 7] : List ℕ)) ∨ (x2 ∈ ([1, 2, 3, 7] : List ℕ) ∧ x3 ∈ ([0, 4, 5, 6, 8] : List ℕ)) ∨ (x2 ∈ ([1, 2, 3, 5, 7] : List ℕ) ∧ x3 ∈ ([0, 4, 6, 8] : List ℕ)) ∨ (x2 ∈ ([1, 2, 3, 7, 9] : List ℕ) ∧ x3 ∈ ([0, 4, 5, 6, 8] : List ℕ)) ∨ (x2 ∈ ([1, 2, 3, 7] : List ℕ) ∧ x3 ∈ ([0, 4, 5, 6, 9] : List ℕ)) ∨ (x2 ∈ ([1, 2, 3, 5, 7] : List ℕ) ∧ x3 ∈ ([0, 4, 6, 9] : List ℕ))) ∨ (∀ x4 ∈ ((List.range 10).filter (fun w => w ≠ 0 ∧ w ≠ 5 ∧ w ≠ 6)), False ∨ (∀ x5 ∈ ((List.range 10).filter (fun w => w ≠ 4 ∧ w ≠ 0 ∧ w ≠ 9)), ((x5 ∈ ([4, 8] : List ℕ)) ∨ (x5 ∈ ([1, 4, 7] : List ℕ))) ∨ (∀ x6 ∈ ((List.range 10).filter (fun w => w ≠ 2 ∧ w ≠ 1 ∧ w ≠ 3)), False ∨ (∀ x7 ∈ ((List.range 10).filter (fun w => w ≠ 1 ∧ w ≠ 7 ∧ w ≠ 8)), ((x1 ∈ ([3, 4, 9] : List ℕ) ∧ x7 ∈ ([0, 1, 2, 5] : List ℕ))))))))))) := by
    set_option maxRecDepth 100000 in
    set_option synthInstance.maxSize 10000000 in
    set_option synthInstance.maxHeartbeats 0 in
    decide +kernel
  rcases key a8 m8 with hq | key
  · exact hq.elim
  rcases key a9 m9 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq
    · have r0 := hq
      refine walks M 2 4 [0, 1, 2, 3, 5, 7] [4, 8, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨0, (h 3 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨3, (h 7 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨9, (h 4 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 8 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
    · have r0 := hq
      refine walks M 2 4 [0, 1, 2, 3, 5, 8] [4, 7, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨8, (h 1 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨0, (h 3 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨3, (h 8 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨9, (h 4 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 7 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
    · have r0 := hq
      refine walks M 2 4 [0, 2, 3, 5] [1, 4, 7, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨0, (h 3 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨9, (h 4 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨4, (h 7 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [0, 1, 2, 5, 7, 8] [3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨9, (h 4 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 6, 7, 8] [3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨9, (h 4 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨a9, ha9, r1⟩
    · have r0 := hq
      refine walks M 2 4 [0, 2, 3, 6] [1, 4, 5, 7, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 0 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨0, (h 3 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨9, (h 4 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨4, (h 7 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
    · have r0 := hq
      refine walks M 2 4 [0, 2, 3, 5] [1, 4, 6, 7, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨0, (h 3 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨9, (h 4 (by norm_num)).1 9 (by decide), by decide⟩
        · exact ⟨1, (h 6 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨4, (h 7 (by norm_num)).1 4 (by decide), by decide⟩
        · exact ⟨a9, ha9, r0⟩
  rcases key a3 m3 with hq | key
  · rcases hq with hq | hq | hq
    · have r0 := hq
      refine walks M 2 4 [2, 3, 6] [0, 1, 4, 5, 7] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨2, (h 6 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨4, (h 7 (by norm_num)).1 4 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 2 4 [2, 3, 8] [0, 1, 4, 5, 7] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨3, (h 8 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨4, (h 7 (by norm_num)).1 4 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 2 4 [2, 3, 9] [0, 1, 4, 5, 7] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨4, (h 7 (by norm_num)).1 4 (by decide), by decide⟩
  rcases key a6 m6 with hq | key
  · rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 3, 7] [0, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨3, (h 7 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 3, 5, 7] [0, 4, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨3, (h 7 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨6, (h 0 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 7, 8, 9] [0, 3, 4, 5, 6] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨8, (h 7 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 3 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 3, 8] [0, 4, 5, 6, 7] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨8, (h 1 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨3, (h 8 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨4, (h 7 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 3, 5, 8] [0, 4, 6, 7] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨8, (h 1 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨3, (h 8 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 0 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨4, (h 7 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 8, 9] [0, 3, 4, 5, 6, 7] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨8, (h 1 (by norm_num)).1 8 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a8, ha8, r0⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 3 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨3, (h 7 (by norm_num)).1 3 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 3, 7] [0, 4, 5, 6, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨3, (h 7 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨4, (h 8 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 3, 5, 7] [0, 4, 6, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨3, (h 7 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 0 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨4, (h 8 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 3, 7, 9] [0, 4, 5, 6, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨3, (h 7 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨2, (h 9 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨4, (h 8 (by norm_num)).1 4 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 3, 7] [0, 4, 5, 6, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨3, (h 7 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨6, (h 5 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨0, (h 9 (by norm_num)).1 0 (by decide), by decide⟩
    · obtain ⟨r0, r1⟩ := hq
      refine walks M 2 4 [1, 2, 3, 5, 7] [0, 4, 6, 9] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨a3, ha3, r0⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨3, (h 7 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨6, (h 0 (by norm_num)).1 6 (by decide), by decide⟩
        · exact ⟨0, (h 4 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨a6, ha6, r1⟩
        · exact ⟨0, (h 9 (by norm_num)).1 0 (by decide), by decide⟩
  rcases key a0 m0 with hq | key
  · exact hq.elim
  rcases key a4 m4 with hq | key
  · rcases hq with hq | hq
    · have r0 := hq
      refine walks M 2 4 [0, 1, 2, 3, 5, 7] [4, 8] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨0, (h 3 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
        · exact ⟨3, (h 7 (by norm_num)).1 3 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨a4, ha4, r0⟩
        · exact ⟨4, (h 8 (by norm_num)).1 4 (by decide), by decide⟩
    · have r0 := hq
      refine walks M 2 4 [0, 2, 3, 5] [1, 4, 7] (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
        · exact ⟨3, (h 2 (by norm_num)).1 3 (by decide), by decide⟩
        · exact ⟨0, (h 3 (by norm_num)).1 0 (by decide), by decide⟩
        · exact ⟨2, (h 5 (by norm_num)).1 2 (by decide), by decide⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨7, (h 1 (by norm_num)).1 7 (by decide), by decide⟩
        · exact ⟨a4, ha4, r0⟩
        · exact ⟨4, (h 7 (by norm_num)).1 4 (by decide), by decide⟩
  rcases key a2 m2 with hq | key
  · exact hq.elim
  have hq := key a1 m1
  obtain ⟨r0, r1⟩ := hq
  refine walks M 2 4 [0, 1, 2, 5] [3, 4, 9] (by decide) (by decide) (by decide) ?_ ?_
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨5, (h 0 (by norm_num)).1 5 (by decide), by decide⟩
    · exact ⟨a1, ha1, r1⟩
    · exact ⟨1, (h 2 (by norm_num)).1 1 (by decide), by decide⟩
    · exact ⟨1, (h 5 (by norm_num)).1 1 (by decide), by decide⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨4, (h 3 (by norm_num)).1 4 (by decide), by decide⟩
    · exact ⟨9, (h 4 (by norm_num)).1 9 (by decide), by decide⟩
    · exact ⟨a9, ha9, r0⟩
