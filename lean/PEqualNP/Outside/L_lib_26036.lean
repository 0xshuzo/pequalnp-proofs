import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26036

theorem cnt_le (W : List (List (List ℕ))) (K : ℕ)
    (hb : ∀ a : ℕ, a < W.length → ∀ t : ℕ, t < (W.getD a []).length →
      ((W.getD a []).getD t []).getD 0 0 < K ∧ ((W.getD a []).getD t []).getD 1 0 < 3 ∧
      ((W.getD a []).getD t []).getD 2 0 < 3)
    (hc : ∀ k : ℕ, k < K → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      (∑ a ∈ Finset.range W.length, ∑ t ∈ Finset.range ((W.getD a []).length),
        (if ((W.getD a []).getD t []).getD 0 0 = k ∧
            ((((W.getD a []).getD t []).getD 1 0 = i ∧ ((W.getD a []).getD t []).getD 2 0 = j) ∨
             (((W.getD a []).getD t []).getD 1 0 = j ∧ ((W.getD a []).getD t []).getD 2 0 = i))
         then (1 : ℕ) else 0)) ≤ 2) :
    ∀ k i j : ℕ,
      (∑ a ∈ Finset.range W.length, ∑ t ∈ Finset.range ((W.getD a []).length),
        (if ((W.getD a []).getD t []).getD 0 0 = k ∧
            ((((W.getD a []).getD t []).getD 1 0 = i ∧ ((W.getD a []).getD t []).getD 2 0 = j) ∨
             (((W.getD a []).getD t []).getD 1 0 = j ∧ ((W.getD a []).getD t []).getD 2 0 = i))
         then (1 : ℕ) else 0)) ≤ 2 := by
  intro k i j
  by_cases h : k < K ∧ i < 3 ∧ j < 3
  · exact hc k h.1 i h.2.1 j h.2.2
  · have h0 : (∑ a ∈ Finset.range W.length, ∑ t ∈ Finset.range ((W.getD a []).length),
        (if ((W.getD a []).getD t []).getD 0 0 = k ∧
            ((((W.getD a []).getD t []).getD 1 0 = i ∧ ((W.getD a []).getD t []).getD 2 0 = j) ∨
             (((W.getD a []).getD t []).getD 1 0 = j ∧ ((W.getD a []).getD t []).getD 2 0 = i))
         then (1 : ℕ) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro t ht
      rw [Finset.mem_range] at ha ht
      obtain ⟨b1, b2, b3⟩ := hb a ha t ht
      split_ifs with hcond
      · obtain ⟨e1, e2 | e2⟩ := hcond
        · exact absurd (show k < K ∧ i < 3 ∧ j < 3 from ⟨by omega, by omega, by omega⟩) h
        · exact absurd (show k < K ∧ i < 3 ∧ j < 3 from ⟨by omega, by omega, by omega⟩) h
      · rfl
    rw [h0]
    exact Nat.zero_le 2

end PEqualNP.Outside.L_lib_26036

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_26036 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [5, 6, 8], [1, 3, 10], [11, 6, 8], [1, 2, 12], [13, 14, 16], [0, 3, 18], [19, 14, 17], [20, 22, 24], [25, 7, 8], [20, 22, 26], [27, 6, 9], [21, 22, 18], [19, 14, 16], [20, 23, 12], [18, 14, 17]] →
    ∃ W : List (List (List ℕ)),
    let len : ℕ → ℕ := fun c => (Cl.getD c []).length
    let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
    let wl : ℕ → ℕ := fun a => (W.getD a []).length
    let wk : ℕ → ℕ → ℕ := fun a t => ((W.getD a []).getD t []).getD 0 0
    let wi : ℕ → ℕ → ℕ := fun a t => ((W.getD a []).getD t []).getD 1 0
    let wj : ℕ → ℕ → ℕ := fun a t => ((W.getD a []).getD t []).getD 2 0
    (∀ a : ℕ, a < W.length → ∀ t : ℕ, t < wl a →
       (wk a t < Cl.length ∧ len (wk a t) ≤ 3 ∧ wi a t < len (wk a t) ∧ wj a t < len (wk a t) ∧ wi a t ≠ wj a t ∧
        lit (wk a t) (wj a t) / 2 = lit (wk a ((t + 1) % wl a)) (wi a ((t + 1) % wl a)) / 2)) ∧
    (∀ a : ℕ, a < W.length →
       (∑ t ∈ Finset.range (wl a),
          (if lit (wk a t) (wi a t) % 2 = lit (wk a t) (wj a t) % 2 then (1 : ℕ) else 0)) % 2 = 1) ∧
    (∀ k i j : ℕ,
       (∑ a ∈ Finset.range W.length, ∑ t ∈ Finset.range (wl a),
          (if wk a t = k ∧ ((wi a t = i ∧ wj a t = j) ∨ (wi a t = j ∧ wj a t = i)) then (1 : ℕ) else 0)) ≤ 2) ∧
    2 * (∑ c ∈ Finset.range Cl.length, (if len c = 3 then (1 : ℕ) else 0)) < W.length
  ) := by
  intro Cl hCl
  subst hCl
  refine ⟨[[[0, 0, 1], [6, 1, 0]], [[11, 1, 2], [1, 2, 1]], [[4, 0, 1], [2, 1, 0]], [[4, 0, 1], [2, 1, 0]], [[11, 1, 2], [3, 2, 1]], [[5, 1, 2], [15, 2, 1]], [[5, 1, 2], [15, 2, 1]], [[15, 0, 1], [7, 1, 0]], [[15, 0, 1], [7, 1, 0]], [[13, 0, 2], [7, 2, 0]], [[13, 0, 2], [7, 2, 0]], [[13, 1, 2], [7, 2, 1]], [[13, 1, 2], [7, 2, 1]], [[8, 0, 1], [14, 1, 0]], [[8, 0, 1], [14, 1, 0]], [[12, 0, 1], [10, 1, 0]], [[12, 0, 1], [10, 1, 0]], [[0, 0, 1], [2, 1, 2], [2, 2, 0]], [[3, 1, 2], [1, 2, 0], [1, 0, 1]], [[3, 0, 1], [1, 1, 2], [3, 2, 0]], [[6, 0, 1], [6, 1, 2], [6, 2, 0]], [[9, 0, 1], [9, 1, 2], [9, 2, 0]], [[11, 0, 1], [9, 1, 2], [11, 2, 0]], [[0, 0, 2], [0, 2, 1], [4, 1, 2], [4, 2, 0]], [[0, 0, 2], [1, 0, 1], [3, 1, 0], [2, 2, 0]], [[2, 1, 2], [3, 0, 2], [1, 2, 0], [0, 2, 1]], [[5, 0, 2], [15, 2, 0], [6, 2, 0], [4, 0, 2]], [[6, 1, 2], [13, 0, 1], [5, 1, 0], [4, 2, 1]], [[14, 1, 2], [5, 0, 1], [13, 1, 0], [12, 2, 1]], [[5, 0, 2], [15, 2, 0], [12, 2, 0], [14, 0, 2]], [[8, 0, 2], [8, 2, 1], [14, 1, 2], [14, 2, 0]], [[8, 0, 2], [9, 0, 2], [11, 2, 0], [10, 2, 0]], [[10, 1, 2], [11, 0, 1], [9, 1, 0], [8, 2, 1]], [[10, 1, 2], [10, 2, 0], [12, 0, 2], [12, 2, 1]]], ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · exact PEqualNP.Outside.L_lib_26036.cnt_le _ 16 (by decide +kernel) (by decide +kernel)
  · decide +kernel
