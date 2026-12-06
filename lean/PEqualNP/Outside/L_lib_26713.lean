import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26713_aux

def N0 : List (List ℕ) := [[1, 2, 3], [0, 2, 5], [0, 1, 7], [1, 4], [1, 2], [2, 6], [0, 2], [0, 1]]

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 0 in
theorem core :
    ∀ x0 ∈ ([4] : List ℕ), ∀ y0 ∈ ([7] : List ℕ), x0 ≠ y0 →
    ∀ x1 ∈ N0.getD x0 [], x1 ≠ y0 →
    ∀ y1 ∈ N0.getD y0 [], x0 ≠ y1 → x1 ≠ y1 →
    ∀ x2 ∈ N0.getD x1 [], x2 ≠ y0 → x2 ≠ y1 →
    ∀ y2 ∈ N0.getD y1 [], x0 ≠ y2 → x1 ≠ y2 → x2 ≠ y2 →
    ∀ x3 ∈ N0.getD x2 [], x3 ≠ y0 → x3 ≠ y1 → x3 ≠ y2 →
    ∀ y3 ∈ N0.getD y2 [], x0 ≠ y3 → x1 ≠ y3 → x2 ≠ y3 → x3 ≠ y3 →
    ∀ x4 ∈ N0.getD x3 [], x4 ≠ y0 → x4 ≠ y1 → x4 ≠ y2 → x4 ≠ y3 →
    ∀ y4 ∈ N0.getD y3 [], x0 ≠ y4 → x1 ≠ y4 → x2 ≠ y4 → x3 ≠ y4 → x4 ≠ y4 →
    False := by
  decide +kernel

end PEqualNP.Outside.L_lib_26713_aux

theorem PEqualNP.Outside.L_lib_26713 :
    let N : List (List ℕ) := [[1, 2, 3], [0, 2, 5], [0, 1, 7], [1, 4], [1, 2], [2, 6], [0, 2], [0, 1]]
    ¬ (∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j)) := by
  intro N ⟨p, q, h0, hb, hs, hd⟩
  exact PEqualNP.Outside.L_lib_26713_aux.core
    (p 0) (List.mem_singleton.mpr h0) (q 0) (List.mem_singleton.mpr hb) (hd 0 0)
    (p 1) (hs 0).1 (hd 1 0) (q 1) (hs 0).2 (hd 0 1) (hd 1 1)
    (p 2) (hs 1).1 (hd 2 0) (hd 2 1) (q 2) (hs 1).2 (hd 0 2) (hd 1 2) (hd 2 2)
    (p 3) (hs 2).1 (hd 3 0) (hd 3 1) (hd 3 2) (q 3) (hs 2).2 (hd 0 3) (hd 1 3) (hd 2 3) (hd 3 3)
    (p 4) (hs 3).1 (hd 4 0) (hd 4 1) (hd 4 2) (hd 4 3) (q 4) (hs 3).2 (hd 0 4) (hd 1 4) (hd 2 4) (hd 3 4) (hd 4 4)
