import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24812_aux

open PEqualNP.UniformTemplate

private lemma adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [Nat.min_comm, Nat.max_comm, bne_comm]

private lemma zmod3_tri (a b c : ZMod 3) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    a + b + c = 0 := by
  revert a b c h1 h2 h3
  decide

private lemma zmod3_gadget (cx cy cz ca cb cd ce : ZMod 3)
    (hya : cy ≠ ca) (hza : cz ≠ ca) (hxb : cx ≠ cb) (hzb : cz ≠ cb)
    (hxd : cx ≠ cd) (hyd : cy ≠ cd) (hxe : cx ≠ ce) (hye : cy ≠ ce)
    (hab : ca ≠ cb) (hae : ca ≠ ce) (hbd : cb ≠ cd) :
    cx + cy + cz = 0 := by
  by_cases hxy : cx = cy
  · subst hxy
    have h1 : cx + ca + cb = 0 := zmod3_tri cx ca cb hya hab hxb
    have h2 : cz + ca + cb = 0 := zmod3_tri cz ca cb hza hab hzb
    have hzc : cz = cx := by linear_combination h2 - h1
    rw [hzc]
    exact (by decide : ∀ x : ZMod 3, x + x + x = 0) cx
  · have h1 : cx + cy + cd = 0 := zmod3_tri cx cy cd hxy hyd hxd
    have h2 : cx + cy + ce = 0 := zmod3_tri cx cy ce hxy hye hxe
    have h3 : ca + cy + ce = 0 := zmod3_tri ca cy ce (Ne.symm hya) hye hae
    have h4 : cx + cb + cd = 0 := zmod3_tri cx cb cd hxb hbd hxd
    have hca : ca = cx := by linear_combination h3 - h2
    have hcb : cb = cy := by linear_combination h4 - h1
    rw [hca] at hza
    rw [hcb] at hzb
    exact zmod3_tri cx cy cz hxy (Ne.symm hzb) (Ne.symm hza)

private lemma latin_diag (a00 a01 a10 a11 : ZMod 3)
    (hr0 : a00 ≠ a01) (hc0 : a00 ≠ a10) (hr1 : a10 ≠ a11) (hc1 : a01 ≠ a11)
    (hr0b : a00 ≠ -(a00 + a01)) (hr0c : a01 ≠ -(a00 + a01))
    (hc2a : -(a00 + a01) ≠ -(a10 + a11))
    (hr2a : -(a00 + a10) ≠ -(a01 + a11)) :
    a00 + a11 + (-(-(a00 + a10) + -(a01 + a11))) = 0 := by
  revert a00 a01 a10 a11 hr0 hc0 hr1 hc1 hr0b hr0c hc2a hr2a
  decide

lemma main_proof :
∀ (n m : ℕ) (c : ℕ → ZMod 3) (q : ℕ → ℕ → ℕ), (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) →
  (∀ i j : ℕ, i < 3 → j < 3 → q i j < n) →
  (∀ i j k : ℕ, i < 3 → j < 3 → k < 3 → j ≠ k → PEqualNP.UniformTemplate.adj m (q i j) (q i k) = true ∧ PEqualNP.UniformTemplate.adj m (q j i) (q k i) = true) →
  c (q 0 0) + c (q 1 1) + c (q 2 2) = 0 := by
  intro n m c q hc hq hadj
  have hrow : ∀ i : ℕ, i < 3 → c (q i 0) + c (q i 1) + c (q i 2) = 0 := by
    intro i hi
    exact zmod3_tri _ _ _
      (hc _ _ (hq i 0 hi (by omega)) (hq i 1 hi (by omega)) (hadj i 0 1 hi (by omega) (by omega) (by omega)).1)
      (hc _ _ (hq i 1 hi (by omega)) (hq i 2 hi (by omega)) (hadj i 1 2 hi (by omega) (by omega) (by omega)).1)
      (hc _ _ (hq i 0 hi (by omega)) (hq i 2 hi (by omega)) (hadj i 0 2 hi (by omega) (by omega) (by omega)).1)
  have hcol : ∀ j : ℕ, j < 3 → c (q 0 j) + c (q 1 j) + c (q 2 j) = 0 := by
    intro j hj
    exact zmod3_tri _ _ _
      (hc _ _ (hq 0 j (by omega) hj) (hq 1 j (by omega) hj) (hadj j 0 1 hj (by omega) (by omega) (by omega)).2)
      (hc _ _ (hq 1 j (by omega) hj) (hq 2 j (by omega) hj) (hadj j 1 2 hj (by omega) (by omega) (by omega)).2)
      (hc _ _ (hq 0 j (by omega) hj) (hq 2 j (by omega) hj) (hadj j 0 2 hj (by omega) (by omega) (by omega)).2)
  have h02 : c (q 0 2) = -(c (q 0 0) + c (q 0 1)) := by
    have h := hrow 0 (by omega); exact eq_neg_of_add_eq_zero_right h
  have h12 : c (q 1 2) = -(c (q 1 0) + c (q 1 1)) := by
    have h := hrow 1 (by omega); exact eq_neg_of_add_eq_zero_right h
  have h20 : c (q 2 0) = -(c (q 0 0) + c (q 1 0)) := by
    have h := hcol 0 (by omega); exact eq_neg_of_add_eq_zero_right h
  have h21 : c (q 2 1) = -(c (q 0 1) + c (q 1 1)) := by
    have h := hcol 1 (by omega); exact eq_neg_of_add_eq_zero_right h
  have h22 : c (q 2 2) = -(c (q 2 0) + c (q 2 1)) := by
    have h := hrow 2 (by omega); exact eq_neg_of_add_eq_zero_right h
  rw [h22, h20, h21]
  apply latin_diag (c (q 0 0)) (c (q 0 1)) (c (q 1 0)) (c (q 1 1))
  · exact hc _ _ (hq 0 0 (by omega) (by omega)) (hq 0 1 (by omega) (by omega)) (hadj 0 0 1 (by omega) (by omega) (by omega) (by omega)).1
  · exact hc _ _ (hq 0 0 (by omega) (by omega)) (hq 1 0 (by omega) (by omega)) (hadj 0 0 1 (by omega) (by omega) (by omega) (by omega)).2
  · exact hc _ _ (hq 1 0 (by omega) (by omega)) (hq 1 1 (by omega) (by omega)) (hadj 1 0 1 (by omega) (by omega) (by omega) (by omega)).1
  · exact hc _ _ (hq 0 1 (by omega) (by omega)) (hq 1 1 (by omega) (by omega)) (hadj 1 0 1 (by omega) (by omega) (by omega) (by omega)).2
  · rw [← h02]; exact hc _ _ (hq 0 0 (by omega) (by omega)) (hq 0 2 (by omega) (by omega)) (hadj 0 0 2 (by omega) (by omega) (by omega) (by omega)).1
  · rw [← h02]; exact hc _ _ (hq 0 1 (by omega) (by omega)) (hq 0 2 (by omega) (by omega)) (hadj 0 1 2 (by omega) (by omega) (by omega) (by omega)).1
  · rw [← h02, ← h12]; exact hc _ _ (hq 0 2 (by omega) (by omega)) (hq 1 2 (by omega) (by omega)) (hadj 2 0 1 (by omega) (by omega) (by omega) (by omega)).2
  · rw [← h20, ← h21]; exact hc _ _ (hq 2 0 (by omega) (by omega)) (hq 2 1 (by omega) (by omega)) (hadj 2 0 1 (by omega) (by omega) (by omega) (by omega)).1

end PEqualNP.Outside.L_lib_24812_aux

theorem PEqualNP.Outside.L_lib_24812 :
∀ (n m : ℕ) (c : ℕ → ZMod 3) (q : ℕ → ℕ → ℕ), (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) →
  (∀ i j : ℕ, i < 3 → j < 3 → q i j < n) →
  (∀ i j k : ℕ, i < 3 → j < 3 → k < 3 → j ≠ k → PEqualNP.UniformTemplate.adj m (q i j) (q i k) = true ∧ PEqualNP.UniformTemplate.adj m (q j i) (q k i) = true) →
  c (q 0 0) + c (q 1 1) + c (q 2 2) = 0 :=
  PEqualNP.Outside.L_lib_24812_aux.main_proof
