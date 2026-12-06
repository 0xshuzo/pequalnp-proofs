import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_552_aux

private lemma abel_sum (d W : ℕ → ℝ) : ∀ m : ℕ,
    ∑ k ∈ Finset.range m, d k * W k =
      (∑ j ∈ Finset.range m, d j) * W m +
      ∑ k ∈ Finset.range m, (∑ j ∈ Finset.range (k + 1), d j) * (W k - W (k + 1)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (fun k => d k * W k), ih,
      Finset.sum_range_succ (fun k => (∑ j ∈ Finset.range (k + 1), d j) * (W k - W (k + 1))),
      Finset.sum_range_succ d m]
    ring

private lemma main_proof (n : ℕ) (w : Fin n → ℝ) (hpos : ∀ k : Fin n, 0 < w k) (hanti : Antitone w)
    (x y : Finset (Fin n)) (hlt : ∑ k ∈ y, w k < ∑ k ∈ x, w k) :
    ∃ m : ℕ, (y.filter (fun k : Fin n => (k : ℕ) < m)).card <
      (x.filter (fun k : Fin n => (k : ℕ) < m)).card := by
  by_contra hnot
  push Not at hnot
  let d : ℕ → ℝ := fun k =>
    if hk : k < n then
      (if (⟨k, hk⟩ : Fin n) ∈ y then (1 : ℝ) else 0) - (if (⟨k, hk⟩ : Fin n) ∈ x then (1 : ℝ) else 0)
    else 0
  let W : ℕ → ℝ := fun k => if hk : k < n then w ⟨k, hk⟩ else 0
  have hW_anti : ∀ k : ℕ, W (k + 1) ≤ W k := by
    intro k
    dsimp only [W]
    by_cases h1 : k + 1 < n
    · have h0 : k < n := by omega
      simp only [h1, h0, ↓reduceDIte]
      exact hanti (Fin.mk_le_mk.mpr (by omega))
    · by_cases h0 : k < n
      · simp only [h1, h0, ↓reduceDIte]
        exact le_of_lt (hpos ⟨k, h0⟩)
      · simp only [h1, h0, ↓reduceDIte, le_refl]
  have hP_nonneg : ∀ m : ℕ, 0 ≤ ∑ j ∈ Finset.range m, d j := by
    intro m
    have hcard_eq : ∀ S : Finset (Fin n),
        ((S.filter (fun k : Fin n => (k : ℕ) < m)).card : ℝ) =
          ∑ j ∈ Finset.range m, if hj : j < n then (if (⟨j, hj⟩ : Fin n) ∈ S then (1 : ℝ) else 0) else 0 := by
      intro S
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have h1 : ∑ k ∈ S, (if (k : ℕ) < m then (1 : ℝ) else 0) =
          ∑ k : Fin n, (if k ∈ S ∧ (k : ℕ) < m then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        congr 1; ext k; simp [and_comm]
      rw [h1]
      have h3 : ∑ k : Fin n, (if k ∈ S ∧ (k : ℕ) < m then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.range n, if hj : j < n then (if (⟨j, hj⟩ : Fin n) ∈ S ∧ j < m then (1 : ℝ) else 0) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro k _; simp [k.isLt]
      rw [h3]
      by_cases hnm : n ≤ m
      · rw [← Finset.sum_subset (Finset.range_mono hnm)]
        · apply Finset.sum_congr rfl
          intro j hj
          have hjm : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) hnm
          have hjn : j < n := Finset.mem_range.mp hj
          simp [hjn, hjm]
        · intro j _ hjn
          have : ¬ j < n := by simpa [Finset.mem_range] using hjn
          simp [this]
      · have hmn : m ≤ n := by omega
        rw [← Finset.sum_subset (Finset.range_mono hmn)]
        · apply Finset.sum_congr rfl
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          have hjn : j < n := lt_of_lt_of_le hjm hmn
          simp [hjn, hjm]
        · intro j _ hjm
          have : ¬ j < m := by simpa [Finset.mem_range] using hjm
          by_cases hjn : j < n <;> simp [hjn, this]
    have hdiff_eq : ∑ j ∈ Finset.range m, d j =
        ((y.filter (fun k : Fin n => (k : ℕ) < m)).card : ℝ) -
        ((x.filter (fun k : Fin n => (k : ℕ) < m)).card : ℝ) := by
      rw [hcard_eq y, hcard_eq x, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [d]
      split_ifs <;> ring
    rw [hdiff_eq]
    have hle : (x.filter (fun k : Fin n => (k : ℕ) < m)).card ≤
        (y.filter (fun k : Fin n => (k : ℕ) < m)).card := hnot m
    have hleR : ((x.filter (fun k : Fin n => (k : ℕ) < m)).card : ℝ) ≤
        ((y.filter (fun k : Fin n => (k : ℕ) < m)).card : ℝ) := Nat.cast_le.mpr hle
    linarith
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range n, d k * W k := by
    rw [abel_sum d W n]
    have hWn : W n = 0 := by simp [W]
    rw [hWn, mul_zero, zero_add]
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (hP_nonneg (k + 1)) (sub_nonneg.mpr (hW_anti k))
  have hsum_eq : ∑ k ∈ Finset.range n, d k * W k = (∑ k ∈ y, w k) - (∑ k ∈ x, w k) := by
    have h1 : ∑ k ∈ Finset.range n, d k * W k =
        ∑ k : Fin n, ((if k ∈ y then (1 : ℝ) else 0) - (if k ∈ x then (1 : ℝ) else 0)) * w k := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [d, W]
      simp [k.isLt]
    rw [h1]
    have h2 : ∑ k : Fin n, ((if k ∈ y then (1 : ℝ) else 0) - (if k ∈ x then (1 : ℝ) else 0)) * w k =
        (∑ k : Fin n, if k ∈ y then w k else 0) - (∑ k : Fin n, if k ∈ x then w k else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> ring
    rw [h2, ← Finset.sum_filter, ← Finset.sum_filter]
    have hy' : Finset.univ.filter (fun k : Fin n => k ∈ y) = y := by ext k; simp
    have hx' : Finset.univ.filter (fun k : Fin n => k ∈ x) = x := by ext k; simp
    rw [hy', hx']
  linarith

end PEqualNP.Outside.L_clb_552_aux

theorem PEqualNP.Outside.L_clb_552 : ∀ (n : ℕ) (w : Fin n → ℝ), (∀ k : Fin n, 0 < w k) → Antitone w →
  ∀ x y : Finset (Fin n), ∑ k ∈ y, w k < ∑ k ∈ x, w k →
    ∃ m : ℕ, (y.filter (fun k : Fin n => (k : ℕ) < m)).card < (x.filter (fun k : Fin n => (k : ℕ) < m)).card := by
  exact PEqualNP.Outside.L_clb_552_aux.main_proof
