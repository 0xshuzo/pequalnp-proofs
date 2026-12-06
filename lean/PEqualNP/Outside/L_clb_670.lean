import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-- Choose a largest intermediate set that contains no other lower set. -/
theorem PEqualNP.Outside.L_clb_670 : ∀ (n l g : ℕ) (A B : Finset (Finset (Fin n))),
  (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + g) →
  (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
  ∀ x₀ ∈ A, ∀ y₀ ∈ B, x₀ ⊆ y₀ →
    ∃ M : Finset (Fin n), x₀ ⊆ M ∧ M ⊆ y₀ ∧ (∀ x ∈ A, x ⊆ M → x = x₀) ∧ (∀ y ∈ B, M ⊆ y → y = y₀) := by
  classical
  intro n l g A B hA hB hfree x₀ hx₀ y₀ hy₀ hxy
  let S : Finset (Finset (Fin n)) := y₀.powerset.filter
    (fun M => x₀ ⊆ M ∧ ∀ x ∈ A, x ⊆ M → x = x₀)
  have hS : x₀ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hxy, Finset.Subset.rfl, ?_⟩
    intro x hx hxsub
    exact Finset.eq_of_subset_of_card_le hxsub (by rw [hA x hx, hA x₀ hx₀])
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S Finset.card ⟨x₀, hS⟩
  obtain ⟨hMy, hxM, hisol⟩ := Finset.mem_filter.mp hM
  have hsub : M ⊆ y₀ := Finset.mem_powerset.mp hMy
  refine ⟨M, hxM, hsub, hisol, ?_⟩
  intro y hy hMy'
  suffices hyy : y₀ ⊆ y by
    exact (Finset.eq_of_subset_of_card_le hyy (by rw [hB y hy, hB y₀ hy₀])).symm
  intro w hw
  by_contra hwy
  have hwM : w ∉ M := fun hw' => hwy (hMy' hw')
  have hin : insert w M ⊆ y₀ := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hw
    · exact hsub hz
  have hbad : ¬ (∀ x ∈ A, x ⊆ insert w M → x = x₀) := by
    intro hu
    have hm : insert w M ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hin, hxM.trans (Finset.subset_insert w M), hu⟩
    have hcard := hmax (insert w M) hm
    rw [Finset.card_insert_of_notMem hwM] at hcard
    exact Nat.not_succ_le_self M.card hcard
  obtain ⟨x, hx, hxI, hxne⟩ : ∃ x ∈ A, x ⊆ insert w M ∧ x ≠ x₀ := by
    by_contra hn
    apply hbad
    intro x hx hxi
    by_contra hne
    exact hn ⟨x, hx, hxi, hne⟩
  have hwx : w ∈ x := by
    by_contra hn
    apply hxne
    apply hisol x hx
    intro z hz
    rcases Finset.mem_insert.mp (hxI hz) with rfl | hz'
    · exact (hn hz).elim
    · exact hz'
  have hdiff : x \ y = {w} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hzx, hzy⟩
      rcases Finset.mem_insert.mp (hxI hzx) with hzw | hzM
      · exact hzw
      · exact (hzy (hMy' hzM)).elim
    · rintro rfl
      exact ⟨hwx, hwy⟩
  exact hfree x hx y hy (by rw [hdiff, Finset.card_singleton])
