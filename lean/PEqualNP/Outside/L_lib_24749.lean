import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24749_aux

theorem low {n : ℕ} (adj : Fin n → Fin n → Bool) (hloop : ∀ u, adj u u = false)
    (hdeg : (Finset.univ.filter fun v : Fin n =>
      3 ≤ (Finset.univ.filter fun y : Fin n => adj v y = true).card).card ≤ 3)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ v ∈ S, (S.filter fun y => adj v y = true).card ≤ 2 := by
  by_contra h
  push_neg at h
  have hsub : S ⊆ Finset.univ.filter fun v : Fin n =>
      3 ≤ (Finset.univ.filter fun y : Fin n => adj v y = true).card := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := h v hv
    have hle : (S.filter fun y => adj v y = true).card ≤
        (Finset.univ.filter fun y : Fin n => adj v y = true).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
    omega
  have hS3 : S.card ≤ 3 := (Finset.card_le_card hsub).trans hdeg
  obtain ⟨v, hv⟩ := hS
  have h3 := h v hv
  have hsub2 : (S.filter fun y => adj v y = true) ⊆ S.erase v := by
    intro y hy
    rw [Finset.mem_filter] at hy
    refine Finset.mem_erase.2 ⟨?_, hy.1⟩
    rintro rfl
    rw [hloop] at hy
    exact Bool.false_ne_true hy.2
  have h4 := Finset.card_le_card hsub2
  rw [Finset.card_erase_of_mem hv] at h4
  omega

theorem col {n : ℕ} (adj : Fin n → Fin n → Bool) (hsym : ∀ u v, adj u v = adj v u)
    (hloop : ∀ u, adj u u = false)
    (hdeg : (Finset.univ.filter fun v : Fin n =>
      3 ≤ (Finset.univ.filter fun y : Fin n => adj v y = true).card).card ≤ 3) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
    ∃ c : Fin n → Fin 3, ∀ u ∈ S, ∀ w ∈ S, adj u w = true → c u ≠ c w := by
  intro k
  induction k with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero] at hS
    subst hS
    exact ⟨fun _ => 0, fun u hu => by simp at hu⟩
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := by
      rw [← Finset.card_pos, hS]
      omega
    obtain ⟨v, hv, hN⟩ := low adj hloop hdeg S hne
    obtain ⟨c, hc⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]; rfl)
    have hk : ∃ k0 : Fin 3, k0 ∉ (S.filter fun y => adj v y = true).image c := by
      by_contra hcon
      push_neg at hcon
      have h1 : (Finset.univ : Finset (Fin 3)) ⊆ (S.filter fun y => adj v y = true).image c :=
        fun x _ => hcon x
      have h2 := Finset.card_le_card h1
      have h3 := Finset.card_image_le (s := S.filter fun y => adj v y = true) (f := c)
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      omega
    obtain ⟨k0, hk0⟩ := hk
    have key : ∀ w ∈ S, adj v w = true → k0 ≠ c w := by
      intro w hw hvw heq
      apply hk0
      rw [heq]
      exact Finset.mem_image_of_mem c (Finset.mem_filter.2 ⟨hw, hvw⟩)
    have hwv : ∀ w, adj v w = true → w ≠ v := by
      rintro w h rfl
      rw [hloop] at h
      exact Bool.false_ne_true h
    refine ⟨Function.update c v k0, ?_⟩
    intro u hu w hw huw
    by_cases hu' : u = v
    · subst hu'
      have hw' := hwv w huw
      rw [Function.update_self, Function.update_of_ne hw']
      exact key w hw huw
    · by_cases hw' : w = v
      · subst hw'
        rw [Function.update_self, Function.update_of_ne hu']
        have hwu : adj w u = true := by
          rw [hsym]
          exact huw
        exact (key u hu hwu).symm
      · rw [Function.update_of_ne hu', Function.update_of_ne hw']
        exact hc u (Finset.mem_erase.2 ⟨hu', hu⟩) w (Finset.mem_erase.2 ⟨hw', hw⟩) huw

end PEqualNP.Outside.L_lib_24749_aux

theorem PEqualNP.Outside.L_lib_24749 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (Finset.univ.filter fun v : Fin n =>
      3 ≤ (Finset.univ.filter fun y : Fin n => adj v y = true).card).card ≤ 3 →
  ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v := by
  intro n adj hsym hloop hdeg
  obtain ⟨c, hc⟩ := PEqualNP.Outside.L_lib_24749_aux.col adj hsym hloop hdeg _ Finset.univ rfl
  exact ⟨c, fun u v h => hc u (Finset.mem_univ u) v (Finset.mem_univ v) h⟩
