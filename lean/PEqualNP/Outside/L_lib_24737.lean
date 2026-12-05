import PEqualNP.Defs
import Mathlib

theorem PEqualNP.Outside.L_lib_24737 :
∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (c : Fin n → Fin k),
  (∀ u v, u ∈ S → v ∉ S → adj u v = true) →
  (∀ u v, adj u v = true → c u ≠ c v) →
  (Finset.image c S).card + (Finset.image c (Finset.univ.filter fun v : Fin n => v ∉ S)).card ≤ k := by
  intro n k adj S c hS hc
  have hinter : Finset.image c S ∩ Finset.image c (Finset.univ.filter fun v : Fin n => v ∉ S) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at ha
    obtain ⟨⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩ := ha
    rw [Finset.mem_filter] at hv
    exact hc u v (hS u v hu hv.2) (hcu.trans hcv.symm)
  have h1 := Finset.card_union_add_card_inter (Finset.image c S)
    (Finset.image c (Finset.univ.filter fun v : Fin n => v ∉ S))
  rw [hinter, Finset.card_empty, Nat.add_zero] at h1
  rw [← h1]
  calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := by rw [Finset.card_univ, Fintype.card_fin]
