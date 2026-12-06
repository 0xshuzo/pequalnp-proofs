import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_clb_680_aux

theorem card_le_two_mul {L a : ℕ} {N : Type*} [DecidableEq N] (T1 T2 : Fin L → Finset N)
    (h1 : ∀ k, (T1 k).card ≤ a) (h2 : ∀ k, (T2 k).card ≤ a) :
    (Finset.univ.biUnion (fun k => T1 k ∪ T2 k)).card ≤ 2 * L * a := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ k : Fin L, (T1 k ∪ T2 k).card ≤ ∑ _k : Fin L, (a + a) := by
        apply Finset.sum_le_sum
        intro k _
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h1 k) (h2 k))
    _ = 2 * L * a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

end PEqualNP.Outside.L_clb_680_aux

theorem PEqualNP.Outside.L_clb_680 : ∀ (n l g L a : ℕ) (X Y : Finset (Finset (Fin n))) (A B : Fin L → Finset (Finset (Fin n))) (i : Fin L → Fin n),
  (∀ x ∈ X, x.card = l) → (∀ y ∈ Y, y.card = l + g) →
  (∀ x ∈ X, ∀ y ∈ Y, ∃ k : Fin L, x ∈ A k ∧ y ∈ B k) →
  (∀ k : Fin L, ∀ x ∈ A k, ∀ y ∈ B k, x ∈ X → y ∈ Y → (x \ y).card = 1 → i k ∈ x ∧ i k ∉ y) →
  (∀ P Q : Finset (Finset (Fin n)), (∀ x ∈ P, x.card = l) → (∀ y ∈ Q, y.card = l + g) →
    (∀ x ∈ P, ∀ y ∈ Q, (x \ y).card ≠ 1) →
    ((P ×ˢ Q).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card ≤ a) →
  ((X ×ˢ Y).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card ≤ 2 * L * a := by
  intro n l g L a X Y A B i hX hY hcov hright ha
  classical
  have h1 : ∀ k, ((((A k ∩ X).filter (fun x => i k ∉ x)) ×ˢ (B k ∩ Y)).filter
      (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card ≤ a := by
    intro k
    apply ha
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_inter] at hx
      exact hX x hx.1.2
    · intro y hy
      simp only [Finset.mem_inter] at hy
      exact hY y hy.2
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_inter] at hx
      simp only [Finset.mem_inter] at hy
      exact hx.2 (hright k x hx.1.1 y hy.1 hx.1.2 hy.2 hxy).1
  have h2 : ∀ k, ((((A k ∩ X).filter (fun x => i k ∈ x)) ×ˢ ((B k ∩ Y).filter (fun y => i k ∈ y))).filter
      (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card ≤ a := by
    intro k
    apply ha
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_inter] at hx
      exact hX x hx.1.2
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_inter] at hy
      exact hY y hy.1.2
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_inter] at hx
      simp only [Finset.mem_filter, Finset.mem_inter] at hy
      exact (hright k x hx.1.1 y hy.1.1 hx.1.2 hy.1.2 hxy).2 hy.2
  have hsub : (X ×ˢ Y).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2) ⊆
      Finset.univ.biUnion (fun k =>
        ((((A k ∩ X).filter (fun x => i k ∉ x)) ×ˢ (B k ∩ Y)).filter
          (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)) ∪
        ((((A k ∩ X).filter (fun x => i k ∈ x)) ×ˢ ((B k ∩ Y).filter (fun y => i k ∈ y))).filter
          (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2))) := by
    rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hx, hy⟩, hxy⟩ := hp
    obtain ⟨k, hxk, hyk⟩ := hcov x hx y hy
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_union]
    by_cases hik : i k ∈ x
    · right
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
      exact ⟨⟨⟨⟨hxk, hx⟩, hik⟩, ⟨⟨hyk, hy⟩, hxy hik⟩⟩, hxy⟩
    · left
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
      exact ⟨⟨⟨⟨hxk, hx⟩, hik⟩, ⟨hyk, hy⟩⟩, hxy⟩
  exact (Finset.card_le_card hsub).trans
    (PEqualNP.Outside.L_clb_680_aux.card_le_two_mul _ _ h1 h2)
