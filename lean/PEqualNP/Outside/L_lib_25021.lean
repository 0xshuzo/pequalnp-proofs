import PEqualNP.Defs
import Mathlib

theorem PEqualNP.Outside.L_lib_25021 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (M : (Fin n ⊕ (Fin n ⊕ Unit)) → (Fin n ⊕ (Fin n ⊕ Unit)) → Bool),
  (∀ u v, M (Sum.inl u) (Sum.inl v) = adj u v) →
  (∀ u v, M (Sum.inl u) (Sum.inr (Sum.inl v)) = adj u v) →
  (∀ u v, M (Sum.inr (Sum.inl u)) (Sum.inl v) = adj u v) →
  (∀ u v, M (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inl v)) = false) →
  (∀ u, M (Sum.inl u) (Sum.inr (Sum.inr ())) = false) → (∀ u, M (Sum.inr (Sum.inr ())) (Sum.inl u) = false) →
  (∀ u, M (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inr ())) = true) → (∀ u, M (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl u)) = true) →
  M (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) = false →
  Fintype.card (Fin n ⊕ (Fin n ⊕ Unit)) = 2 * n + 1 ∧
  (Finset.univ.filter fun p : (Fin n ⊕ (Fin n ⊕ Unit)) × (Fin n ⊕ (Fin n ⊕ Unit)) => M p.1 p.2 = true).card =
    3 * (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = true).card + 2 * n := by
  intro n adj M h1 h2 h3 h4 h5 h6 h7 h8 h9
  have g5 : ∀ u (b : Unit), M (Sum.inl u) (Sum.inr (Sum.inr b)) = false := fun u b => by
    cases b; exact h5 u
  have g6 : ∀ u (b : Unit), M (Sum.inr (Sum.inr b)) (Sum.inl u) = false := fun u b => by
    cases b; exact h6 u
  have g7 : ∀ u (b : Unit), M (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inr b)) = true := fun u b => by
    cases b; exact h7 u
  have g8 : ∀ u (b : Unit), M (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inl u)) = true := fun u b => by
    cases b; exact h8 u
  have g9 : ∀ (a b : Unit), M (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) = false := fun a b => by
    cases a; cases b; exact h9
  refine ⟨?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  · rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, h1, h2, h3, h4, g5, g6, g7, g8, g9]
    simp
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
