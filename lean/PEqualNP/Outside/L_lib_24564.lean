
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24564 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    3 * (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = true).card ≤ 2 * n ^ 2
  ) := by
  intro n adj ⟨c, hc⟩
  have hsum : (Finset.univ.filter fun v => c v = 0).card + (Finset.univ.filter fun v => c v = 1).card
      + (Finset.univ.filter fun v => c v = 2).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin 3))) (by simp)
    simpa [Fin.sum_univ_three] using this.symm
  have hS : (Finset.univ.filter fun p : Fin n × Fin n => c p.1 = c p.2).card
      = (Finset.univ.filter fun v => c v = 0).card ^ 2 + (Finset.univ.filter fun v => c v = 1).card ^ 2
      + (Finset.univ.filter fun v => c v = 2).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => c p.1)
      (t := (Finset.univ : Finset (Fin 3))) (by simp)]
    have key : ∀ i : Fin 3, ((Finset.univ.filter fun p : Fin n × Fin n => c p.1 = c p.2).filter
        fun p => c p.1 = i) = (Finset.univ.filter fun v => c v = i) ×ˢ (Finset.univ.filter fun v => c v = i) := by
      intro i
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
    simp only [key, Finset.card_product, Fin.sum_univ_three]
    ring
  have hT : (Finset.univ.filter fun p : Fin n × Fin n => c p.1 = c p.2).card
      + (Finset.univ.filter fun p : Fin n × Fin n => ¬ c p.1 = c p.2).card = n ^ 2 := by
    rw [Finset.card_filter_add_card_filter_not]
    simp [sq]
  have hsub : (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = true).card
      ≤ (Finset.univ.filter fun p : Fin n × Fin n => ¬ c p.1 = c p.2).card := by
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hc _ _ hp
  set a := (Finset.univ.filter fun v => c v = 0).card
  set b := (Finset.univ.filter fun v => c v = 1).card
  set d := (Finset.univ.filter fun v => c v = 2).card
  have h3 : n ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + d ^ 2) := by
    rw [← hsum]; nlinarith [sq_nonneg ((a:ℤ) - b), sq_nonneg ((b:ℤ) - d), sq_nonneg ((a:ℤ) - d)]
  omega
