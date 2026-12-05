import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25266 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    k * (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card =
    ∑ c ∈ Finset.univ.filter (fun g : Fin n → Fin k => ∀ u v, u ≠ a → v ≠ a → adj u v = true → g u ≠ g v),
      (Finset.univ.filter fun x : Fin k => ∀ w, adj a w = true → c w ≠ x).card := by
  intro n k adj a hsym hirr
  have hne : ∀ w, adj a w = true → w ≠ a := by
    intro w h hw
    rw [hw, hirr] at h
    exact absurd h (by decide)
  have key : ((Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v) ×ˢ
      (Finset.univ : Finset (Fin k))).card =
      ((Finset.univ.filter (fun g : Fin n → Fin k => ∀ u v, u ≠ a → v ≠ a → adj u v = true → g u ≠ g v)).sigma
        fun c => Finset.univ.filter fun x : Fin k => ∀ w, adj a w = true → c w ≠ x).card := by
    apply Finset.card_bij (fun p _ => (⟨Function.update p.1 a p.2, p.1 a⟩ : Σ _ : Fin n → Fin k, Fin k))
    · rintro ⟨c, y⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro u v hu hv huv
        rw [Function.update_of_ne hu, Function.update_of_ne hv]
        exact hp u v huv
      · intro w hw
        rw [Function.update_of_ne (hne w hw)]
        exact fun h => hp a w hw h.symm
    · rintro ⟨c, y⟩ _ ⟨c', y'⟩ _ h
      simp only [Sigma.mk.inj_iff] at h
      obtain ⟨h1, h2⟩ := h
      have h2' : c a = c' a := by simpa using h2
      have hy : y = y' := by
        have := congrFun h1 a
        simpa [Function.update_self] using this
      simp only [Prod.mk.injEq]
      refine ⟨?_, hy⟩
      funext u
      by_cases hu : u = a
      · rw [hu]
        exact h2'
      · have := congrFun h1 u
        rwa [Function.update_of_ne hu, Function.update_of_ne hu] at this
    · rintro ⟨g, x⟩ hgx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hgx
      obtain ⟨hg, hx⟩ := hgx
      refine ⟨(Function.update g a x, g a), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        intro u v huv
        by_cases hu : u = a
        · rw [hu] at huv ⊢
          have hv := hne v huv
          rw [Function.update_self, Function.update_of_ne hv]
          exact fun h => hx v huv h.symm
        · by_cases hv : v = a
          · rw [hv] at huv ⊢
            have huv' : adj a u = true := by rw [hsym]; exact huv
            rw [Function.update_self, Function.update_of_ne hu]
            exact hx u huv'
          · rw [Function.update_of_ne hu, Function.update_of_ne hv]
            exact hg u v hu hv huv
      · simp [Function.update_idem]
  rw [Finset.card_sigma, Finset.card_product, Finset.card_univ, Fintype.card_fin] at key
  rw [← key]
  ring
