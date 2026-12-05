import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25285 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    (∀ u v, u ∈ S → v ∉ S → adj u v = false ∧ adj v u = false) →
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card * k ^ n =
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v).card *
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, u ∉ S → v ∉ S → adj u v = true → c u ≠ c v).card := by
  intro n k adj S hS
  have key : ((Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v) ×ˢ (Finset.univ : Finset (Fin n → Fin k))).card = ((Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v) ×ˢ (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, u ∉ S → v ∉ S → adj u v = true → c u ≠ c v)).card := by
    apply Finset.card_bij (fun p _ => ((fun u => if u ∈ S then p.1 u else p.2 u),
      (fun u => if u ∈ S then p.2 u else p.1 u)))
    · rintro ⟨g, h⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp ⊢
      constructor
      · intro u v hu hv huv
        simp only [if_pos hu, if_pos hv]
        exact hp u v huv
      · intro u v hu hv huv
        simp only [if_neg hu, if_neg hv]
        exact hp u v huv
    · rintro ⟨g, h⟩ _ ⟨g', h'⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e1, e2⟩ := heq
      simp only [Prod.mk.injEq]
      constructor
      · funext u
        have a1 := congrFun e1 u
        have a2 := congrFun e2 u
        by_cases hu : u ∈ S
        · simp only [if_pos hu] at a1
          exact a1
        · simp only [if_neg hu] at a2
          exact a2
      · funext u
        have a1 := congrFun e1 u
        have a2 := congrFun e2 u
        by_cases hu : u ∈ S
        · simp only [if_pos hu] at a2
          exact a2
        · simp only [if_neg hu] at a1
          exact a1
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      obtain ⟨hx, hy⟩ := hxy
      refine ⟨((fun u => if u ∈ S then x u else y u), (fun u => if u ∈ S then y u else x u)), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        intro u v huv
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp only [if_pos hu, if_pos hv]
          exact hx u v hu hv huv
        · rw [(hS u v hu hv).1] at huv
          exact absurd huv (by decide)
        · rw [(hS v u hv hu).2] at huv
          exact absurd huv (by decide)
        · simp only [if_neg hu, if_neg hv]
          exact hy u v hu hv huv
      · simp only [Prod.mk.injEq]
        constructor
        · funext u
          by_cases hu : u ∈ S <;> simp [hu]
        · funext u
          by_cases hu : u ∈ S <;> simp [hu]
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at key
  exact key
