import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24746 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    (∀ u v, u ∈ S → v ∉ S → adj u v = false ∧ adj v u = false) →
    (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card * 3 ^ n =
    (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v).card *
    (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, u ∉ S → v ∉ S → adj u v = true → c u ≠ c v).card
  ) := by
  intro n adj S h
  classical
  have h1 : ∀ u v, u ∈ S → v ∉ S → adj u v = false := fun u v a b => (h u v a b).1
  have h2 : ∀ u v, u ∈ S → v ∉ S → adj v u = false := fun u v a b => (h u v a b).2
  have e3 : (3 : ℕ) ^ n = (Finset.univ : Finset (Fin n → Fin 3)).card := by simp
  rw [e3, ← Finset.card_product, ← Finset.card_product]
  refine Finset.card_nbij'
    (fun x => ((fun v => if v ∈ S then x.1 v else x.2 v), (fun v => if v ∈ S then x.2 v else x.1 v)))
    (fun x => ((fun v => if v ∈ S then x.1 v else x.2 v), (fun v => if v ∈ S then x.2 v else x.1 v)))
    ?_ ?_ ?_ ?_
  · rintro ⟨c, e⟩ hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true] at hx ⊢
    refine ⟨fun u v hu hv huv => ?_, fun u v hu hv huv => ?_⟩
    · simp only [hu, hv, if_true]
      exact hx u v huv
    · simp only [hu, hv, if_false]
      exact hx u v huv
  · rintro ⟨c, e⟩ hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true] at hx ⊢
    obtain ⟨hP, hQ⟩ := hx
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [hu, hv, if_true]
      exact hP u v hu hv huv
    · rw [h1 u v hu hv] at huv; exact absurd huv (by simp)
    · rw [h2 v u hv hu] at huv; exact absurd huv (by simp)
    · simp only [hu, hv, if_false]
      exact hQ u v hu hv huv
  · rintro ⟨c, e⟩ _
    ext v <;> by_cases hv : v ∈ S <;> simp [hv]
  · rintro ⟨c, e⟩ _
    ext v <;> by_cases hv : v ∈ S <;> simp [hv]
