import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25282 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n) (j : Fin k),
    k * (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = j).card =
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card := by
  intro n k adj a j
  have hswap : ∀ i : Fin k,
      (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = i).card =
      (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = j).card := by
    intro i
    apply Finset.card_bij (fun c _ => fun u => Equiv.swap i j (c u))
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨fun u v huv h => hc.1 u v huv ((Equiv.swap i j).injective h), ?_⟩
      rw [hc.2, Equiv.swap_apply_left]
    · intro c1 _ c2 _ h
      funext u
      exact (Equiv.swap i j).injective (congrFun h u)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨fun u => Equiv.swap i j (c u), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun u v huv h => hc.1 u v huv ((Equiv.swap i j).injective h), ?_⟩
        rw [hc.2, Equiv.swap_apply_right]
      · funext u
        simp [Equiv.swap_apply_self]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun c : Fin n → Fin k => c a)
    (s := Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [hsum]
  simp only [Finset.filter_filter, hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
