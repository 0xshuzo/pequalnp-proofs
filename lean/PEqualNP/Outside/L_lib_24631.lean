import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24631 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ C : (k : ℕ) → (Fin k → Fin k → Bool) → Prop,
      (∀ (k : ℕ) (g : Fin k → Fin k → Bool), (∀ u v, g u v = g v u) → (∀ u, g u u = false) →
          (∃ f : Fin 4 → Fin k, ∀ i j, i ≠ j → g (f i) (f j) = true) → C k g) →
      (∀ (n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
          (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
          (x1 y1 : Fin n1) (x2 y2 : Fin n2),
          C n1 adj1 → C n2 adj2 →
          (∀ u v, adjH u v = adjH v u) → (∀ u, adjH u u = false) →
          adj1 x1 y1 = true → adj2 x2 y2 = true → f1 x1 = f2 x2 →
          (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
          (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
          adjH (f1 y1) (f2 y2) = true →
          C m adjH) →
      C n adj) →
    ¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v
  ) := by
  intro n adj h
  apply h (fun k g => ¬ ∃ c : Fin k → Fin 3, ∀ u v, g u v = true → c u ≠ c v)
  · rintro k g _ _ ⟨f, hf⟩ ⟨c, hc⟩
    obtain ⟨i, j, hij, hcij⟩ := Fintype.exists_ne_map_eq_of_card_lt (c ∘ f) (by simp)
    exact hc _ _ (hf i j hij) hcij
  · intro n1 n2 m adj1 adj2 adjH f1 f2 x1 y1 x2 y2 h1 h2 _ _ e1 e2 hx h1H h2H hy ⟨c, hc⟩
    by_cases hc1 : c (f1 x1) = c (f1 y1)
    · by_cases hc2 : c (f2 x2) = c (f2 y2)
      · exact hc _ _ hy (by rw [← hc1, hx, hc2])
      · apply h2
        refine ⟨c ∘ f2, fun u v huv => ?_⟩
        by_cases a : u = x2 ∧ v = y2
        · obtain ⟨rfl, rfl⟩ := a; exact hc2
        by_cases b : u = y2 ∧ v = x2
        · obtain ⟨rfl, rfl⟩ := b; exact fun e => hc2 e.symm
        exact hc _ _ (h2H u v huv a b)
    · apply h1
      refine ⟨c ∘ f1, fun u v huv => ?_⟩
      by_cases a : u = x1 ∧ v = y1
      · obtain ⟨rfl, rfl⟩ := a; exact hc1
      by_cases b : u = y1 ∧ v = x1
      · obtain ⟨rfl, rfl⟩ := b; exact fun e => hc1 e.symm
      exact hc _ _ (h1H u v huv a b)
