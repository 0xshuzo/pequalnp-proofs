import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24750 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a x y : Fin n),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    x ≠ a → y ≠ a → adj a x = false → adj a y = false →
    (∀ v, v ≠ a → v ≠ x → v ≠ y → adj a v = true) →
    ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ((∃ b : Fin n → Bool, ∀ u v, u ≠ a → v ≠ a → u ≠ x → v ≠ x → adj u v = true → b u ≠ b v) ∨
      (∃ b : Fin n → Bool, ∀ u v, u ≠ a → v ≠ a → u ≠ y → v ≠ y → adj u v = true → b u ≠ b v) ∨
      (adj x y = false ∧
        ∃ b : Fin n → Bool, ∀ u v, u ≠ a → v ≠ a → u ≠ x → v ≠ x → u ≠ y → v ≠ y →
          adj u v = true → b u ≠ b v))) := by
  intro n adj a x y hsym hirr hxa hya hax hay hall
  classical
  have key : ∀ T : Fin n → Prop, (∀ u v, T u → T v → adj u v = false) →
      (∃ b : Fin n → Bool, ∀ u v, ¬ T u → ¬ T v → adj u v = true → b u ≠ b v) →
      ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v := by
    intro T hT hB
    obtain ⟨b, hb⟩ := hB
    refine ⟨fun u => if T u then 2 else if b u = true then 1 else 0, ?_⟩
    intro u v huv
    show (if T u then (2 : Fin 3) else if b u = true then 1 else 0) ≠
      (if T v then (2 : Fin 3) else if b v = true then 1 else 0)
    by_cases hu : T u <;> by_cases hv : T v
    · rw [hT u v hu hv] at huv
      exact absurd huv (by decide)
    · rw [if_pos hu, if_neg hv]
      cases b v <;> decide
    · rw [if_neg hu, if_pos hv]
      cases b u <;> decide
    · rw [if_neg hu, if_neg hv]
      have := hb u v hu hv huv
      revert this
      cases b u <;> cases b v <;> decide
  have hb3 : ∀ p q r : Fin 3, p ≠ r → q ≠ r → p ≠ q →
      decide (p = (if r = 0 then 1 else 0)) ≠ decide (q = (if r = 0 then 1 else 0)) := by
    decide
  constructor
  · rintro ⟨c, hc⟩
    have hca : ∀ v, v ≠ a → v ≠ x → v ≠ y → c v ≠ c a := by
      intro v h1 h2 h3 h
      exact hc a v (hall v h1 h2 h3) h.symm
    by_cases hx : c x = c a
    · by_cases hy : c y = c a
      · right; right
        refine ⟨?_, fun u => decide (c u = (if c a = 0 then 1 else 0)), ?_⟩
        · by_contra hxy
          have hxy' : adj x y = true := by simpa using hxy
          exact hc x y hxy' (hx.trans hy.symm)
        · intro u v hua hva hux hvx huy hvy huv
          exact hb3 (c u) (c v) (c a) (hca u hua hux huy) (hca v hva hvx hvy) (hc u v huv)
      · left
        refine ⟨fun u => decide (c u = (if c a = 0 then 1 else 0)), ?_⟩
        intro u v hua hva hux hvx huv
        have hu' : c u ≠ c a := by
          by_cases huy : u = y
          · rw [huy]; exact hy
          · exact hca u hua hux huy
        have hv' : c v ≠ c a := by
          by_cases hvy : v = y
          · rw [hvy]; exact hy
          · exact hca v hva hvx hvy
        exact hb3 (c u) (c v) (c a) hu' hv' (hc u v huv)
    · right; left
      refine ⟨fun u => decide (c u = (if c a = 0 then 1 else 0)), ?_⟩
      intro u v hua hva huy hvy huv
      have hu' : c u ≠ c a := by
        by_cases hux : u = x
        · rw [hux]; exact hx
        · exact hca u hua hux huy
      have hv' : c v ≠ c a := by
        by_cases hvx : v = x
        · rw [hvx]; exact hx
        · exact hca v hva hvx hvy
      exact hb3 (c u) (c v) (c a) hu' hv' (hc u v huv)
  · rintro (⟨b, hb⟩ | ⟨b, hb⟩ | ⟨hxy, b, hb⟩)
    · apply key (fun u => u = a ∨ u = x)
      · rintro u v (rfl | rfl) (rfl | rfl)
        all_goals first
          | exact hirr _
          | exact hax
          | (rw [hsym]; exact hax)
      · exact ⟨b, fun u v hu hv huv => hb u v (fun h => hu (Or.inl h)) (fun h => hv (Or.inl h))
          (fun h => hu (Or.inr h)) (fun h => hv (Or.inr h)) huv⟩
    · apply key (fun u => u = a ∨ u = y)
      · rintro u v (rfl | rfl) (rfl | rfl)
        all_goals first
          | exact hirr _
          | exact hay
          | (rw [hsym]; exact hay)
      · exact ⟨b, fun u v hu hv huv => hb u v (fun h => hu (Or.inl h)) (fun h => hv (Or.inl h))
          (fun h => hu (Or.inr h)) (fun h => hv (Or.inr h)) huv⟩
    · apply key (fun u => u = a ∨ u = x ∨ u = y)
      · rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl)
        all_goals first
          | exact hirr _
          | exact hax
          | exact hay
          | exact hxy
          | (rw [hsym]; exact hax)
          | (rw [hsym]; exact hay)
          | (rw [hsym]; exact hxy)
      · exact ⟨b, fun u v hu hv huv => hb u v (fun h => hu (Or.inl h)) (fun h => hv (Or.inl h))
          (fun h => hu (Or.inr (Or.inl h))) (fun h => hv (Or.inr (Or.inl h)))
          (fun h => hu (Or.inr (Or.inr h))) (fun h => hv (Or.inr (Or.inr h))) huv⟩
