import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25065_aux

theorem card_ne_lt (s : ℕ) (hs : 3 ≤ s) (k : Fin 3) :
    Fintype.card {j : Fin 3 // j ≠ k} < Fintype.card (Fin s) := by
  have h2 : Fintype.card {j : Fin 3 // j ≠ k} = 2 := by
    fin_cases k <;> rfl
  rw [h2, Fintype.card_fin]
  omega

end PEqualNP.Outside.L_lib_25065_aux

theorem PEqualNP.Outside.L_lib_25065 : ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
  (∀ x y, Adj x y → Adj y x) →
  ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
  (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
    ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
  3 ≤ s → ∀ k : Fin 3, ∃ v, c v = k := by
  intro s Adj hsym c hc huniq hs k
  by_contra hk0
  have hk : ∀ v, c v ≠ k := fun v hv => hk0 ⟨v, hv⟩
  obtain ⟨x, y, hxy, hxyc⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun v => (⟨c v, hk v⟩ : {j : Fin 3 // j ≠ k}))
    (PEqualNP.Outside.L_lib_25065_aux.card_ne_lt s hs k)
  have hcxy : c x = c y := congrArg Subtype.val hxyc
  have hloop : ∀ v, ¬ Adj v v := fun v h => hc v v h rfl
  have hproper : ∀ u w, Adj u w →
      Function.update c x k u ≠ Function.update c x k w := by
    intro u w huw
    by_cases hu : u = x
    · subst hu
      have hw : w ≠ u := fun h => hloop u (h ▸ huw)
      rw [Function.update_of_ne hw]
      simp only [Function.update_self]
      exact fun h => hk w h.symm
    · by_cases hw : w = x
      · subst hw
        rw [Function.update_of_ne hu]
        simp only [Function.update_self]
        exact hk u
      · rw [Function.update_of_ne hu, Function.update_of_ne hw]
        exact hc u w huw
  obtain ⟨π, hπ⟩ := huniq _ hproper
  have h1 := hπ y
  have h2 := hπ x
  have hyx : y ≠ x := fun h => hxy h.symm
  rw [Function.update_of_ne hyx] at h1
  simp only [Function.update_self] at h2
  rw [hcxy, ← h1] at h2
  exact hk y h2.symm
