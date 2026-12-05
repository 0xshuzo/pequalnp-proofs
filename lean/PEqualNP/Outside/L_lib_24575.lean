import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24575

theorem third (p q y z : Fin 3) : p ≠ q → y ≠ p → y ≠ q → z ≠ p → z ≠ q → y = z := by
  revert p q y z; decide

theorem perm_eq_of_two (π ρ : Equiv.Perm (Fin 3)) (a b : Fin 3) (hab : a ≠ b)
    (ha : π a = ρ a) (hb : π b = ρ b) : π = ρ := by
  ext x
  by_cases hxa : x = a
  · rw [hxa, ha]
  by_cases hxb : x = b
  · rw [hxb, hb]
  have hp : π a ≠ π b := fun h => hab (π.injective h)
  have h1 : π x ≠ π a := fun h => hxa (π.injective h)
  have h2 : π x ≠ π b := fun h => hxb (π.injective h)
  have h3 : ρ x ≠ π a := by rw [ha]; exact fun h => hxa (ρ.injective h)
  have h4 : ρ x ≠ π b := by rw [hb]; exact fun h => hxb (ρ.injective h)
  exact congrArg Fin.val (third (π a) (π b) (π x) (ρ x) hp h1 h2 h3 h4)

end PEqualNP.Outside.L_lib_24575

theorem PEqualNP.Outside.L_lib_24575 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S T : Finset (Fin n)) (u v : Fin n),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    let P := fun c : Fin n → Fin 3 => ∀ x y, adj x y = true → c x ≠ c y;
    (∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S, c' w = π (c w)) →
    (∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ T, c' w = π (c w)) →
    u ∈ S → u ∈ T → v ∈ S → v ∈ T →
    (∃ c : Fin n → Fin 3, P c ∧ c u ≠ c v) →
    ∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S ∪ T, c' w = π (c w)
  ) := by
  intro n adj S T u v _ _ P hS hT huS huT hvS hvT hsep c c' hc hc'
  obtain ⟨c0, hc0, hne0⟩ := hsep
  obtain ⟨σ, hσ⟩ := hS c0 c hc0 hc
  have hne : c u ≠ c v := by
    rw [hσ u huS, hσ v hvS]
    exact fun h => hne0 (σ.injective h)
  obtain ⟨π, hπ⟩ := hS c c' hc hc'
  obtain ⟨ρ, hρ⟩ := hT c c' hc hc'
  have heq : π = ρ := PEqualNP.Outside.L_lib_24575.perm_eq_of_two π ρ (c u) (c v) hne
    (by rw [← hπ u huS, ← hρ u huT]) (by rw [← hπ v hvS, ← hρ v hvT])
  refine ⟨π, fun w hw => ?_⟩
  rcases Finset.mem_union.mp hw with h | h
  · exact hπ w h
  · rw [heq]; exact hρ w h
