import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25593 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ u v, adj u v = true → c u ≠ c v) →
  (∀ k : Fin 3, ∃ u v : Fin n, u ≠ v ∧ c u = k ∧ c v = k) →
  ((∀ c' : Fin n → Fin 3, (∀ u v, adj u v = true → c' u ≠ c' v) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) ↔
   (∀ a b : Fin n, a ≠ b → c a = c b →
      ¬ ∃ c' : Fin n → Fin 3, (∀ u v, adj u v = true → c' u ≠ c' v) ∧ c' a ≠ c' b)) := by
  intro n adj c hsym hirr hc hcls
  constructor
  · intro hU a b hab hcab hex
    obtain ⟨c', hc', hne⟩ := hex
    obtain ⟨π, hπ⟩ := hU c' hc'
    apply hne
    rw [hπ a, hπ b, hcab]
  · intro hN c' hc'
    have hconst : ∀ a b : Fin n, c a = c b → c' a = c' b := by
      intro a b hcab
      by_cases hab : a = b
      · rw [hab]
      · by_contra hne
        exact hN a b hab hcab ⟨c', hc', hne⟩
    have hrep : ∀ k : Fin 3, c (Classical.choose (hcls k)) = k := fun k =>
      (Classical.choose_spec (Classical.choose_spec (hcls k))).2.1
    have hf : ∀ v : Fin n, c' v = c' (Classical.choose (hcls (c v))) :=
      fun v => hconst v (Classical.choose (hcls (c v))) (hrep (c v)).symm
    have hinj : Function.Injective (fun k : Fin 3 => c' (Classical.choose (hcls k))) := by
      apply Finite.injective_iff_surjective.mpr
      intro z
      by_contra hz
      have hz' : ∀ v : Fin n, c' v ≠ z := fun v h => hz ⟨c v, (hf v).symm.trans h⟩
      obtain ⟨a, b, hab, ha, hb⟩ := hcls 0
      apply hN a b hab (ha.trans hb.symm)
      apply Exists.intro (fun v => if v = a then z else c' v)
      constructor
      · intro u w huw
        show (if u = a then z else c' u) ≠ (if w = a then z else c' w)
        by_cases h1 : u = a
        · by_cases h2 : w = a
          · rw [h1, h2, hirr a] at huw
            exact absurd huw Bool.false_ne_true
          · rw [if_pos h1, if_neg h2]
            exact fun h => hz' w h.symm
        · by_cases h2 : w = a
          · rw [if_neg h1, if_pos h2]
            exact hz' u
          · rw [if_neg h1, if_neg h2]
            exact hc' u w huw
      · have hba : b ≠ a := fun h => hab h.symm
        show (if a = a then z else c' a) ≠ (if b = a then z else c' b)
        rw [if_pos rfl, if_neg hba]
        exact fun h => hz' b h.symm
    apply Exists.intro (Equiv.ofBijective (fun k : Fin 3 => c' (Classical.choose (hcls k)))
      ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
    intro v
    exact hf v
