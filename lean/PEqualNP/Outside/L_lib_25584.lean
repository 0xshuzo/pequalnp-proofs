import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25584_aux
end PEqualNP.Outside.L_lib_25584_aux

theorem PEqualNP.Outside.L_lib_25584 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (Finset.univ.filter (fun d : Fin n → Fin 3 => ∀ u v, adj u v = true → d u ≠ d v)).card = 6 →
  (∀ u v, adj u v = true → c u ≠ c v) →
  let closed : Finset (Fin n) → Prop := fun X =>
    ∀ w x y, x ∈ X → y ∈ X → adj w x = true → adj w y = true → c x ≠ c y → w ∈ X
  ∀ P : Finset (Fin n),
    (∀ X : Finset (Fin n), P ⊆ X → closed X → X = Finset.univ) ↔
    (∀ X : Finset (Fin n), closed X → X ≠ Finset.univ → ∃ v ∈ P, v ∉ X)) := by
  intro n adj c _ _ _ _
  dsimp only
  intro P
  constructor
  · intro h X hclosed hproper
    apply Classical.byContradiction
    intro hmissing
    apply hproper
    refine h X ?_ hclosed
    intro v hv
    exact Classical.byContradiction (fun hvX => hmissing ⟨v, hv, hvX⟩)
  · intro h X hsub hclosed
    apply Classical.byContradiction
    intro hproper
    obtain ⟨v, hv, hvX⟩ := h X hclosed hproper
    exact hvX (hsub hv)
