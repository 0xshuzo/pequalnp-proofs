import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25044 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) → adj a b = true →
    (∀ v, v ≠ a → v ≠ b → (adj a v = true ∨ adj b v = true)) →
    let rest : Fin n → Prop := fun v => v ≠ a ∧ v ≠ b
    let same : Fin n → Fin n → Prop := fun u v =>
      adj a u = adj a v ∧ adj b u = adj b v ∧ ¬ (adj a u = true ∧ adj b u = true)
    let step : Fin n × Bool → Fin n × Bool → Prop := fun p q =>
      rest p.1 ∧ rest q.1 ∧
      ((p.2 = true ∧ q.2 = false ∧ adj p.1 q.1 = true) ∨
       (p.2 = false ∧ q.2 = true ∧
         ((adj p.1 q.1 = true ∧ same p.1 q.1) ∨ (p.1 = q.1 ∧ adj a q.1 = true ∧ adj b q.1 = true))))
    ∀ p q : Fin n × Bool, Relation.TransGen step p q →
      Relation.TransGen step (q.1, !q.2) (p.1, !p.2)
  ) := by
  intro n adj a b _ hsym _ _ rest same step p q hpq
  have key : ∀ x y : Fin n × Bool, step x y → step (y.1, !y.2) (x.1, !x.2) := by
    rintro ⟨u, x⟩ ⟨v, y⟩ ⟨hu, hv, h⟩
    refine ⟨hv, hu, ?_⟩
    rcases h with ⟨rfl, rfl, huv⟩ | ⟨rfl, rfl, ⟨huv, h1, h2, h3⟩ | ⟨rfl, h1, h2⟩⟩
    · left
      exact ⟨rfl, rfl, by rw [hsym]; exact huv⟩
    · right
      refine ⟨rfl, rfl, Or.inl ⟨by rw [hsym]; exact huv, h1.symm, h2.symm, ?_⟩⟩
      rw [← h1, ← h2]
      exact h3
    · right
      exact ⟨rfl, rfl, Or.inr ⟨rfl, h1, h2⟩⟩
  have hrev : ∀ x y : Fin n × Bool, Relation.TransGen step x y →
      Relation.TransGen step (y.1, !y.2) (x.1, !x.2) := by
    intro x y hxy
    induction hxy with
    | single h => exact Relation.TransGen.single (key _ _ h)
    | tail _ h ih => exact Relation.TransGen.head (key _ _ h) ih
  exact hrev p q hpq
