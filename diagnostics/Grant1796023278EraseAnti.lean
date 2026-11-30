import PEqualNP.Defs
namespace Research9755.Anti
open Finset
variable {V : Type} [DecidableEq V]
structure InputSide (V : Type) where
  positive : Finset V
  auxiliary : Finset V → Prop
  atEmpty : ∀ x, auxiliary x → auxiliary ∅
  atOne : ∀ x, auxiliary x → ∀ v ∈ x, auxiliary {v}
def hit (s x : Finset V) := ∃ v ∈ s, v ∈ x
def active (s : InputSide V) (x : Finset V) := hit s.positive x ∨ s.auxiliary x
theorem erase (l r : InputSide V) (f : Finset V → Prop)
    (safe : ∀ x, active l x → active r x → f x) (empty : ¬f ∅)
    (one : ∀ v, ¬f {v}) (x : Finset V) :
    (active l x ∧ active r x) ↔ (hit l.positive x ∧ hit r.positive x) := by
  constructor
  · rintro ⟨lh,rh⟩
    rcases lh with lp|la
    · rcases rh with rp|ra
      · exact ⟨lp,rp⟩
      · obtain ⟨v,vs,vx⟩ := lp
        exact False.elim (one v (safe {v} (Or.inl ⟨v,vs,mem_singleton_self _⟩)
          (Or.inr (r.atOne x ra v vx))))
    · rcases rh with rp|ra
      · obtain ⟨v,vs,vx⟩ := rp
        exact False.elim (one v (safe {v} (Or.inr (l.atOne x la v vx))
          (Or.inl ⟨v,vs,mem_singleton_self _⟩)))
      · exact False.elim (empty (safe ∅ (Or.inr (l.atEmpty x la)) (Or.inr (r.atEmpty x ra))))
  · rintro ⟨lpos,rpos⟩
    exact ⟨Or.inl lpos,Or.inl rpos⟩
theorem purity {I : Type} (l r : I → InputSide V) (f : Finset V → Prop)
    (rep : ∀ x, f x ↔ ∃ i, active (l i) x ∧ active (r i) x)
    (empty : ¬f ∅) (one : ∀ v, ¬f {v}) :
    ∀ x, f x ↔ ∃ i, hit (l i).positive x ∧ hit (r i).positive x := by
  intro x
  rw [rep]
  exact exists_congr fun i => erase _ _ f (fun y a b => (rep y).2 ⟨i,a,b⟩) empty one x
end Research9755.Anti
