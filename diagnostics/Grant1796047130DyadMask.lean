import PEqualNP.Defs

namespace G1796047130
variable {V I : Type}
abbrev Input (V : Type) := V → Prop
def leq (a b : Input V) := ∀ v, a v → b v
def increasing (H : Input V → Prop) := ∀ a b, leq a b → H a → H b
def dyad (u v : V) : Input V := fun w => w=u ∨ w=v
def edges (E : V → V → Prop) (x : Input V) := ∃ u v, E u v ∧ x u ∧ x v

theorem mask_many (E : V → V → Prop) (D : Input V → Prop) (Z : I → Input V → Prop)
    (H : Input V → (I → Prop) → Prop)
    (mono : ∀ x y a b, leq x y → (∀ i, a i → b i) → H x a → H y b)
    (dmono : increasing D)
    (original : ∀ x, edges E x ↔ D x ∨ H x (fun i => Z i x))
    (lost : ∀ u v, E u v → (∃ i, Z i (dyad u v)) → D (dyad u v))
    (x : Input V) :
    edges E x ↔ D x ∨ H x (fun _ => False) := by
  classical
  constructor
  · rintro ⟨u,v,edge,up,vp⟩
    have sub : leq (dyad u v) x := by
      intro w hw
      rcases hw with rfl|rfl
      · exact up
      · exact vp
    have hit : edges E (dyad u v) := ⟨u,v,edge,Or.inl rfl,Or.inr rfl⟩
    by_cases has : ∃ i, Z i (dyad u v)
    · exact Or.inl (dmono _ _ sub (lost u v edge has))
    · rcases (original _).mp hit with d|k
      · exact Or.inl (dmono _ _ sub d)
      · exact Or.inr (mono _ _ _ _ sub (fun i hi => has ⟨i,hi⟩) k)
  · rintro (d|h)
    · exact (original x).mpr (Or.inl d)
    · exact (original x).mpr (Or.inr (mono _ _ _ _ (fun _ h => h) (fun _ h => h.elim) h))
end G1796047130
