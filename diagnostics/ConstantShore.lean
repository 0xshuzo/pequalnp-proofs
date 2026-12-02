import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755.ConstantShore

/-- One summand after some input positions have been replaced by constants.
A disabled term is absent from the outer disjunction. -/
structure Part (V : Type) where
  enabled : Prop
  leftOne : Prop
  leftRaw : Prop
  rightOne : Prop
  leaves : Set V

def Fires {V} (p : Part V) (c : V) (X : V → Prop) : Prop :=
  p.enabled ∧ (p.leftOne ∨ p.leftRaw ∧ X c) ∧
    (p.rightOne ∨ ∃ v ∈ p.leaves, X v)

def Owns {V} (c : V) (leaves : Set V) (a b : V) :=
  (c=a ∧ b∈leaves) ∨ (c=b ∧ a∈leaves)

theorem must_supply_both {V} {p : Part V} {c a b : V}
    (single : ∀ w, ¬ Fires p c (fun x => x=w))
    (pair : Fires p c (fun x => x=a ∨ x=b)) :
    p.enabled ∧ ¬ p.leftOne ∧ p.leftRaw ∧ ¬ p.rightOne ∧ Owns c p.leaves a b := by
  obtain ⟨en,l,r⟩ := pair
  have nl : ¬ p.leftOne := by
    intro one
    rcases r with oneR | ⟨w, hw, _⟩
    · exact single a ⟨en,Or.inl one,Or.inl oneR⟩
    · exact single w ⟨en,Or.inl one,Or.inr ⟨w,hw,rfl⟩⟩
  obtain ⟨raw,cc⟩ := l.resolve_left nl
  have nr : ¬ p.rightOne := fun one => single c ⟨en,Or.inr ⟨raw,rfl⟩,Or.inl one⟩
  obtain ⟨w,hw,ww⟩ := r.resolve_left nr
  have different : w ≠ c := by
    intro eq
    exact single c ⟨en,Or.inr ⟨raw,rfl⟩,Or.inr ⟨w,hw,eq⟩⟩
  refine ⟨en,nl,raw,nr,?_⟩
  rcases cc with ca|cb <;> rcases ww with wa|wb
  · exact (different (wa.trans ca.symm)).elim
  · exact Or.inl ⟨ca,wb ▸ hw⟩
  · exact Or.inr ⟨cb,wa ▸ hw⟩
  · exact (different (wb.trans cb.symm)).elim

/-- When the old graph edges were assigned once, their two endpoints force the
original physical summand and its corresponding retained spoke on a constant face. -/
theorem every_spoke {I V : Type} (center : I → V) (spokes : I → Set V)
    (p : I → Part V) (sub : ∀ i, (p i).leaves ⊆ spokes i)
    (loopless : ∀ i, center i ∉ spokes i)
    (unique : ∀ i j a b, Owns (center i) (spokes i) a b →
      Owns (center j) (spokes j) a b → i=j)
    (single : ∀ j w, ¬ Fires (p j) (center j) (fun x => x=w))
    (edges : ∀ i w, w∈spokes i → ∃ j, Fires (p j) (center j) (fun x => x=center i ∨ x=w)) :
    ∀ i w, w∈spokes i → (p i).enabled ∧ ¬ (p i).leftOne ∧
      (p i).leftRaw ∧ ¬ (p i).rightOne ∧ w∈(p i).leaves := by
  intro i w hw
  obtain ⟨j, fired⟩ := edges i w hw
  obtain ⟨en,nl,raw,nr,own⟩ := must_supply_both (single j) fired
  have old : Owns (center j) (spokes j) (center i) w := by
    rcases own with ⟨h,m⟩ | ⟨h,m⟩
    · exact Or.inl ⟨h,sub j m⟩
    · exact Or.inr ⟨h,sub j m⟩
  have ji := unique j i (center i) w old (Or.inl ⟨rfl,hw⟩)
  subst j
  refine ⟨en,nl,raw,nr,?_⟩
  rcases own with ⟨_,m⟩ | ⟨eq,_⟩
  · exact m
  · exact (loopless i (eq.symm ▸ hw)).elim

end PEqualNP.Outside.L_meta_9755.ConstantShore
