import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.ResidualLift
variable {V I : Type}

def Clean (D : V → V → Prop) (X : V → Prop) : Prop :=
  ∀ a b, X a → X b → ¬ D a b

def Hit (K : V → V → Prop) (X : V → Prop) : Prop :=
  ∃ a b, X a ∧ X b ∧ K a b

def Signed (P N X : V → Prop) : Prop := (∃ v, X v ∧ P v) ∨ ∃ v, (¬ X v) ∧ N v
def Lift (D : V → V → Prop) (P N X : V → Prop) : Prop :=
  ∃ v, X v ∧ (P v ∨ ∃ u, N u ∧ D v u)

theorem weaker {D : V → V → Prop} {P N X : V → Prop} (clean : Clean D X)
    (h : Lift D P N X) : Signed P N X := by
  obtain ⟨v,hv,p|⟨u,n,d⟩⟩ := h
  · exact Or.inl ⟨v,hv,p⟩
  · exact Or.inr ⟨u,fun hu => clean v u hv hu d,n⟩

theorem forceLift {D K : V → V → Prop} (symm : Symmetric D) {P N X : V → Prop}
    (separate : ∀ v, P v → ¬ N v) (eligible : Clean D N)
    (force : ∀ Z, Clean D Z → Hit K Z → Signed P N Z)
    (clean : Clean D X) (edge : Hit K X) : Lift D P N X := by
  classical
  by_contra no
  have far (v u) (hv : X v) (nu : N u) : ¬ D v u :=
    fun d => no ⟨v,hv,Or.inr ⟨u,nu,d⟩⟩
  let Z := fun v => X v ∨ N v
  have independent : Clean D Z := by
    intro a b ha hb
    rcases ha with xa|na <;> rcases hb with xb|nb
    · exact clean a b xa xb
    · exact far a b xa nb
    · exact fun d => far b a xb na (symm d)
    · exact eligible a b na nb
  obtain ⟨a,b,ha,hb,e⟩ := edge
  rcases force Z independent ⟨a,b,Or.inl ha,Or.inl hb,e⟩ with ⟨v,hv,p⟩|⟨v,hv,n⟩
  · rcases hv with x|n
    · exact no ⟨v,x,Or.inl p⟩
    · exact separate v p n
  · exact hv (Or.inr n)

theorem exactOnCare {D K : V → V → Prop} (symm : Symmetric D)
    {P N : I → V → Prop} (sep : ∀ i v, P i v → ¬ N i v)
    (agree : ∀ X, Clean D X → ((∀ i, Signed (P i) (N i) X) ↔ Hit K X))
    (X : V → Prop) (clean : Clean D X) :
    (∀ i, Clean D (N i) → Lift D (P i) (N i) X) ↔ Hit K X := by
  classical
  constructor
  · intro h
    apply (agree X clean).mp
    intro i
    by_cases ok : Clean D (N i)
    · exact weaker clean (h i ok)
    · by_contra absent
      apply ok
      intro a b na nb
      apply clean a b
      · by_contra xa
        exact absent (Or.inr ⟨a,xa,na⟩)
      · by_contra xb
        exact absent (Or.inr ⟨b,xb,nb⟩)
  · intro e i ok
    apply forceLift symm (sep i) ok _ clean e
    intro Z good hit
    exact (agree Z good).mpr hit i

end PEqualNP.Outside.L_meta_9838.ResidualLift
