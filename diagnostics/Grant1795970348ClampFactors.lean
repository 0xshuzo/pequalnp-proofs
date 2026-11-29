import PEqualNP.Defs

namespace ClampFactors9743

variable {V I : Type} [DecidableEq V]
def hits (X S : Finset V) : Prop := ∃ v∈S, v∈X

theorem guardClamp (f : Finset V → Prop) (mono : ∀ {X Y}, X⊆Y → f X → f Y)
    (guards : I → Finset V) (enough : ∀X, (∀ i, hits X (guards i)) → f X) (X : Finset V) :
    f X ↔ ∀ i, hits X (guards i) ∨ f (X \ guards i) := by
  classical
  constructor
  · intro yes i
    by_cases h : hits X (guards i)
    · exact Or.inl h
    · right
      have eq : X \ guards i = X := by
        ext x
        constructor
        · exact fun hx=>(Finset.mem_sdiff.mp hx).1
        · intro hx
          exact Finset.mem_sdiff.mpr ⟨hx,fun hg=>h ⟨x,hg,hx⟩⟩
      simpa [eq] using yes
  · intro portions
    by_cases every : ∀ i,hits X (guards i)
    · exact enough _ every
    · push_neg at every
      obtain ⟨i,miss⟩ := every
      exact mono (Finset.sdiff_subset) ((portions i).resolve_left miss)

theorem splitWitness (f : Finset V → Prop) (guards : I→Finset V)
    (enough : ∀X,(∀i,hits X (guards i))→f X)
    (mono : ∀ {X Y},X⊆Y→f X→f Y) (X : Finset V)
    (rest : Prop) (parts : I→Prop) (exactOn : ∀i, f (X \ guards i) ↔ rest ∨ parts i)
    [Nonempty I] : f X ↔ rest ∨ ∀i,hits X (guards i) ∨ parts i := by
  classical
  rw [guardClamp f mono guards enough]
  constructor
  · intro h
    by_cases r : rest
    · exact Or.inl r
    · right
      intro i
      rcases h i with hg|hf
      · exact Or.inl hg
      · exact Or.inr ((exactOn i).mp hf |>.resolve_left r)
  · rintro (ok|ok) i
    · exact Or.inr ((exactOn i).mpr (Or.inl ok))
    · rcases ok i with g|localCase
      · exact Or.inl g
      · exact Or.inr ((exactOn i).mpr (Or.inr localCase))
end ClampFactors9743
