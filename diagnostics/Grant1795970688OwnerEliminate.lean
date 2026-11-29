import PEqualNP.Defs

namespace OwnerElimination54
open PEqualNP.ProofComplexity

variable {V S J : Type} [Fintype V] [DecidableEq V]
def hits (x : V → Bool) (c : Clause V) := ∃ l ∈ c, x l.1 = l.2

noncomputable def ceiling (value : S → V → Bool) (own : S → J) (i : J) : Clause V := by
  classical
  exact Finset.univ.filter fun l => ∀ t, own t = i → value t l.1 ≠ l.2

theorem literalFree (value : S → V → Bool) (own : S → J) (before : J → J → Prop) :
    (∃ bank : J → Clause V, (∀ t, ¬hits (value t) (bank (own t))) ∧
      ∀ t i, before i (own t) → hits (value t) (bank i)) ↔
    (∀ t i, before i (own t) → ∃ v : V, ∀ s, own s = i → value s v ≠ value t v) := by
  classical
  constructor
  · rintro ⟨bank,dead,paid⟩ t i prior
    obtain ⟨l,member,yes⟩ := paid t i prior
    refine ⟨l.1,?_⟩
    intro s hi eq
    apply dead s
    exact ⟨l,hi.symm ▸ member,eq.trans yes⟩
  · intro sep
    refine ⟨ceiling value own,?_,?_⟩
    · intro t
      rintro ⟨l,member,yes⟩
      have h : ∀ s, own s = own t → value s l.1 ≠ l.2 := (Finset.mem_filter.mp member).2
      exact h t rfl yes
    · intro t i prior
      obtain ⟨v,sep⟩ := sep t i prior
      exact ⟨(v,value t v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,sep⟩,rfl⟩

theorem banned (value : S → V → Bool) (own : S → J) (before : J → J → Prop)
    (bank : J → Clause V) (dead : ∀ t, ¬hits (value t) (bank (own t)))
    (paid : ∀ t i, before i (own t) → hits (value t) (bank i))
    (t : S) (i : J) (prior : before i (own t))
    (blocks : ∀ v, ∃ s, own s = i ∧ value s v = value t v) : False := by
  obtain ⟨v,sep⟩ := (literalFree value own before).1 ⟨bank,dead,paid⟩ t i prior
  obtain ⟨s,hi,eq⟩ := blocks v
  exact sep s hi eq
end OwnerElimination54
