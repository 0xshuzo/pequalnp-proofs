import PEqualNP.Defs
namespace Grant1796044499.Signs
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

/-- Two nonempty ordinary disjunctions with disjoint truth sets must be
    complementary singleton literals. Either side may instead be empty. -/
theorem shape (C D : Clause V)
    (disj : ∀ x, ClauseSat x C → ¬ClauseSat x D) :
    C=∅ ∨ D=∅ ∨ ∃ v b, C={(v,b)} ∧ D={(v,!b)} := by
  classical
  by_cases c0 : C=∅
  · exact Or.inl c0
  by_cases d0 : D=∅
  · exact Or.inr (Or.inl d0)
  obtain ⟨⟨v,b⟩,hl⟩ := Finset.nonempty_iff_ne_empty.mpr c0
  obtain ⟨⟨w,c⟩,hr⟩ := Finset.nonempty_iff_ne_empty.mpr d0
  have cross {a e : V} {s t : Bool} (lc : (a,s)∈C) (ld : (e,t)∈D) : a=e ∧ t=!s := by
    by_cases eq : a=e
    · subst e
      refine ⟨rfl,?_⟩
      by_contra ne
      have same : t=s := by cases t <;> cases s <;> simp_all
      exact disj (fun _ => s) ⟨(a,s),lc,rfl⟩ ⟨(a,t),ld,same.symm⟩
    · let x (i : V) := if i=a then s else t
      exact False.elim (disj x ⟨(a,s),lc,by simp [x]⟩
        ⟨(e,t),ld,by simp [x,Ne.symm eq]⟩)
  obtain ⟨rfl,rfl⟩ := cross hl hr
  right; right
  refine ⟨v,b,Finset.ext (fun p => ?_),Finset.ext (fun p => ?_)⟩
  · obtain ⟨a,s⟩ := p
    constructor
    · intro h
      obtain ⟨rfl,hs⟩ := cross h hr
      have eq : s=b := by cases s <;> cases b <;> simp_all
      simpa [eq]
    · intro h
      exact (Finset.mem_singleton.mp h).symm ▸ hl
  · obtain ⟨a,s⟩ := p
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := cross hl h
      exact Finset.mem_singleton_self _
    · intro h
      exact (Finset.mem_singleton.mp h).symm ▸ hr
end Grant1796044499.Signs
