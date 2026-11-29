import PEqualNP.Defs

namespace PolarExpansion9743
variable {V : Type} [DecidableEq V]

theorem conjunction (f : Finset V→Prop) (mon : ∀{A B},A⊆B→f A→f B) (X T : Finset V) :
    f X ↔ ((∃t∈T,t∈X) ∨ f (X \ T)) ∧ ∀t∈T,f (insert t X) := by
  classical
  constructor
  · intro ok
    refine ⟨?_,fun t _=>mon (Finset.subset_insert t X) ok⟩
    by_cases h : ∃ t∈T,t∈X
    · exact Or.inl h
    · right
      apply mon _ ok
      exact fun v m=>Finset.mem_sdiff.mpr ⟨m,fun z=>h ⟨v,z,m⟩⟩
  · rintro ⟨branch,all⟩
    rcases branch with ⟨t,ht,mem⟩|raw
    · simpa [Finset.insert_eq_of_mem mem] using all t ht
    · exact mon Finset.sdiff_subset raw

theorem disjunction (f : Finset V→Prop) (mon : ∀{A B},A⊆B→f A→f B) (X T : Finset V) :
    f X ↔ (T⊆X ∧ f (X∪T)) ∨ ∃ t∈T,f (X.erase t) := by
  classical
  constructor
  · intro yes
    by_cases h : T⊆X
    · exact Or.inl ⟨h,mon (fun _ q=>Finset.mem_union_left _ q) yes⟩
    · right
      obtain ⟨t,ht,off⟩ : ∃t∈T,t∉X := by
        by_contra! no
        exact h (fun _ mem=>no _ mem)
      exact ⟨t,ht,by simpa [Finset.erase_eq_of_notMem off] using yes⟩
  · rintro (⟨inc,yes⟩|⟨t,_,yes⟩)
    · exact mon (Finset.union_subset (fun _ m=>m) inc) yes
    · exact mon (Finset.erase_subset _ _) yes
end PolarExpansion9743
