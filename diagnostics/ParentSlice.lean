import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_aux.ParentSlice
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

/-- On the erased raw cylinder, the opposite-parent slice is determined exactly by the reader. -/
theorem opposite_slice {C D : LinClause V} {f : Finset V} {a b : Bool}
    (x : V → Bool) (own : ¬ LinClauseSat x (C.erase (f,a)))
    (off : ¬ LinEqSat x (f,b)) :
    (¬ LinClauseSat x ((C.erase (f,a)) ∪ (D.erase (f,b)))) ↔ ¬ LinClauseSat x D := by
  constructor
  · intro bad sat
    obtain ⟨l,hl,ok⟩ := sat
    have ne : l ≠ (f,b) := by
      intro eq
      subst l
      exact off ok
    exact bad ⟨l,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩),ok⟩
  · intro bad sat
    obtain ⟨l,hl,ok⟩ := sat
    rcases Finset.mem_union.mp hl with h|h
    · exact own ⟨l,h,ok⟩
    · exact bad ⟨l,Finset.mem_of_mem_erase h,ok⟩

/-- A common sample can make an entire reader and a different opposite premise free. -/
theorem two_sites {T : Type} [DecidableEq T] {S : Finset T} (a b : T)
    (different : a ≠ b) (aa : a∈S) (bb : b∈S) : 2 ≤ S.card := by
  have sub : ({a,b} : Finset T) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  simpa [different] using Finset.card_le_card sub

end PEqualNP.Outside.L_pcx_134_aux.ParentSlice
