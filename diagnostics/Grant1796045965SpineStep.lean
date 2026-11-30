import PEqualNP.Defs
namespace Grant1796045965.SpineStep
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

theorem parent {A B R : Clause V} (step : IsResolvent A B R)
    (pure : ∀ t ∈ R, t.2 = true) (outside : V → Bool) :
    (∀ t ∈ A, t.2 = true) ∧
    (A.filter (fun t => outside t.1)).card ≤ (R.filter (fun t => outside t.1)).card + 1 := by
  obtain ⟨v, av, bv, rfl⟩ := step
  have sub : A.erase (v,true) ⊆ A.erase (v,true) ∪ B.erase (v,false) :=
    Finset.subset_union_left
  constructor
  · intro t ht
    by_cases e : t = (v,true)
    · simpa only [e]
    · exact pure t (sub (Finset.mem_erase.mpr ⟨e,ht⟩))
  · let D := A.erase (v,true) ∪ B.erase (v,false)
    have small : A.filter (fun t => outside t.1) ⊆
        insert (v,true) (D.filter (fun t => outside t.1)) := by
      intro t ht
      obtain ⟨inA, out⟩ := Finset.mem_filter.mp ht
      by_cases e : t = (v,true)
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨sub (Finset.mem_erase.mpr ⟨e,inA⟩),out⟩))
    exact (Finset.card_le_card small).trans (Finset.card_insert_le _ _)

end Grant1796045965.SpineStep
