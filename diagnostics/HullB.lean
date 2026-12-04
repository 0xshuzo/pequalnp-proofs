import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_121_aux.Flat
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
def zeros (C : LinClause V) : Set (V → Bool) := {a | ∀ e ∈ C, ¬LinEqSat a e}
def hull (S : Set (V → Bool)) : Set (V → Bool) :=
  {a | ∀ e : LinEq V, (∀ b ∈ S, ¬LinEqSat b e) → ¬LinEqSat a e}

theorem hull_mem {S : Set (V → Bool)} {a} (h : a ∈ S) : a ∈ hull S := fun e he => he _ h

theorem weak {A T : LinClause V} (h : ∀ a, LinClauseSat a A → LinClauseSat a T) :
    zeros T ⊆ zeros A := by
  intro a ha e he sat
  obtain ⟨d,hd,sd⟩ := h a ⟨e,he,sat⟩
  exact ha d hd sd

private theorem opposite (a : V → Bool) (f : Finset V) :
    ¬LinEqSat a (f,false) → LinEqSat a (f,true) := by
  simp [LinEqSat]

theorem cut {A B R : LinClause V} (h : IsLinResolvent A B R) :
    Disjoint (zeros A) (zeros B) ∧ zeros R ⊆ zeros A ∪ zeros B ∧
    hull (zeros A ∪ zeros R) ∩ hull (zeros B ∪ zeros R) = zeros R := by
  classical
  rcases h with ⟨f,pa,pb,rfl⟩
  let R := A.erase (f,false) ∪ B.erase (f,true)
  refine ⟨Set.disjoint_left.mpr ?_,?_,?_⟩
  · intro a ha hb
    exact hb _ pb (opposite a f (ha _ pa))
  · intro a ha
    by_cases sat : LinEqSat a (f,false)
    · right
      intro e he s
      by_cases eq : e = (f,true)
      · subst e
        have impossible : false = true := sat.mp (s.mpr rfl)
        cases impossible
      · exact ha e (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq,he⟩)) s
    · left
      intro e he s
      by_cases eq : e = (f,false)
      · subst e; exact sat s
      · exact ha e (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,he⟩)) s
  · apply Set.Subset.antisymm
    · rintro a ⟨ha,hb⟩ e he
      rcases Finset.mem_union.mp he with le | ri
      · apply ha e
        intro b s
        rcases s with s | s
        · exact s e (Finset.mem_erase.mp le).2
        · exact s e (Finset.mem_union_left _ le)
      · apply hb e
        intro b s
        rcases s with s | s
        · exact s e (Finset.mem_erase.mp ri).2
        · exact s e (Finset.mem_union_right _ ri)
    · intro a ha
      exact ⟨hull_mem (Or.inr ha),hull_mem (Or.inr ha)⟩
end PEqualNP.Outside.L_pcx_121_aux.Flat
