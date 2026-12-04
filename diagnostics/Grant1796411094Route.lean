import PEqualNP.Defs

namespace PEqualNP.Outside.PairedRoute189
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev termTrue (a : V → Bool) (t : KTerm V) := ∀ l ∈ t, a l.1 = l.2

def Routes (n : ℕ) (C D R : KLine V) : Prop :=
  ∃ t : KTerm V, t.card≤n ∧ ∀ a, ¬ KLineSat a R →
    (termTrue a t → ¬ KLineSat a D) ∧ (¬ termTrue a t → ¬ KLineSat a C)

theorem introRoute {C D R : KLine V} {n : ℕ} (H : IsResKAndIntro C D R)
    (w : ∀ t∈C,t.card≤n) : Routes n C D R := by
  obtain ⟨t,u,ht,hu,rfl⟩ := H
  refine ⟨t,w t ht,?_⟩
  intro a bad
  constructor
  · intro test ⟨s,hs,sat⟩
    by_cases e : s=u
    · subst s
      apply bad
      refine ⟨t∪u,by simp,?_⟩
      intro l hl
      rcases Finset.mem_union.mp hl with h|h
      · exact test l h
      · exact sat l h
    · exact bad ⟨s,Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,hs⟩)),sat⟩
  · intro test ⟨s,hs,sat⟩
    by_cases e : s=t
    · subst s; exact test sat
    · exact bad ⟨s,Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hs⟩)),sat⟩

theorem cutRoute {C D R : KLine V} {n : ℕ} (H : IsResKCut C D R)
    (w : ∀ t∈C,t.card≤n) : Routes n C D R := by
  obtain ⟨t,ht,_,_,rfl⟩ := H
  refine ⟨t,w t ht,?_⟩
  intro a bad
  constructor
  · intro test ⟨s,hs,sat⟩
    apply bad
    refine ⟨s,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hs,?_⟩),sat⟩
    intro inNeg
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp inNeg
    have h1 := test l hl
    have h2 := sat (l.1,!l.2) (Finset.mem_singleton_self _)
    simp only at h2
    rw [h1] at h2
    revert h2
    cases l.2 <;> decide
  · intro test ⟨s,hs,sat⟩
    by_cases e : s=t
    · subst s; exact test sat
    · exact bad ⟨s,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hs⟩),sat⟩

end PEqualNP.Outside.PairedRoute189
