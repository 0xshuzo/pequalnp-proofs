import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_9838.ProbeBill
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

/-- Count pairs of physical assignments which change the demanded decoder
output. A named input port may change on only one pair, and different
physical names may represent aliases of the same purchased signal. -/
theorem physical {n k s : Nat} (f : (Fin n → Bool) → Bool)
    (low high : Fin k → Fin n → Bool)
    (move : ∀ j, f (low j) ≠ f (high j))
    (unique : ∀ i j p, low i p ≠ high i p → low j p ≠ high j p → i = j)
    (has : HasCircuitSize n f s) : k ≤ s + 1 := by
  classical
  obtain ⟨C,ok,sz,run⟩ := has
  have price : C.gates.length ≤ s := sz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hs
  have touch : ∀ j, ∃ p ∈ S, low j p ≠ high j p := by
    intro j
    by_contra! no
    apply move j
    have hag := (agree_wiresFrom (low j) (high j) C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro p hp
        exact no p hp)
    rw [←run,←run]
    exact hag
  choose atPort mem differs using touch
  let tag : Fin k → ↥S := fun i => ⟨atPort i,mem i⟩
  have inj : Function.Injective tag := by
    intro i j eq
    have val : atPort i = atPort j := congrArg Subtype.val eq
    apply unique i j (atPort j) (val ▸ differs i) (differs j)
  have cnt : k ≤ S.card := by
    simpa using Fintype.card_le_of_injective tag inj
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion,Finset.card_singleton,zero_add] at hc
  rw [←hs] at hc
  omega
end PEqualNP.Outside.L_meta_9838.ProbeBill
