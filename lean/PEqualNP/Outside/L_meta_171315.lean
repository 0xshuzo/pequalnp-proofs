import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171315

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.and, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [10, 9]⟩]
  output := 11

end PEqualNP.Outside.L_meta_171315

theorem PEqualNP.Outside.L_meta_171315 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919131754134538376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_171315.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_171315.witnessCircuit] at hg
    aesop
  · decide
  · intro x
    decide +revert
