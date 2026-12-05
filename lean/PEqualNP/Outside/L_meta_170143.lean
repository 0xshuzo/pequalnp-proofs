import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170143

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [10, 9]⟩]
  output := 11

end PEqualNP.Outside.L_meta_170143

theorem PEqualNP.Outside.L_meta_170143 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187201948549320463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_170143.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_170143.witnessCircuit] at hg
    aesop
  · decide
  · intro x
    decide +revert
