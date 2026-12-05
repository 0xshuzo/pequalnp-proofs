import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168479

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.and, [5, 0]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 9]⟩]
  output := 11

end PEqualNP.Outside.L_meta_168479

theorem PEqualNP.Outside.L_meta_168479 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5533798045567418368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_168479.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_168479.witnessCircuit] at hg
    aesop
  · decide
  · intro x
    decide +revert
