import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168112

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.and, [1, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 0]⟩]
  output := 10

end PEqualNP.Outside.L_meta_168112

theorem PEqualNP.Outside.L_meta_168112 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9982941641885483008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_168112.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_168112.witnessCircuit] at hg
    aesop
  · decide
  · intro x
    decide +revert
