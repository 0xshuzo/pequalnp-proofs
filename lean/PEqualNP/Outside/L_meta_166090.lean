import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166090

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.not, [0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [10, 9]⟩]
  output := 11

end PEqualNP.Outside.L_meta_166090

theorem PEqualNP.Outside.L_meta_166090 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9862263937852886220 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_166090.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_166090.witnessCircuit] at hg
    aesop
  · decide
  · intro x
    decide +revert
