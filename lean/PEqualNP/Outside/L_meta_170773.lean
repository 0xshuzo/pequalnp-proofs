import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170773

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.and, [4, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [11, 6]⟩]
  output := 12

end PEqualNP.Outside.L_meta_170773

theorem PEqualNP.Outside.L_meta_170773 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670572477959360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_170773.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_170773.witnessCircuit] at hg
    aesop
  · decide
  · intro x
    decide +revert
