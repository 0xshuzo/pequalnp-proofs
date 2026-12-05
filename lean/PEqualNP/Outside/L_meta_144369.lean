import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144369

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [10, 2]⟩]
  output := 11

end PEqualNP.Outside.L_meta_144369

theorem PEqualNP.Outside.L_meta_144369 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641274976825536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_144369.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_144369.witnessCircuit] at hg
    aesop
  · decide
  · intro x
    decide +revert
