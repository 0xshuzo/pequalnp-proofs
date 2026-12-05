import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153792

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 1]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153792

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_153792 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388629705309064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_153792.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153792.witness]
  · decide
  · decide +kernel
