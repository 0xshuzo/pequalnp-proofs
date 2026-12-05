import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152630

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152630

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_152630 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263505978392704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_152630.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152630.witness]
  · decide
  · decide +kernel
