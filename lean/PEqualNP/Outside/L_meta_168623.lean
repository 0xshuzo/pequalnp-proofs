import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168623

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_168623

theorem PEqualNP.Outside.L_meta_168623 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573193948 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_168623.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.Outside.L_meta_168623.witness, PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
