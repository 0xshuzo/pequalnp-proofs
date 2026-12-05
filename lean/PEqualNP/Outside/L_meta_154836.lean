import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154836_aux
open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_154836_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_154836 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838254677529985023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_154836_aux.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154836_aux.witness]
  · decide
  · decide
