import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155942_aux
open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_155942_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_155942 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17195003549239476224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_155942_aux.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155942_aux.witness]
  · decide
  · decide
