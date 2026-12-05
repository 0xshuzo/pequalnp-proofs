import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148180_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 0]⟩], 9⟩

end PEqualNP.Outside.L_meta_148180_aux

open PEqualNP.Outside.L_meta_148180_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148180 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440739275636648618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
