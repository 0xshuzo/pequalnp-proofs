import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149006_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149006_aux

open PEqualNP.Outside.L_meta_149006_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8463800222088656759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
