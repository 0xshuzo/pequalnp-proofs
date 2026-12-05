import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147874_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_147874_aux

open PEqualNP.Outside.L_meta_147874_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147874 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884347133664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
