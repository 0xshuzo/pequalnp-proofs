import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141023_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_141023_aux

open PEqualNP.Outside.L_meta_141023_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708637265920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
