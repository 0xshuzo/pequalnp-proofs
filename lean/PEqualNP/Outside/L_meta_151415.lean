import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151415_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_151415_aux

open PEqualNP.Outside.L_meta_151415_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611404547745579008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
