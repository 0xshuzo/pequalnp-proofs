import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154971_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_154971_aux

open PEqualNP.Outside.L_meta_154971_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154971 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33493503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
