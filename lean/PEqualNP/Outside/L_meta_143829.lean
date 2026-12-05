import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143829_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_143829_aux

open PEqualNP.Outside.L_meta_143829_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143829 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674937295934324736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
