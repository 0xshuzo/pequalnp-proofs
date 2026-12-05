import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140183_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_140183_aux

open PEqualNP.Outside.L_meta_140183_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140183 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746994885677285376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
