import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143264_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_143264_aux

open PEqualNP.Outside.L_meta_143264_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143264 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6302602376435990527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
