import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150389_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_150389_aux

open PEqualNP.Outside.L_meta_150389_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150389 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395257826738380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
