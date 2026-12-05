import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156073_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 5]⟩], 13⟩

end PEqualNP.Outside.L_meta_156073_aux

open PEqualNP.Outside.L_meta_156073_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868031517297475584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
