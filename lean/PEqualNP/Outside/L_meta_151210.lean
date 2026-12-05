import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151210_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_151210_aux

open PEqualNP.Outside.L_meta_151210_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151210 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68961734382387285 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
