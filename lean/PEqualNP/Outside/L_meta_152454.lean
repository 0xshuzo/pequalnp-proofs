import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152454_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_152454_aux

open PEqualNP.Outside.L_meta_152454_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213486143631520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
