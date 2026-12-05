import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152810_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [12, 3]⟩], 13⟩

end PEqualNP.Outside.L_meta_152810_aux

open PEqualNP.Outside.L_meta_152810_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152810 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966858072784640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
