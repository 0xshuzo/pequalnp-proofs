import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152244_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_152244_aux

open PEqualNP.Outside.L_meta_152244_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152244 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293822573343932416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
