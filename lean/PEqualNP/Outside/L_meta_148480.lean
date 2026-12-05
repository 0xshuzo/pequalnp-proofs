import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148480_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_148480_aux

open PEqualNP.Outside.L_meta_148480_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153151244275329706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
