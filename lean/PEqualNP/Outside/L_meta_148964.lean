import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148964_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [11, 1]⟩], 12⟩

end PEqualNP.Outside.L_meta_148964_aux

open PEqualNP.Outside.L_meta_148964_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148964 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14178673875117703296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
