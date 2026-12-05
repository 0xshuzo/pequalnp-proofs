import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156151_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_156151_aux

open PEqualNP.Outside.L_meta_156151_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156151 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446683381526677708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
