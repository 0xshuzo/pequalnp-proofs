import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147778_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_147778_aux

open PEqualNP.Outside.L_meta_147778_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147778 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158509296088724479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
