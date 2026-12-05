import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142707_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_142707_aux

open PEqualNP.Outside.L_meta_142707_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142707 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72395364009980723 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
