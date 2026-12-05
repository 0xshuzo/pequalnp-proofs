import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153551_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153551_aux

open PEqualNP.Outside.L_meta_153551_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (362263822734394639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
