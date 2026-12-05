import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153881_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_153881_aux

open PEqualNP.Outside.L_meta_153881_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443084903306231808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
