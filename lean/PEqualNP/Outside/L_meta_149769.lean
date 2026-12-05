import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149769_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_149769_aux

open PEqualNP.Outside.L_meta_149769_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149769 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709549040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
