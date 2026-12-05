import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148856_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148856_aux

open PEqualNP.Outside.L_meta_148856_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148856 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4129023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
