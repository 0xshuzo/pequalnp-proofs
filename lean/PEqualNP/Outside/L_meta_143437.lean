import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143437
private def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 7]⟩], 8⟩
end PEqualNP.Outside.L_meta_143437

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_143437 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421771422302208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143437.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.Outside.L_meta_143437.witness, PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
