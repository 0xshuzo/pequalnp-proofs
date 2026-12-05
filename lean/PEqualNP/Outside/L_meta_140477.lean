import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140477
private def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [0, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140477

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_140477 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9570149210390528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140477.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.Outside.L_meta_140477.witness, PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
