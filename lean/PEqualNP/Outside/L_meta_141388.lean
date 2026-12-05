import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141388
private def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩], 9⟩
end PEqualNP.Outside.L_meta_141388

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_141388 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102336926089215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141388.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.Outside.L_meta_141388.witness, PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
