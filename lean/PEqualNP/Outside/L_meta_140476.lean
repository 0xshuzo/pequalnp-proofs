import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140476_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 6]⟩], 9⟩

end PEqualNP.Outside.L_meta_140476_aux

open PEqualNP.Outside.L_meta_140476_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738554676554410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
