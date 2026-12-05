import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155563_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_155563_aux

open PEqualNP.Outside.L_meta_155563_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155563 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442765948203056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
