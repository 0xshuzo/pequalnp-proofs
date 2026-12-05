import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155881_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_155881_aux

open PEqualNP.Outside.L_meta_155881_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744052217609978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
