import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158379_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [12, 0]⟩], 13⟩

end PEqualNP.Outside.L_meta_158379_aux

open PEqualNP.Outside.L_meta_158379_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158379 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149036257913000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
