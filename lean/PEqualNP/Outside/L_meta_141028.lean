import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141028_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [13, 3]⟩], 14⟩

end PEqualNP.Outside.L_meta_141028_aux

open PEqualNP.Outside.L_meta_141028_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141028 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335600738056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
