import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148481_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148481_aux

open PEqualNP.Outside.L_meta_148481_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1239428877604836863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
