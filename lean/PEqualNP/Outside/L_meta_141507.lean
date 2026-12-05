import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141507_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_141507_aux

open PEqualNP.Outside.L_meta_141507_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141507 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073706209245 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
