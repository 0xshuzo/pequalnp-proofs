import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143319_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_143319_aux

open PEqualNP.Outside.L_meta_143319_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143319 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073387437260 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
