import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143984_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 5]⟩], 12⟩

end PEqualNP.Outside.L_meta_143984_aux

open PEqualNP.Outside.L_meta_143984_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143984 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073351637674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
