import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155038_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155038_aux

open PEqualNP.Outside.L_meta_155038_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155038 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927562914113046728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
