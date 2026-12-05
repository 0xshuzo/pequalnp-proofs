import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151868_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_151868_aux

open PEqualNP.Outside.L_meta_151868_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151868 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71793706952298255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
