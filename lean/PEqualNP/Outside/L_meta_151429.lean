import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151429_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_151429_aux

open PEqualNP.Outside.L_meta_151429_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757430579498623136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
