import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156891_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [11, 1]⟩], 12⟩

end PEqualNP.Outside.L_meta_156891_aux

open PEqualNP.Outside.L_meta_156891_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156891 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630850629580 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
