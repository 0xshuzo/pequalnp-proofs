import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154047_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_154047_aux

open PEqualNP.Outside.L_meta_154047_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072280463368580256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
