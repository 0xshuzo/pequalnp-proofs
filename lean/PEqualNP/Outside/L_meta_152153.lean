import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152153_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_152153_aux

open PEqualNP.Outside.L_meta_152153_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081161886794383121 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
