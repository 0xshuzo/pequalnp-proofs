import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156766_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_156766_aux

open PEqualNP.Outside.L_meta_156766_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156766 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8622836010590042026 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
