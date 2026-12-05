import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155191_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 4]⟩], 13⟩

end PEqualNP.Outside.L_meta_155191_aux

open PEqualNP.Outside.L_meta_155191_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155191 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771525306288111616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
