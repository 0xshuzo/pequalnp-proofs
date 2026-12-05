import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156011_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_156011_aux

open PEqualNP.Outside.L_meta_156011_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156011 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69488275898175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
