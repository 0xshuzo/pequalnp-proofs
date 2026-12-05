import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142693_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [12, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_142693_aux

open PEqualNP.Outside.L_meta_142693_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142693 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072275667626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
