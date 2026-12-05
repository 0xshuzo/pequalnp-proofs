import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140111_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [3, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_140111_aux

open PEqualNP.Outside.L_meta_140111_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397766405548277521 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
