import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152073_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_152073_aux

open PEqualNP.Outside.L_meta_152073_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264913582829616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
