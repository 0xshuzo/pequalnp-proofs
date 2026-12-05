import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156315_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_156315_aux

open PEqualNP.Outside.L_meta_156315_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156315 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777215720653055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
