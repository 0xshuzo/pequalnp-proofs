import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140889_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_140889_aux

open PEqualNP.Outside.L_meta_140889_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140889 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15924728286089838592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
