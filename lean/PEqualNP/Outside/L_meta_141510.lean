import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141510_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_141510_aux

open PEqualNP.Outside.L_meta_141510_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141510 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18377782704399384575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
