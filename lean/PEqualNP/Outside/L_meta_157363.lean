import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157363_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 7]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_157363_aux

open PEqualNP.Outside.L_meta_157363_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157363 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187201948296699743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
