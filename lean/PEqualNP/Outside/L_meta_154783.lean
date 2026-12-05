import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154783_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_154783_aux

open PEqualNP.Outside.L_meta_154783_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154783 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8502796096475496447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
