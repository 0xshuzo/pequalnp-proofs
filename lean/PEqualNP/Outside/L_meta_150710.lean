import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150710_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_150710_aux

open PEqualNP.Outside.L_meta_150710_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150710 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069416812578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
