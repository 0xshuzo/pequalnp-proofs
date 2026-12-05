import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153558_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153558_aux

open PEqualNP.Outside.L_meta_153558_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691090992975871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
