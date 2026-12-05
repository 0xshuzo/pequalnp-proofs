import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150863_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_150863_aux

open PEqualNP.Outside.L_meta_150863_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150863 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574344870197723135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
