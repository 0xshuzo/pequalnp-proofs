import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156093_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_156093_aux

open PEqualNP.Outside.L_meta_156093_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (21588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
