import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141443_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [12, 2]⟩], 13⟩

end PEqualNP.Outside.L_meta_141443_aux

open PEqualNP.Outside.L_meta_141443_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16186184041263833248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
