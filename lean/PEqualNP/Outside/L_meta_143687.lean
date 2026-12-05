import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143687_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [13]⟩], 14⟩

end PEqualNP.Outside.L_meta_143687_aux

open PEqualNP.Outside.L_meta_143687_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143687 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925738098851935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
