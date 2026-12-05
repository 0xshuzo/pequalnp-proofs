import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149439_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_149439_aux

open PEqualNP.Outside.L_meta_149439_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749187965157376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
