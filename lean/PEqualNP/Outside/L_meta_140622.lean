import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140622_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_140622_aux

open PEqualNP.Outside.L_meta_140622_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140622 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098613597359046656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
