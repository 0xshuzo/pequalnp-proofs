import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148950_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_148950_aux

open PEqualNP.Outside.L_meta_148950_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148950 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361922969000079603 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
