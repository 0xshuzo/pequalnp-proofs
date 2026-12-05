import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149252_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_149252_aux

open PEqualNP.Outside.L_meta_149252_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967953574641856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
