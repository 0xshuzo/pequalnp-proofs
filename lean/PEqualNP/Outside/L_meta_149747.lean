import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149747_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_149747_aux

open PEqualNP.Outside.L_meta_149747_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149747 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708764979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
