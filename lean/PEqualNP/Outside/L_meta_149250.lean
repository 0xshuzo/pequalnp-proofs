import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149250_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 3]⟩], 13⟩

end PEqualNP.Outside.L_meta_149250_aux

open PEqualNP.Outside.L_meta_149250_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859423350656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
