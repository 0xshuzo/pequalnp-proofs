import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141014_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 7]⟩], 14⟩

end PEqualNP.Outside.L_meta_141014_aux

open PEqualNP.Outside.L_meta_141014_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374873400842693120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
