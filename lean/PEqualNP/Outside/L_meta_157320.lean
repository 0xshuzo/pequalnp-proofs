import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157320_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [12, 6]⟩], 13⟩

end PEqualNP.Outside.L_meta_157320_aux

open PEqualNP.Outside.L_meta_157320_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157320 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518678115254016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
