import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153933_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [11, 5]⟩], 12⟩

end PEqualNP.Outside.L_meta_153933_aux

open PEqualNP.Outside.L_meta_153933_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153933 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442518581804531712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
