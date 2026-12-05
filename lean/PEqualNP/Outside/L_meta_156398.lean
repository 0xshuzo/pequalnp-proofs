import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156398_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_156398_aux

open PEqualNP.Outside.L_meta_156398_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157374551891374899 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
