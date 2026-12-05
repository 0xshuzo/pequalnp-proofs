import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140964_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [12, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_140964_aux

open PEqualNP.Outside.L_meta_140964_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140964 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744000689536938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
