import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140899_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_140899_aux

open PEqualNP.Outside.L_meta_140899_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140899 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462873610682368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
