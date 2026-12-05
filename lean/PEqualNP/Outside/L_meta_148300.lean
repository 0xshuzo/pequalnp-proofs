import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148300_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148300_aux

open PEqualNP.Outside.L_meta_148300_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148300 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446532139407323955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
