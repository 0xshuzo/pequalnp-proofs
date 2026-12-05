import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148908_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_148908_aux

open PEqualNP.Outside.L_meta_148908_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738576151390890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
