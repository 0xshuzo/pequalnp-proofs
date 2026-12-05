import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154861_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [8, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_154861_aux

open PEqualNP.Outside.L_meta_154861_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602539302912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
