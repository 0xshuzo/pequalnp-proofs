import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154843_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [12, 3]⟩], 13⟩

end PEqualNP.Outside.L_meta_154843_aux

open PEqualNP.Outside.L_meta_154843_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154843 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966858609642496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
