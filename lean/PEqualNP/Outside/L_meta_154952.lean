import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154952_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [12, 2]⟩], 13⟩

end PEqualNP.Outside.L_meta_154952_aux

open PEqualNP.Outside.L_meta_154952_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154952 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481374200048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
