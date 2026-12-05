import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154904_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_154904_aux

open PEqualNP.Outside.L_meta_154904_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154904 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297904441321520894 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
