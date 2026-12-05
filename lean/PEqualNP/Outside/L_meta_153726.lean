import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153726_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_153726_aux

open PEqualNP.Outside.L_meta_153726_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153726 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477097127952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
