import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148166_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_148166_aux

open PEqualNP.Outside.L_meta_148166_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361465559277916400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
