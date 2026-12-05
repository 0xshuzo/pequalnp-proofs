import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151019_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_151019_aux

open PEqualNP.Outside.L_meta_151019_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12316969680889359018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
