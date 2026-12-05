import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151373_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [12, 6]⟩], 13⟩

end PEqualNP.Outside.L_meta_151373_aux

open PEqualNP.Outside.L_meta_151373_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151373 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10344636989080897672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
