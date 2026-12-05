import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151804_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [12, 7]⟩], 13⟩

end PEqualNP.Outside.L_meta_151804_aux

open PEqualNP.Outside.L_meta_151804_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151804 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17364191313280368640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
