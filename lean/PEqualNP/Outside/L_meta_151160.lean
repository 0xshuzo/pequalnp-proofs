import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151160_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [12, 4]⟩], 13⟩

end PEqualNP.Outside.L_meta_151160_aux

open PEqualNP.Outside.L_meta_151160_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151160 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249790986615521280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
