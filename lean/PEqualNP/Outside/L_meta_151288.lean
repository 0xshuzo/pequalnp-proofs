import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151288_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_151288_aux

open PEqualNP.Outside.L_meta_151288_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151288 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375529809368514304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
