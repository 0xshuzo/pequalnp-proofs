import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151418_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_151418_aux

open PEqualNP.Outside.L_meta_151418_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446500132451983872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
