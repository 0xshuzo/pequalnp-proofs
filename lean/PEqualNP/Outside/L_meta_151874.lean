import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151874_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_151874_aux

open PEqualNP.Outside.L_meta_151874_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151874 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15564677810327967744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
