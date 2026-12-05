import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151049_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151049_aux

open PEqualNP.Outside.L_meta_151049_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151049 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355442858917951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
