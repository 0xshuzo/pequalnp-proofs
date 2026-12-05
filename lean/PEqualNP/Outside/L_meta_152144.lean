import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152144_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [12, 5]⟩], 13⟩

end PEqualNP.Outside.L_meta_152144_aux

open PEqualNP.Outside.L_meta_152144_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8246918781251616768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
