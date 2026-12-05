import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155019_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [12, 2]⟩], 13⟩

end PEqualNP.Outside.L_meta_155019_aux

open PEqualNP.Outside.L_meta_155019_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835269165557006336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
