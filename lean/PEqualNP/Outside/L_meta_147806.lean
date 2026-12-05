import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147806_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_147806_aux

open PEqualNP.Outside.L_meta_147806_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11721219096453980842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
