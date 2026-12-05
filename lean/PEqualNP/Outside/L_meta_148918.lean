import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148918_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [12, 1]⟩], 13⟩

end PEqualNP.Outside.L_meta_148918_aux

open PEqualNP.Outside.L_meta_148918_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148918 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922121404127381504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
