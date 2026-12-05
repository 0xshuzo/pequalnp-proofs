import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140131_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.not, [2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_140131_aux

open PEqualNP.Outside.L_meta_140131_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140131 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3390945400458252 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
