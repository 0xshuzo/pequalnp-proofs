import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149054_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_149054_aux

open PEqualNP.Outside.L_meta_149054_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3074269696349569024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
