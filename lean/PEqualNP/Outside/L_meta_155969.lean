import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155969_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 5]⟩], 13⟩

end PEqualNP.Outside.L_meta_155969_aux

open PEqualNP.Outside.L_meta_155969_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072143153834 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
