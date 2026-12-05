import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154918_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_154918_aux

open PEqualNP.Outside.L_meta_154918_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154918 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250072459981662890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
