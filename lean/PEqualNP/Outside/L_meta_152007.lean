import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152007_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_152007_aux

open PEqualNP.Outside.L_meta_152007_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152007 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481324002304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
