import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140151_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [2, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_140151_aux

open PEqualNP.Outside.L_meta_140151_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140151 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (206161575984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
