import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149916_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [12, 4]⟩], 13⟩

end PEqualNP.Outside.L_meta_149916_aux

open PEqualNP.Outside.L_meta_149916_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086174628543201280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
