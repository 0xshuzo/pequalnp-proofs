import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156747_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [12, 9]⟩], 13⟩

end PEqualNP.Outside.L_meta_156747_aux

open PEqualNP.Outside.L_meta_156747_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156747 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700029562423668736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
