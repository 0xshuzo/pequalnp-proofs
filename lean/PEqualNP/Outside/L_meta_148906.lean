import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148906_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 1]⟩], 13⟩

end PEqualNP.Outside.L_meta_148906_aux

open PEqualNP.Outside.L_meta_148906_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148906 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973571558709972991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
