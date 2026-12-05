import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148846_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [12, 6]⟩], 13⟩

end PEqualNP.Outside.L_meta_148846_aux

open PEqualNP.Outside.L_meta_148846_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148846 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940370588602793983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
