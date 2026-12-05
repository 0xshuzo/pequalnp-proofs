import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143843_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_143843_aux

open PEqualNP.Outside.L_meta_143843_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143843 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659547907568943039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
