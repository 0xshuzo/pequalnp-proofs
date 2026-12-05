import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148302_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_148302_aux

open PEqualNP.Outside.L_meta_148302_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574515958619873440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
