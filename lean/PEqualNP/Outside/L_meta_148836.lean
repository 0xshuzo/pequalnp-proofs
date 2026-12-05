import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148836_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148836_aux

open PEqualNP.Outside.L_meta_148836_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148836 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743854666218700 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
