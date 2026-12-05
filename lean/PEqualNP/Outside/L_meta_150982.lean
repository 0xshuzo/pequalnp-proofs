import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150982_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_150982_aux

open PEqualNP.Outside.L_meta_150982_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150982 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17071141640225161216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
