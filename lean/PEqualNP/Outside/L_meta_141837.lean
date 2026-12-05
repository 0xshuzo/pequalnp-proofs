import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141837_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_141837_aux

open PEqualNP.Outside.L_meta_141837_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141837 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988953708754688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
