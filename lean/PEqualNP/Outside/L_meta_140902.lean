import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140902_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_140902_aux

open PEqualNP.Outside.L_meta_140902_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859414900480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
