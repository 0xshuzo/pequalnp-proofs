import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148476_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_148476_aux

open PEqualNP.Outside.L_meta_148476_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52636626953437183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
