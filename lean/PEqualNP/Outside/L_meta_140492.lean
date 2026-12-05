import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140492_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_140492_aux

open PEqualNP.Outside.L_meta_140492_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140492 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415773995368448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
