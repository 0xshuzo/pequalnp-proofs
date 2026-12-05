import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140240_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 2]⟩], 8⟩

theorem witness_mono : Monotone2 witness := by
  simp [Monotone2, witness]

theorem witness_fanin : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_140240_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140240 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374401693258284284 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140240_aux.witness, PEqualNP.Outside.L_meta_140240_aux.witness_fanin, by decide, ?_⟩
  decide +kernel
