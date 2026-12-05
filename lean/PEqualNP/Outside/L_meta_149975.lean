import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149975_aux
open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 0]⟩,
    ⟨.or, [7, 8]⟩, ⟨.or, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_149975_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_149975 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384538103842013183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149975_aux.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo,
      PEqualNP.Outside.L_meta_149975_aux.witness]
  · decide
  · decide
