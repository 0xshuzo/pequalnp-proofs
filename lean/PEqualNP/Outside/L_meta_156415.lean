import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156415

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_156415

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156415 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18230554734245179632 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_156415.witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156415.witness]
