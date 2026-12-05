import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154785

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.or, [4, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_154785

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154785 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (72057589759734000 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_154785.witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154785.witness]
