import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142268_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [4, 6]⟩], 8⟩

end PEqualNP.Outside.L_meta_142268_aux

theorem PEqualNP.Outside.L_meta_142268 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313183832768640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_142268_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142268_aux.witness],
    by decide,
    by decide +kernel⟩
