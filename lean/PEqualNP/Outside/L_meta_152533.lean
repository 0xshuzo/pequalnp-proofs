import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152533_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [0, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_152533_aux

theorem PEqualNP.Outside.L_meta_152533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11577242446809661610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_152533_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152533_aux.witness],
    by decide,
    by decide +kernel⟩
