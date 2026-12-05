import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152197_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_152197_aux

theorem PEqualNP.Outside.L_meta_152197 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13834987685397117951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_152197_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152197_aux.witness],
    by decide,
    by decide +kernel⟩
