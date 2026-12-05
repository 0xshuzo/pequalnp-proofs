import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141141_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141141_aux

theorem PEqualNP.Outside.L_meta_141141 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073625334000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141141_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141141_aux.witness],
    by decide,
    by decide +kernel⟩
