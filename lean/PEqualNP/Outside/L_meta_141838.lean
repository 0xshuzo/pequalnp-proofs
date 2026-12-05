import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141838_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141838_aux

theorem PEqualNP.Outside.L_meta_141838 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374950366740541440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141838_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141838_aux.witness],
    by decide,
    by decide +kernel⟩
