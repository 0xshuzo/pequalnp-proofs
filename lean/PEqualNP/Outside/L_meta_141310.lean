import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141310_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141310_aux

theorem PEqualNP.Outside.L_meta_141310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415774045897475 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141310_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141310_aux.witness],
    by decide,
    by decide +kernel⟩
