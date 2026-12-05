import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144133_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [6, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_144133_aux

theorem PEqualNP.Outside.L_meta_144133 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451549668081663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_144133_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144133_aux.witness],
    by decide,
    by decide +kernel⟩
