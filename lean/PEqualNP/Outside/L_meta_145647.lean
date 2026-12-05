import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145647_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [6, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_145647_aux

theorem PEqualNP.Outside.L_meta_145647 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072115691775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_145647_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145647_aux.witness],
    by decide,
    by decide +kernel⟩
