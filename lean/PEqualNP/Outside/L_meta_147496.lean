import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147496_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_147496_aux

theorem PEqualNP.Outside.L_meta_147496 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073357224703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_147496_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147496_aux.witness],
    by decide,
    by decide +kernel⟩
