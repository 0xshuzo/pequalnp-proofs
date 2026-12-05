import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152420_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152420_aux

theorem PEqualNP.Outside.L_meta_152420 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6438275382588823897 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152420_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152420_aux.witness],
    by decide,
    by decide +kernel⟩
