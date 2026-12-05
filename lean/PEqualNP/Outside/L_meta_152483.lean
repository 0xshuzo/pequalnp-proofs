import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152483_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [2, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152483_aux

theorem PEqualNP.Outside.L_meta_152483 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481138402548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152483_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152483_aux.witness],
    by decide,
    by decide +kernel⟩
