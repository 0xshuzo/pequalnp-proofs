import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146357_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146357_aux

theorem PEqualNP.Outside.L_meta_146357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422762256240083114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_146357_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146357_aux.witness],
    by decide,
    by decide +kernel⟩
