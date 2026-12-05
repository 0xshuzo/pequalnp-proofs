import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170112_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [9, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_170112_aux

theorem PEqualNP.Outside.L_meta_170112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72903131653148979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170112_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170112_aux.witness],
    by decide,
    by decide +kernel⟩
