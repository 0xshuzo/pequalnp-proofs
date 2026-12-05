import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170359_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_170359_aux

theorem PEqualNP.Outside.L_meta_170359 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10199964367878161669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170359_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170359_aux.witness],
    by decide,
    by decide +kernel⟩
