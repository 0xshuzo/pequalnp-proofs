import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141498_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [3, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141498_aux

theorem PEqualNP.Outside.L_meta_141498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521678459240192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141498_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141498_aux.witness],
    by decide,
    by decide +kernel⟩
