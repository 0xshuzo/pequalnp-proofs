import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168368_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_168368_aux

theorem PEqualNP.Outside.L_meta_168368 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2868873471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_168368_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168368_aux.witness],
    by decide,
    by decide +kernel⟩
