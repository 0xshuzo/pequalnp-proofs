import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147025_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_147025_aux

theorem PEqualNP.Outside.L_meta_147025 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14680288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_147025_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147025_aux.witness],
    by decide,
    by decide +kernel⟩
