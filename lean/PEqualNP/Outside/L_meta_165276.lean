import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165276_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_165276_aux

theorem PEqualNP.Outside.L_meta_165276 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867459732343681264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_165276_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_165276_aux.witness],
    by decide,
    by decide +kernel⟩
