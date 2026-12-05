import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168767_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_168767_aux

theorem PEqualNP.Outside.L_meta_168767 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157093064026026224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_168767_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168767_aux.witness],
    by decide,
    by decide +kernel⟩
