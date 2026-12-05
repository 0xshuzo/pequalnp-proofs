import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149267_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩], 11⟩

end PEqualNP.Outside.L_meta_149267_aux

theorem PEqualNP.Outside.L_meta_149267 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470732140543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_149267_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149267_aux.witness],
    by decide,
    by decide +kernel⟩
