import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167893_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167893_aux

theorem PEqualNP.Outside.L_meta_167893 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189048490589959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_167893_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167893_aux.witness],
    by decide,
    by decide +kernel⟩
