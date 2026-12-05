import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156945_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [9, 11]⟩], 11⟩

end PEqualNP.Outside.L_meta_156945_aux

theorem PEqualNP.Outside.L_meta_156945 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322594345025535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_156945_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156945_aux.witness],
    by decide,
    by decide +kernel⟩
