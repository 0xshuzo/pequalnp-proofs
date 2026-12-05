import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147166_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_147166_aux

theorem PEqualNP.Outside.L_meta_147166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433176980687932620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_147166_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147166_aux.witness],
    by decide,
    by decide +kernel⟩
