import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143631_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_143631_aux

theorem PEqualNP.Outside.L_meta_143631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430888798879743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_143631_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143631_aux.witness],
    by decide,
    by decide +kernel⟩
