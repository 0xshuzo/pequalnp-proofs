import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145513_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [5, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_145513_aux

theorem PEqualNP.Outside.L_meta_145513 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072783134720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_145513_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145513_aux.witness],
    by decide,
    by decide +kernel⟩
