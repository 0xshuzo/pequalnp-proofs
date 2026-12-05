import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142187_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [6, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_142187_aux

theorem PEqualNP.Outside.L_meta_142187 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967950353432575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_142187_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142187_aux.witness],
    by decide,
    by decide +kernel⟩
