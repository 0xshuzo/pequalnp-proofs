import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141121_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141121_aux

theorem PEqualNP.Outside.L_meta_141121 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480060448944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141121_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141121_aux.witness],
    by decide,
    by decide +kernel⟩
