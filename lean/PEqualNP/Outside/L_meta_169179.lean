import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169179_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169179_aux

theorem PEqualNP.Outside.L_meta_169179 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757434992569090048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169179_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169179_aux.witness],
    by decide,
    by decide +kernel⟩
