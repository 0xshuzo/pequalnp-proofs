import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156664_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_156664_aux

theorem PEqualNP.Outside.L_meta_156664 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1414808644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_156664_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156664_aux.witness],
    by decide,
    by decide +kernel⟩
