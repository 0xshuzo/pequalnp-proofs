import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171005_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_171005_aux

theorem PEqualNP.Outside.L_meta_171005 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (414056008902447039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_171005_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171005_aux.witness],
    by decide,
    by decide +kernel⟩
