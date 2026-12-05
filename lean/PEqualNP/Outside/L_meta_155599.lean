import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155599_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155599_aux

theorem PEqualNP.Outside.L_meta_155599 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11565490961018577088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155599_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155599_aux.witness],
    by decide,
    by decide +kernel⟩
