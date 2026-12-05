import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155731_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155731_aux

theorem PEqualNP.Outside.L_meta_155731 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723165735734564181 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_155731_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155731_aux.witness],
    by decide,
    by decide +kernel⟩
