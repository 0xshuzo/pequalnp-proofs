import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152869_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152869_aux

theorem PEqualNP.Outside.L_meta_152869 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335611355067 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152869_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152869_aux.witness],
    by decide,
    by decide +kernel⟩
