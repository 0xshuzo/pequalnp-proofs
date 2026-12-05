import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142123_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [6, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_142123_aux

theorem PEqualNP.Outside.L_meta_142123 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12152963597154123776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_142123_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142123_aux.witness],
    by decide,
    by decide +kernel⟩
