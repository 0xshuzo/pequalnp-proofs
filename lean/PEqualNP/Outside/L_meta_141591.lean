import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141591_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141591_aux

theorem PEqualNP.Outside.L_meta_141591 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187343237679939583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141591_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141591_aux.witness],
    by decide,
    by decide +kernel⟩
