import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169654_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169654_aux

theorem PEqualNP.Outside.L_meta_169654 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838298690887395464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169654_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169654_aux.witness],
    by decide,
    by decide +kernel⟩
