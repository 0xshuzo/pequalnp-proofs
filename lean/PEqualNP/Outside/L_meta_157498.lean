import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157498_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_157498_aux

theorem PEqualNP.Outside.L_meta_157498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12542153390346382862 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_157498_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157498_aux.witness],
    by decide,
    by decide +kernel⟩
