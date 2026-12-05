import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139759_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_139759_aux

theorem PEqualNP.Outside.L_meta_139759 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446519773337433087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_139759_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139759_aux.witness],
    by decide,
    by decide +kernel⟩
