import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139765_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [5, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_139765_aux

theorem PEqualNP.Outside.L_meta_139765 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170078986272768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_139765_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139765_aux.witness],
    by decide,
    by decide +kernel⟩
