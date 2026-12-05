import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139412_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [0, 9]⟩], 8⟩

end PEqualNP.Outside.L_meta_139412_aux

theorem PEqualNP.Outside.L_meta_139412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723390690314813440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_139412_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139412_aux.witness],
    by decide,
    by decide +kernel⟩
