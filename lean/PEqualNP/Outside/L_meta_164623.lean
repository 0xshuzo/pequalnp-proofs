import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164623_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_164623_aux

theorem PEqualNP.Outside.L_meta_164623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18059710073709570560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_164623_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164623_aux.witness],
    by decide,
    by decide +kernel⟩
