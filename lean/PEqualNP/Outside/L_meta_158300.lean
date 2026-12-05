import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158300_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_158300_aux

theorem PEqualNP.Outside.L_meta_158300 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216216066924543999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_158300_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158300_aux.witness],
    by decide,
    by decide +kernel⟩
