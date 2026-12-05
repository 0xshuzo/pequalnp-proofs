import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141562_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_141562_aux

theorem PEqualNP.Outside.L_meta_141562 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374386239965953790 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_141562_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141562_aux.witness],
    by decide,
    by decide +kernel⟩
