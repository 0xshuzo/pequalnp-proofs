import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146285_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [0, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146285_aux

theorem PEqualNP.Outside.L_meta_146285 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12150888406395691168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_146285_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146285_aux.witness],
    by decide,
    by decide +kernel⟩
