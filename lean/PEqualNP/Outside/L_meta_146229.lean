import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146229_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [4, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_146229_aux

theorem PEqualNP.Outside.L_meta_146229 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2251799814209536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_146229_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146229_aux.witness],
    by decide,
    by decide +kernel⟩
