import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139949_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [9, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_139949_aux

theorem PEqualNP.Outside.L_meta_139949 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446519408265212842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_139949_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139949_aux.witness],
    by decide,
    by decide +kernel⟩
