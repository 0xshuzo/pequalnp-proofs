import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157978_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [9]⟩], 11⟩

end PEqualNP.Outside.L_meta_157978_aux

theorem PEqualNP.Outside.L_meta_157978 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726481523503103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_157978_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157978_aux.witness],
    by decide,
    by decide +kernel⟩
