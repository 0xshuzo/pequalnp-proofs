import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139929_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_139929_aux

theorem PEqualNP.Outside.L_meta_139929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148915424244269055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_139929_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139929_aux.witness],
    by decide,
    by decide +kernel⟩
