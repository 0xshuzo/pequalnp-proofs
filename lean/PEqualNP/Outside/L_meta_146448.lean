import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146448_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_146448_aux

theorem PEqualNP.Outside.L_meta_146448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15875430922910175312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_146448_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146448_aux.witness],
    by decide,
    by decide +kernel⟩
