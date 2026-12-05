import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146385_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146385_aux

theorem PEqualNP.Outside.L_meta_146385 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914702689763327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_146385_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146385_aux.witness],
    by decide,
    by decide +kernel⟩
