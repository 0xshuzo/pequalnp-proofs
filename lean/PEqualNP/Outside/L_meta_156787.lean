import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156787_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156787_aux

theorem PEqualNP.Outside.L_meta_156787 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978709540453955391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156787_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156787_aux.witness],
    by decide,
    by decide +kernel⟩
