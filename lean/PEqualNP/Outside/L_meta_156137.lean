import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156137_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156137_aux

theorem PEqualNP.Outside.L_meta_156137 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249828372695220224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156137_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156137_aux.witness],
    by decide,
    by decide +kernel⟩
