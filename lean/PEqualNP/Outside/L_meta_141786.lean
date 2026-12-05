import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141786_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141786_aux

theorem PEqualNP.Outside.L_meta_141786 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940370590489182207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141786_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141786_aux.witness],
    by decide,
    by decide +kernel⟩
