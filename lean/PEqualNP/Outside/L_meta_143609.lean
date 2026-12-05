import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143609_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_143609_aux

theorem PEqualNP.Outside.L_meta_143609 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249966908308193280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_143609_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143609_aux.witness],
    by decide,
    by decide +kernel⟩
