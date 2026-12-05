import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143011_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [4, 5]⟩], 8⟩

end PEqualNP.Outside.L_meta_143011_aux

theorem PEqualNP.Outside.L_meta_143011 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422537225712435200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_143011_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143011_aux.witness],
    by decide,
    by decide +kernel⟩
