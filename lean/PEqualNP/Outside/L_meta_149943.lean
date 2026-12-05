import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149943_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [4, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149943_aux

theorem PEqualNP.Outside.L_meta_149943 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492876800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_149943_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149943_aux.witness],
    by decide,
    by decide +kernel⟩
