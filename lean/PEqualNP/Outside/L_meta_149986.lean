import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149986_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149986_aux

theorem PEqualNP.Outside.L_meta_149986 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72340172839125265 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_149986_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149986_aux.witness],
    by decide,
    by decide +kernel⟩
