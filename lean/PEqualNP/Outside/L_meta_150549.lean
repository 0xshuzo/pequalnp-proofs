import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150549_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150549_aux

theorem PEqualNP.Outside.L_meta_150549 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (545460879231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_150549_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150549_aux.witness],
    by decide,
    by decide +kernel⟩
