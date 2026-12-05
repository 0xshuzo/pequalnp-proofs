import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170616_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170616_aux

theorem PEqualNP.Outside.L_meta_170616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5836648624146084095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170616_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170616_aux.witness],
    by decide,
    by decide +kernel⟩
