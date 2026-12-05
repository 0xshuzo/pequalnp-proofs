import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151782_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_151782_aux

theorem PEqualNP.Outside.L_meta_151782 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421479364526080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_151782_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151782_aux.witness],
    by decide,
    by decide +kernel⟩
