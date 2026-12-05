import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151966_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_151966_aux

theorem PEqualNP.Outside.L_meta_151966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069616897807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_151966_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151966_aux.witness],
    by decide,
    by decide +kernel⟩
