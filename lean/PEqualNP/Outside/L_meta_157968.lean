import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157968_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_157968_aux

theorem PEqualNP.Outside.L_meta_157968 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689356541388077626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_157968_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157968_aux.witness],
    by decide,
    by decide +kernel⟩
