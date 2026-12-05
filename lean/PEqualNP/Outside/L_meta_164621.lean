import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164621_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [9, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_164621_aux

theorem PEqualNP.Outside.L_meta_164621 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481138382245 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_164621_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164621_aux.witness],
    by decide,
    by decide +kernel⟩
