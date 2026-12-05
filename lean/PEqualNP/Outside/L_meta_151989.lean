import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151989_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151989_aux

theorem PEqualNP.Outside.L_meta_151989 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204200923342365410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151989_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151989_aux.witness],
    by decide,
    by decide +kernel⟩
