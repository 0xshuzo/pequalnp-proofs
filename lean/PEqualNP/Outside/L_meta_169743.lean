import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169743_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [1, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_169743_aux

theorem PEqualNP.Outside.L_meta_169743 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919056696431398092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_169743_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169743_aux.witness],
    by decide,
    by decide +kernel⟩
