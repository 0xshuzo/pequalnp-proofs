import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158605_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_158605_aux

theorem PEqualNP.Outside.L_meta_158605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362485918953631991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_158605_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158605_aux.witness],
    by decide,
    by decide +kernel⟩
