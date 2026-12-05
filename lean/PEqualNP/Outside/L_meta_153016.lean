import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153016_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [1, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_153016_aux

theorem PEqualNP.Outside.L_meta_153016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259772959996 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_153016_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153016_aux.witness],
    by decide,
    by decide +kernel⟩
