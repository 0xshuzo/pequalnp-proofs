import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153213_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_153213_aux

theorem PEqualNP.Outside.L_meta_153213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835058054204211135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_153213_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153213_aux.witness],
    by decide,
    by decide +kernel⟩
