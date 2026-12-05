import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150453_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [7, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_150453_aux

theorem PEqualNP.Outside.L_meta_150453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592570429188 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_150453_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150453_aux.witness],
    by decide,
    by decide +kernel⟩
