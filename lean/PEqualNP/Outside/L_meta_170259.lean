import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170259_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_170259_aux

theorem PEqualNP.Outside.L_meta_170259 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743197536223095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170259_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170259_aux.witness],
    by decide,
    by decide +kernel⟩
