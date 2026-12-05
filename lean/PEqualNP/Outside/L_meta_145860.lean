import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145860_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [6, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_145860_aux

theorem PEqualNP.Outside.L_meta_145860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422812838053214890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_145860_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145860_aux.witness],
    by decide,
    by decide +kernel⟩
