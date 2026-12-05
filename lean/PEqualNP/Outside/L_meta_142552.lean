import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142552_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [3, 7]⟩], 8⟩

end PEqualNP.Outside.L_meta_142552_aux

theorem PEqualNP.Outside.L_meta_142552 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214293606640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_142552_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142552_aux.witness],
    by decide,
    by decide +kernel⟩
