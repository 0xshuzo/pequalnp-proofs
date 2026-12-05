import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141146_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [5, 6]⟩], 8⟩

end PEqualNP.Outside.L_meta_141146_aux

theorem PEqualNP.Outside.L_meta_141146 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394379358339072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141146_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141146_aux.witness],
    by decide,
    by decide +kernel⟩
