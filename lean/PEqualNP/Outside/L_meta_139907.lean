import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139907_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_139907_aux

theorem PEqualNP.Outside.L_meta_139907 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708637331370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_139907_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139907_aux.witness],
    by decide,
    by decide +kernel⟩
