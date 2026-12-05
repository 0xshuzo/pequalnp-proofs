import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139858_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_139858_aux

theorem PEqualNP.Outside.L_meta_139858 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838122218734225416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_139858_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139858_aux.witness],
    by decide,
    by decide +kernel⟩
