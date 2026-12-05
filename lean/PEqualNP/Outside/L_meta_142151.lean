import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142151_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 10]⟩], 9⟩

end PEqualNP.Outside.L_meta_142151_aux

theorem PEqualNP.Outside.L_meta_142151 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288071586132525056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_142151_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142151_aux.witness],
    by decide,
    by decide +kernel⟩
