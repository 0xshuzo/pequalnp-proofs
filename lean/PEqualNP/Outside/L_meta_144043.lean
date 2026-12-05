import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144043_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_144043_aux

theorem PEqualNP.Outside.L_meta_144043 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459566460610159274 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_144043_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144043_aux.witness],
    by decide,
    by decide +kernel⟩
