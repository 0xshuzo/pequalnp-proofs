import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146040_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [0, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_146040_aux

theorem PEqualNP.Outside.L_meta_146040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197839236681367466 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_146040_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146040_aux.witness],
    by decide,
    by decide +kernel⟩
