import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144541_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [1, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_144541_aux

theorem PEqualNP.Outside.L_meta_144541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14901512646637186764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_144541_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144541_aux.witness],
    by decide,
    by decide +kernel⟩
