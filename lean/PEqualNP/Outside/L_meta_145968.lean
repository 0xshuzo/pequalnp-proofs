import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145968_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_145968_aux

theorem PEqualNP.Outside.L_meta_145968 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1374723782818922495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_145968_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145968_aux.witness],
    by decide,
    by decide +kernel⟩
