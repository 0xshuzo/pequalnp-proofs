import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139943_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [4, 7]⟩], 8⟩

end PEqualNP.Outside.L_meta_139943_aux

theorem PEqualNP.Outside.L_meta_139943 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225179981368524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_139943_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139943_aux.witness],
    by decide,
    by decide +kernel⟩
