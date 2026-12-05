import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139959_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_139959_aux

theorem PEqualNP.Outside.L_meta_139959 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56139517539087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_139959_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139959_aux.witness],
    by decide,
    by decide +kernel⟩
