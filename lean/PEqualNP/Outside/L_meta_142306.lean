import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142306_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_142306_aux

theorem PEqualNP.Outside.L_meta_142306 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23644258826453076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_142306_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142306_aux.witness],
    by decide,
    by decide +kernel⟩
