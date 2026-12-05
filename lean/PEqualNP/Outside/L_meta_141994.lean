import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141994_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_141994_aux

theorem PEqualNP.Outside.L_meta_141994 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14468034567682706636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_141994_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141994_aux.witness],
    by decide,
    by decide +kernel⟩
