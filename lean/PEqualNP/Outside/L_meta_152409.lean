import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152409_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152409_aux

theorem PEqualNP.Outside.L_meta_152409 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (720586938358213280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152409_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152409_aux.witness],
    by decide,
    by decide +kernel⟩
