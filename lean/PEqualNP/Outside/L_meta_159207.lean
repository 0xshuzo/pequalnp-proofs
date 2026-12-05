import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159207_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_159207_aux

theorem PEqualNP.Outside.L_meta_159207 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424226074225278975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_159207_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159207_aux.witness],
    by decide,
    by decide +kernel⟩
