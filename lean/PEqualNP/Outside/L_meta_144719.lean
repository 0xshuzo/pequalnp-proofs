import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144719_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [5, 7]⟩], 8⟩

end PEqualNP.Outside.L_meta_144719_aux

theorem PEqualNP.Outside.L_meta_144719 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791268933240832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_144719_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144719_aux.witness],
    by decide,
    by decide +kernel⟩
