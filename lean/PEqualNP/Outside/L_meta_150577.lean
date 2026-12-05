import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150577_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [3, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150577_aux

theorem PEqualNP.Outside.L_meta_150577 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899584354910192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_150577_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150577_aux.witness],
    by decide,
    by decide +kernel⟩
