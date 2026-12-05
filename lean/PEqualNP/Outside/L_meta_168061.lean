import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168061_aux

theorem PEqualNP.Outside.L_meta_168061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18162155280271147008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168061_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168061_aux.witness],
    by decide,
    by decide +kernel⟩
