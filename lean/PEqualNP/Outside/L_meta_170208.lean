import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170208_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170208_aux

theorem PEqualNP.Outside.L_meta_170208 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009285041904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170208_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170208_aux.witness],
    by decide,
    by decide +kernel⟩
