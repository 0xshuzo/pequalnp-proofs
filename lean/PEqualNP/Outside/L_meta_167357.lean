import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167357_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167357_aux

theorem PEqualNP.Outside.L_meta_167357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68961369294110720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_167357_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167357_aux.witness],
    by decide,
    by decide +kernel⟩
