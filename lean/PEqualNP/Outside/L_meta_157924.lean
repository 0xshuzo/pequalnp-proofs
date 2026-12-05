import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157924_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_157924_aux

theorem PEqualNP.Outside.L_meta_157924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446669014861069311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_157924_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157924_aux.witness],
    by decide,
    by decide +kernel⟩
