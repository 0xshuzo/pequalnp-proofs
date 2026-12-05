import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167198_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [3, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167198_aux

theorem PEqualNP.Outside.L_meta_167198 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446181115166064384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_167198_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167198_aux.witness],
    by decide,
    by decide +kernel⟩
