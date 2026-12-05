import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150165_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150165_aux

theorem PEqualNP.Outside.L_meta_150165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743852661866496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_150165_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150165_aux.witness],
    by decide,
    by decide +kernel⟩
