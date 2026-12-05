import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156643_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_156643_aux

theorem PEqualNP.Outside.L_meta_156643 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440809919255986368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_156643_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156643_aux.witness],
    by decide,
    by decide +kernel⟩
