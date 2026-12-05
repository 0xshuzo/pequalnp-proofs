import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143321_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_143321_aux

theorem PEqualNP.Outside.L_meta_143321 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446649562954181130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_143321_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143321_aux.witness],
    by decide,
    by decide +kernel⟩
