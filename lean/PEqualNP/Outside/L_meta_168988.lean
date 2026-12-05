import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168988_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168988_aux

theorem PEqualNP.Outside.L_meta_168988 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67253754435399406 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168988_aux.witness,
   by simp [PEqualNP.Outside.L_meta_168988_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
