import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152408_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152408_aux

theorem PEqualNP.Outside.L_meta_152408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71782711852793855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152408_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152408_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
