import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152825_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152825_aux

theorem PEqualNP.Outside.L_meta_152825 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424049122914819855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152825_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152825_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
