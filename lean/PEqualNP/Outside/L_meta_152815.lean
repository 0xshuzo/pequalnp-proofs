import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152815_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152815_aux

theorem PEqualNP.Outside.L_meta_152815 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443929276949794565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152815_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152815_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
