import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166443_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166443_aux

theorem PEqualNP.Outside.L_meta_166443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820867322216448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166443_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166443_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
