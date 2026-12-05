import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152382_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152382_aux

theorem PEqualNP.Outside.L_meta_152382 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (252642565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152382_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152382_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
