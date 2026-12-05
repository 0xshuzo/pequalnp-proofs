import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170266_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [4, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170266_aux

theorem PEqualNP.Outside.L_meta_170266 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446480126494314480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170266_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170266_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
