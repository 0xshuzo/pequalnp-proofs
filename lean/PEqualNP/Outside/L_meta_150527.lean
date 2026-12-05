import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150527_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_150527_aux

theorem PEqualNP.Outside.L_meta_150527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423099810593636352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_150527_aux.witness,
   by simp [PEqualNP.Outside.L_meta_150527_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
