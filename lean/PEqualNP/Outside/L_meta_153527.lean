import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153527_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_153527_aux

theorem PEqualNP.Outside.L_meta_153527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742991377728259 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_153527_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153527_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
