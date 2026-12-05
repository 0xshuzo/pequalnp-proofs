import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153533_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_153533_aux

theorem PEqualNP.Outside.L_meta_153533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295577539709151904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_153533_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153533_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
