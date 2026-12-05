import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166362_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166362_aux

theorem PEqualNP.Outside.L_meta_166362 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757958214075678730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166362_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166362_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
