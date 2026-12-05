import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154947_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154947_aux

theorem PEqualNP.Outside.L_meta_154947 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5519049819397 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154947_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154947_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
