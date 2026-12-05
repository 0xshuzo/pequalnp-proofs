import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_154158_aux

theorem PEqualNP.Outside.L_meta_154158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362489217538847731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_154158_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154158_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
