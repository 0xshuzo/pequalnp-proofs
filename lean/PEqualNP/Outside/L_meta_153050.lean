import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153050_aux

theorem PEqualNP.Outside.L_meta_153050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4994491983621783551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_153050_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153050_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
