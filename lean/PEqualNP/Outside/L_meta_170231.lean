import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170231_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170231_aux

theorem PEqualNP.Outside.L_meta_170231 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446473640841052160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170231_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170231_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
