import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146985_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_146985_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_146985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700008671904066560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_146985_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146985_aux.wit], by decide, by decide +kernel⟩
