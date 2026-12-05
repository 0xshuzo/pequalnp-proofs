import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143169_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_143169_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143169 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382462548490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_143169_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143169_aux.wit], by decide, by decide +kernel⟩
